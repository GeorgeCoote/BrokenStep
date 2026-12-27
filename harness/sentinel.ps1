<#
Memory sentinel for the benchmark runs.

Watches total memory in use on the Windows host (including the WSL VM, "vmmemWSL") against a
budget. On every poll it writes harness\state\sentinel.json so the run harness
can decide whether to start new runs:

  ok        used < WarnGB          harness may start runs
  warn      WarnGB <= used < Budget harness starts no new runs
  critical  used >= BudgetGB        harness starts no new runs; with -Enforce the sentinel
                                    also stops the newest Lean process in the sandbox

At warn and critical it prints what to cut down: the largest Windows apps (not part of the
experiment) and the largest processes inside the sandbox distro.

Output goes to the console and to harness\state only. Nothing is written to markdown files.

Usage:
  powershell -ExecutionPolicy Bypass -File harness\sentinel.ps1 -BudgetGB 28 -WarnGB 24 -Once
  powershell -ExecutionPolicy Bypass -File harness\sentinel.ps1 -BudgetGB 28 -WarnGB 24 -IntervalSec 15 -Enforce
#>
param(
    [Parameter(Mandatory)][double]$BudgetGB,
    [Parameter(Mandatory)][double]$WarnGB,
    [int]$IntervalSec = 15,
    [string]$Distro = "mathbench",
    [switch]$Once,
    [switch]$Enforce
)

$ErrorActionPreference = "Stop"
$stateDir = Join-Path $PSScriptRoot "state"
New-Item -ItemType Directory -Force -Path $stateDir | Out-Null
$statePath = Join-Path $stateDir "sentinel.json"
$eventsPath = Join-Path $stateDir "sentinel_events.jsonl"

function Get-HostMemory {
    $os = Get-CimInstance Win32_OperatingSystem
    $totalGB = $os.TotalVisibleMemorySize / 1MB
    $availMB = (Get-CimInstance Win32_PerfFormattedData_PerfOS_Memory).AvailableMBytes
    $usedGB = $totalGB - ($availMB / 1024)
    [pscustomobject]@{ TotalGB = [math]::Round($totalGB, 2); UsedGB = [math]::Round($usedGB, 2) }
}

function Get-WindowsApps {
    # Working set summed by process name; the WSL VM is reported separately as the experiment.
    Get-Process | Group-Object ProcessName | ForEach-Object {
        [pscustomobject]@{
            Name = $_.Name
            GB = [math]::Round((($_.Group | Measure-Object WorkingSet64 -Sum).Sum) / 1GB, 2)
            Count = $_.Count
        }
    } | Sort-Object GB -Descending
}

function Get-SandboxProcesses {
    # Largest processes inside the sandbox distro, by resident memory.
    $running = (& wsl.exe -l --running 2>$null | Out-String) -replace "`0", ""
    if ($running -notmatch [regex]::Escape($Distro)) { return @() }
    $lines = & wsl.exe -d $Distro -u root -- ps -eo pid=,rss=,etimes=,user=,comm= --sort=-rss 2>$null | Select-Object -First 8
    foreach ($l in $lines) {
        $f = ($l.Trim() -split "\s+", 5)
        if ($f.Count -ge 5) {
            [pscustomobject]@{ Pid = [int]$f[0]; GB = [math]::Round([double]$f[1] / 1MB, 2); AgeSec = [int]$f[2]; User = $f[3]; Name = $f[4] }
        }
    }
}

function Stop-NewestLean {
    $out = & wsl.exe -d $Distro -u root -- bash -c "pgrep -n -u runner -x lean && pkill -n -u runner -x lean" 2>$null
    if ($out) { return [int]($out | Select-Object -First 1) }
    return $null
}

do {
    $mem = Get-HostMemory
    $level = if ($mem.UsedGB -ge $BudgetGB) { "critical" } elseif ($mem.UsedGB -ge $WarnGB) { "warn" } else { "ok" }
    $apps = @(Get-WindowsApps)
    $vm = $apps | Where-Object { $_.Name -like "vmmem*" } | Select-Object -First 1
    $vmGB = if ($vm) { $vm.GB } else { 0 }
    # Windows system processes cannot be closed, so they are never suggested.
    $system = @("Memory Compression", "svchost", "System", "Registry", "Idle", "csrss", "dwm", "lsass",
                "services", "smss", "wininit", "winlogon", "Secure System", "MsMpEng", "fontdrvhost", "WmiPrvSE")
    $others = @($apps | Where-Object { $_.Name -notlike "vmmem*" -and $system -notcontains $_.Name } | Select-Object -First 5)
    $sandbox = @(Get-SandboxProcesses)

    $advice = @()
    if ($level -ne "ok") {
        $advice += "Harness: start no new runs until memory falls below $WarnGB GB."
        $lean = @($sandbox | Where-Object { $_.Name -eq "lean" })
        if ($lean.Count -gt 1) { $advice += "Sandbox: $($lean.Count) Lean processes running; drop Lean parallelism to 1." }
        foreach ($a in $others | Select-Object -First 3) {
            $advice += "Windows: consider closing $($a.Name) ($($a.GB) GB, $($a.Count) process(es))."
        }
    }
    $killed = $null
    if ($level -eq "critical" -and $Enforce) {
        $killed = Stop-NewestLean
        if ($killed) {
            $advice += "Stopped newest Lean process in the sandbox (pid $killed)."
            $evt = [ordered]@{ time = (Get-Date).ToString("o"); action = "killed_lean"; pid = $killed; used_gb = $mem.UsedGB }
            ($evt | ConvertTo-Json -Compress) | Add-Content -Path $eventsPath -Encoding UTF8
        }
    }

    $state = [ordered]@{
        time = (Get-Date).ToString("o")
        level = $level
        budget_gb = $BudgetGB
        warn_gb = $WarnGB
        host_used_gb = $mem.UsedGB
        host_total_gb = $mem.TotalGB
        wsl_vm_gb = $vmGB
        sandbox_top = $sandbox
        windows_top = $others
        advice = $advice
    }
    ($state | ConvertTo-Json -Depth 4) | Set-Content -Path $statePath -Encoding UTF8

    $stamp = (Get-Date).ToString("HH:mm:ss")
    Write-Host ("[{0}] {1,-8} host {2}/{3} GB used (budget {4}), WSL VM {5} GB" -f $stamp, $level.ToUpper(), $mem.UsedGB, $mem.TotalGB, $BudgetGB, $vmGB)
    if ($Once -or $level -ne "ok") {
        Write-Host "  Largest Windows apps:"
        $others | ForEach-Object { Write-Host ("    {0,-28} {1,6} GB  x{2}" -f $_.Name, $_.GB, $_.Count) }
        if ($sandbox.Count) {
            Write-Host "  Largest sandbox processes:"
            $sandbox | ForEach-Object { Write-Host ("    {0,-16} pid {1,-7} {2,6} GB  {3}s  {4}" -f $_.Name, $_.Pid, $_.GB, $_.AgeSec, $_.User) }
        } else { Write-Host "  Sandbox distro not running." }
        $advice | ForEach-Object { Write-Host "  -> $_" }
    }
    if (-not $Once) { Start-Sleep -Seconds $IntervalSec }
} while (-not $Once)
