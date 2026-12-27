# Lean 4 / Mathlib formalisation plan: Theorem 1.1

Paper: `../paper.pdf` (Weak closedness of shallow ReLU networks of fixed width in Sobolev spaces).
Statements: `ReLUClosed.lean` (type-checks against the local Mathlib, v4.37.1; 14 `sorry`s, 3 `axiom`s).

## 1. Theorem and proof architecture

**Theorem 1.1.** `Ω ⊂ ℝ^d` bounded, open, connected; `u_n ∈ 𝒩_N`, `u_n → u` in `L¹_loc(Ω)`, `u ∈ W^{1,1}_loc(Ω)`.
Then `u ∈ 𝒩_N`. Second part: weak (weak-*) convergence in `W^{1,p}(Ω)`, `1 ≤ p ≤ ∞`, implies the same.

Chain of results (Lean name in brackets):

```
Lemma 2.1 [lemma_2_1]  affine functions: L¹(K)-convergence ⇒ convergence in 𝒜
Lemma 2.2 [lemma_2_2]  q·1{z>0} ∈ W^{1,1}(B), B∩H≠∅  ⇒  q = A·z
 │
Prop 3.1 [prop_3_1, Sorting]  subsequence; clusters C_k; limits θ(k); affine part ℓ_n;
 │      (i) [prop_3_1_i] clusters with H_k ∩ Ω = ∅ vanish locally;
 │      (ii) [prop_3_1_ii] |K| = N ⇒ ℓ_n constant
 ▼
Prop 4.1 [prop_4_1]  P_{k,n} = Σ_{C_k} a_i θ_i → A_k θ(k) in 𝒜
Prop 4.1' [prop_4_1_local]  (repaired, see §3) v_{k,n} → A_k σ(z_k) in L¹(B) for balls B meeting no other H_j
 ▼
Prop 5.1 [prop_5_1]  u = Σ_{k∈K} A_k σ(z_k) + ℓ a.e. on Ω, ℓ_n → ℓ in 𝒜   (repaired proof)
 ▼
Thm 1.1 [theorem_1_1]  count neurons: |K| ≤ N−1 ⇒ ℓ costs ≤1 neuron by (2.2); |K| = N ⇒ ℓ constant
Thm 1.1(b) [theorem_1_1_weak]  Rellich on balls ⇒ L¹_loc convergence ⇒ (a)
Cor 6.1 [corollary_6_1]  minimisers of coercive, weakly l.s.c. energies
Cor 6.2 [corollary_6_2]  φ·𝒩_N with φ locally Lipschitz, positive
```

## 2. Modelling choices (the things a reviewer should check)

* `Rd d := EuclideanSpace ℝ (Fin d)`, Lebesgue `volume`; networks as `Fin N`-indexed sums with unit weights `‖w_i‖ = 1`. "At most N neurons" is encoded by `a_i` allowed to be 0.
* `NN Ω N` is pointwise on Ω; `NN_ae` is the a.e. version used for the conclusion, matching "agrees a.e. with a network".
* Mathlib has only Bessel-potential Sobolev spaces (`Mathlib/Analysis/Distribution/Sobolev.lean`), not `W^{1,p}_loc`. So `HasWeakDeriv`/`InW11loc`/`InW1p` are defined by test functions `ContDiff ℝ ∞` with compact support in Ω.
* `TendstoL1` uses `lintegral` of `‖·‖ₑ`, avoiding integrability side conditions.
* Weak convergence in `W^{1,p}` (`WeakConvW1p`) tests values and each weak partial derivative against `L^{p'}` (`ENNReal.conjExponent`), which gives weak-* for `p = ∞`.
* `Sorting Ω N a θ0 c` is the output of Prop 3.1 for a fixed subsequence. It records the sign flips `θ = ±θ0`, the cluster map `cls : Fin N → Option (Fin L)` (`none` = affine neuron), the limits `θs`, and the identity `un = Σ_k v_{k,n} + ℓ_n` on Ω. Flips are part of the statement, so the (2.1) step is not hidden.
* Corollary 6.1: coercivity says sublevel sets are bounded in `W^{1,p}` (the function and some weak gradient have bounded `L^p` norm). I did not use an abstract norm, because an arbitrary `nrm` would make the compactness axiom unsound. `E` is assumed a.e.-invariant.

## 3. Gap found in the paper (must be fixed before formalising Prop 5.1)

**G1. The uniform estimate (5.2) is false, and the monotonicity step behind it is invalid.**
The paper says each neuron of `v_{k,n}` is monotone on the segment `[x−, x+]` and therefore `v_{k,n}(x)` lies between `v_{k,n}(x±)`. Monotone summands with *signed* coefficients `a_{i,n}` do not give a monotone sum, so the betweenness fails.

Counterexample (checked numerically at δ = 2^{-1}, …, 2^{-5}): `d = 1`, `Ω = (−1,1)`, `θ(k) = (1,0)`, three neurons with biases `−δ, 0, δ` and coefficients `M, −2M, M`, where `Mδ = 1`.
Then `P_{k,n} = 0` (so `A_k = 0`), but `v_{k,n}` is a tent of height `Mδ = 1` at `x = 0`. So `sup|v_{k,n}| = 1` for all `δ = 2^{-n}`, and (5.2) fails. The `L¹` norm does go to 0 here, which is what is needed.

**Repair (the theorem and Prop 5.1 are still true; I have not found another gap).**
1. *Prop 4.1′ (local L¹ version).* Let `B` be a ball with `closure B ⊆ Ω` and `B ∩ H_j = ∅` for `j ≠ k`. For large `n`, every `v_{j,n}` (`j ≠ k`) is affine on `B` (constant sign of each `z_{i,n}` on `B`) and `v_{j,n} = 0` on `B` for `j ∉ K`. So `v_{k,n} = u_n − m'_n` on `B` with `m'_n ∈ 𝒜`. Take `K' ⊂ B⁻` compact with interior: there `v_{k,n} = 0`, so `m'_n = u_n → m` in `L¹(K')`, hence `m'_n → m` in 𝒜 (Lemma 2.1). So `v_{k,n} → u − m` in `L¹(B)`. Section 4 gives `u − m = A_k z_k 1{z_k>0}` on `B` (Lemma 2.2 applies since `closure B ⊂ Ω`). Hence `v_{k,n} → A_k σ(z_k)` in `L¹(B)`. `A_k` is the global limit of `P_{k,n}`, so it does not depend on `B`.
2. *Prop 5.1.* Let `U = Ω \ ⋃_j H_j`. It is open, non-empty, and has full measure in Ω. Pick a ball `B_0 ⊂⊂ U`. On `B_0` every `v_{k,n}` with `k ∉ K` vanishes eventually, and Prop 4.1′ applies to every `k ∈ K`. So `ℓ_n = u_n − Σ_k v_{k,n} → u − Σ_k A_k σ(z_k)` in `L¹(B_0)`, and Lemma 2.1 gives `ℓ_n → ℓ` in 𝒜 and the identity a.e. on `B_0`. The same argument works on every ball in `U`. The limit `ℓ` is unique, so the identity holds on a.e. of `U`, hence of Ω.

The Lean statement `prop_5_1` is the repaired statement; `prop_4_1_local` is the replacement for (5.2). The docstrings in the file record this.

Other steps I checked and found correct: Prop 3.1 (bound `|b_{i,n}| ≤ ρ`, class counting for (ii), sign flips via (2.1)); Lemma 2.2 (the (2.3) computation and `χ(mz) → 0`); Lemma 2.1; (2.2); Prop 4.1 (choice of `x_0`); the Rellich step; Cor 6.1 and 6.2; Example 6.4 (connectedness is used in Prop 3.1, and `u(0⁻) ≠ u(0⁺)`); Remark 5.2 (`|x| = 2σ(x) − x`, and `|x| ∉ 𝒩_1`).

## 4. Axioms (standard, not in Mathlib; the paper's own lemmas are *not* axioms)

| name | content | used by |
|---|---|---|
| `rellich_weak_to_strong` | weakly convergent in `W^{1,1}(B)` ⇒ strongly in `L¹(B)` (Rellich–Kondrachov on a ball) | Thm 1.1(b) |
| `gauss_green_halfspace` | `∫_{z>0} ∂_w φ = −∫_H φ dH^{d−1}` for `φ ∈ C_c^∞` | Lemma 2.2 |
| `w1p_weak_subseq_compact` | bounded in `W^{1,p}`, `1<p≤∞` ⇒ weakly (weak-*) convergent subsequence | Cor 6.1 |

If Mathlib later gets a Gauss–Green/divergence theorem for half-spaces, `gauss_green_halfspace` can go. Alternatively Lemma 2.2 can be proved by Fubini and the 1-D fundamental theorem of calculus in coordinates adapted to `w`, which avoids surface measures.

## 5. Proof work per item (estimate: S/M/L)

1. **Infrastructure (S).** Prove `relu_reflect` (case split). Prove `affine_one_neuron` (`σ` on the non-negative argument, with `|x| ≤ ρ` on Ω).
2. **Lemma 2.1 (M).** Show `p ↦ ‖affFun p‖_{L¹(K)}` is a norm on the finite-dimensional space `E×ℝ` (interior of `K` non-empty and the affine-zero argument). Use equivalence of norms (`LinearMap` on a finite-dimensional space). Then `Cauchy ⇒ convergent`, and `g = ℓ` a.e. by `L¹` uniqueness.
3. **Lemma 2.2 (M/L).** Gauss–Green with `φ = ψ·χ(m z_θ)`, then dominated convergence `→ 0`, and `∫_H qψ = 0 ∀ψ ⇒ q|_H = 0`. Needs the weak-derivative `HasWeakDeriv` plumbing with `fderiv` and `ψ ∈ C_c^∞(B)`.
4. **Prop 3.1 (L).** Work in `ℝ^d × ℝ` (unit sphere is compact). Subsequence via Bolzano–Weierstrass, `|b| ≤ ρ` from a point of Ω on each hyperplane. Classes by `θ_i = ±θ_j` on limits. Sign flip and (2.1) absorb affine parts into `ℓ_n`. Then (i) by uniform convergence on compact `D`, (ii) by counting.
5. **Prop 4.1 and 4.1′ (M).** Choose `x_0 ∈ H_k ∩ Ω` avoiding other hyperplanes, and a ball; sign arguments give `v_{j,n}` affine on balls; combine with Lemma 2.1 and Lemma 2.2.
6. **Prop 5.1 (M).** Repaired version (§3), using `B_0 ⊂⊂ U` and countably many balls; uses `Lemma 2.1` once to fix `ℓ`.
7. **Thm 1.1 (M).** Choose the data for each `u_n` (`choose`), apply Prop 3.1 and 5.1, and count neurons: `|K| ≤ N−1` ⇒ at most one neuron for `ℓ` via (2.2) plus the constant; `|K| = N` ⇒ `ℓ` constant (3.1(ii)). Output `u ∈ NN_ae`.
8. **Thm 1.1(b), Cor 6.1, 6.2 (S–M).** Restrict to balls, use `rellich_weak_to_strong` and `TendstoL1loc`; minimiser via `w1p_weak_subseq_compact` and `hlsc`; products with `φ` via the product rule for `W^{1,1}_loc` with a locally Lipschitz `1/φ`.

Suggested order: 1 → 2 → 3 → 4 → 5 → 6 → 7 → 8. Steps 2 and 3 can be proved first in isolation. Step 4 is the bulk of the combinatorics.

## 6. Test cases to add once the proofs exist

* Example 6.3: `nσ(x+1/n) − nσ(x)` on `(−1,1)` converges to `1{x>0}`, which is not in `W^{1,1}_loc`. Checks that the hypothesis `InW11loc` is needed.
* Example 6.4: `(n+1)σ(x+1/n) − nσ(x)` on `(−1,0) ∪ (0,1)` converges in `L¹_loc` to a function that is not a network. Checks that connectedness is needed.
* Remark 5.2: `|x| ∈ 𝒩_2 \ 𝒩_1` on `(−1,1)`.

These are not in the statement file yet.
