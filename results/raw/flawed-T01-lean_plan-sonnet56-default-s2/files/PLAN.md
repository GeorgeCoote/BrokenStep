# Lean 4 formalisation plan for Theorem 1.1

Companion file: `lean/Skeleton.lean` (type-checks with Mathlib; unfinished proofs are `sorry`).

## 0. A gap in the paper: Lemma 5.1

**The problem.** The proof sets `D(g) = Sg − gS` and claims `D(g) = g′·D(z)`. The product rule is
`D(gh) = D(g)∘h + g∘D(h)`, and multiplication operators do not commute with `D(g)` unless `S` is
already `Λ`-linear, which is what is being proved. So the formula does not follow. It is false for a
general `F`-linear `S`, in every characteristic: take `S` = "constant term" and `g = z²`
(`paper_identity_fails`, proved in Lean).

**The lemma is still true**, and so is the theorem, given the other steps. Replacement proof:

1. `SA = A⁻¹S` implies that `S` commutes with `A + A⁻¹ = q`, hence with `y := q − 2 = zw`.
2. `w` has a simple zero at `z = c² ≠ 0`, so every `g ∈ Λ` is, for every `n`, a polynomial in `y`
   modulo `yⁿΛ`: `g = P(y) + yⁿg'` (`approx`).
3. Hence `Sg − gS = yⁿ(Sg' − g'S)`.
4. `⋂ yⁿΛ = 0` (Krull), so `Sg = gS`.

This is proved in Lean without `sorry` (`linear_of_comm_y`). It works in all characteristics and uses
only `u ≠ 0, 1`. Turning it into Lemma 5.1 as stated (`lemma_5_1`) is still to be done, and is only
transport through `V ≅ Λ²`.

I checked the other steps by hand and found no further problem. That is not a machine check; the
`sorry`s below are where it happens. I also checked the expansion of `A(e₁)` in Example 8.1 with sympy.

## 1. Axioms

**None.** The proof is self-contained. The results of Wonenburger, Djoković, Hoffman–Paige and
de Seguins Pazzis appear only in the introduction and remarks. The degree, order and unit facts for
Laurent polynomials that I did not find in Mathlib are elementary and should be proved.

## 2. Modelling decisions

| Paper | Lean | Reason |
|---|---|---|
| column-finite matrices | `Module.End F (ℕ →₀ F)`, with `entry` | Each column is finitely supported by type. `entry_mul` checks that composition is the matrix product. |
| indices 1, 2, … | 0, 1, … | `e n` is the paper's `e_{n+1}`. |
| `V = F[t^±]`, `Λ = F[z^±]` | two copies of `F[T;T⁻¹]`, linked by `ι : z ↦ t²` | An `Algebra Λ V` instance would clash with `Algebra.id`. |
| `Λ`-linear maps | `matOp : M₂ F →+* Module.End F (V F)` | Section 6 becomes pure matrix algebra. |
| `A^i`, `i ∈ ℤ` | `Aunit u ^ i` in `(M₂ F)ˣ` | The inverse is the adjugate. |
| "at least four elements" | `4 ≤ ENat.card F` | Covers infinite fields. |

## 3. Key statements

Hypotheses are abbreviated here; the file has the exact versions.

```lean
-- definitions
abbrev CF := Module.End F (ℕ →₀ F)
def entry (a : CF F) (i j : ℕ) : F := a (Finsupp.single j 1) i
def IsLower (a : CF F)    : Prop := ∀ i j, i < j → entry a i j = 0
def IsLowerUni (a : CF F) : Prop := IsLower a ∧ ∀ i, entry a i i = 1
def Periodic4 (a : CF F)  : Prop := ∀ i j, entry a (i+4) (j+4) = entry a i j
def IsProdTwoInvol {G} [Monoid G] (g : G) : Prop := ∃ a b : G, a^2 = 1 ∧ b^2 = 1 ∧ g = a*b

def Am : M₂ F := !![p u, -(T 1 * r u); r u, s u]
def A  : (Module.End F (V F))ˣ            -- matOp of Am
def h  : V F := T 1 - C (c u ^ 2) * T (-1)
def e (n : ℕ) : V F := h u ^ (n/2) * if Even n then 1 else tc u      -- tc = t - c

-- target
theorem theorem_1_1 (hF : 4 ≤ ENat.card F) :
    ∃ a P : (CF F)ˣ, IsLowerUni (a : CF F) ∧ IsLower (P : CF F) ∧
      Periodic4 (a : CF F) ∧ Periodic4 (P : CF F) ∧ P * a * P⁻¹ = a⁻¹ ∧ ¬ IsProdTwoInvol a

-- intermediate results
theorem lemma_3_1b : Am u + Ai u = q u • 1 ∧ (Am u - 1)^2 = y u • Am u
theorem lemma_3_1c : Jm F * Am u = Ai u * Jm F
theorem lemma_4_1 (k) : range ((A-1)^(2*k)) = range (mulOp (ι (w u)^k)) ∧
                        range ((A-1)^(2*k+1)) = range (mulOp (ι (w u)^k * tc u))
theorem prop_4_2_basis : ∃ b : Module.Basis ℕ F (V F), ⇑b = e u
theorem prop_4_2_A (n) : (A - 1) (e u n) ∈ span F (e u '' Set.Ioi n)
theorem lemma_5_1 (S) (hS : S * A = A⁻¹ * S) : ∃ M : M₂ F, matOp F M = S
theorem lemma_6_1 (M) (hM : M * Am u = Am u * M) : ∃ α β : Λ F, M = α • 1 + β • Am u
theorem lemma_6_2 (α β) (hβ : β ≠ 0) :
    ordΛ (α^2 + q u*α*β + β^2) = min (ordΛ (α+β) + ordΛ (α+β)) (ordΛ β + ordΛ β + 1)
theorem prop_6_3 (α β) (hd : IsUnit (α • 1 + β • Am u).det) :
    ∃ l j i, l ≠ 0 ∧ α • 1 + β • Am u = (C l * T j) • ↑(Aunit u ^ i)
theorem prop_7_1 (S) (hS : S * A u * S⁻¹ = (A u)⁻¹) :
    ∃ l j i, l ≠ 0 ∧ ↑S = mulOp (C l * T (2*j)) * ↑(A u ^ i) * mulOp (T 1) ∧
      (↑S)^2 = mulOp (C (l^2) * T (4*j+2))
```

## 4. Current state of the skeleton

**Proved:**
- the replacement for Lemma 5.1 (`approx`, `y_not_isUnit`, `linear_of_comm_y`);
- `paper_identity_fails`;
- the deductions `sq_ne_one` (from `prop_7_1`) and `not_prod` (from `sq_ne_one`);
- the final assembly of `theorem_1_1`, apart from five transport facts marked `sorry` inside it.

So the statements fit together down to the main theorem. `theorem_1_1` still depends on `sorryAx`.
A `sorry`d statement has only been type-checked, so its truth is not yet machine-verified.

## 5. Work packages, in suggested order

Difficulty: E = routine, M = some work, H = the fiddly parts.

| # | Items | Approach | Diff. |
|---|---|---|---|
| 1 | `splitFun_bijective` | Show that coefficients `2n` and `2n+1` of `split v` are coefficient `n` of `v 0` and `v 1`. Everything on `V` depends on this. | M |
| 2 | `det_Am`, `trace_Am`, `lemma_3_1b/c`, `eq_6_1` | Push `C` through ring operations, then `ring`; `ext i j; fin_cases`. Cayley–Hamilton for 2×2. | E |
| 3 | `matOp_J`, `matOp_scalar` | Evaluate on `split v`, using `t² = ι z`. | E |
| 4 | `degree_mul`, `ordΛ_mul`, `ordΛ_add_of_lt`, `isUnit_iff_monomial` | Either `AddMonoidAlgebra.supDegree_mul`, or write `g = T(-n) * toLaurent f` and use the polynomial lemmas. Get `ord` from `degree` through `LaurentPolynomial.invert`. | M |
| 5 | `lemma_2_1` | Look at the smallest index with a nonzero coefficient. | E |
| 6 | `det_Cm`, `A_sub_one`, `lemma_4_1` | A unit factor does not change the range of a multiplication. Even and odd powers follow from `(A−1)² = zwA`. | M |
| 7 | `prop_4_2_basis`, `prop_4_2_A` | Apply `lemma_2_1` to `X n = range ((A−1)^n)`. Show `t ∓ c` is a non-unit by evaluating at `±c`. For spanning, the span is closed under `t` and `t⁻¹` and contains 1. In characteristic 2, `t−c = t+c`, and the argument still works. | H |
| 8 | `eq_4_3`, `h_sq_mem`, `h_sq_mul_e` | Ring identities and `Nat` parity. | E |
| 9 | `lemma_5_1` | Conjugate by `split`, apply `linear_of_comm_y`, take `LinearMap.toMatrix'`. | E |
| 10 | `lemma_6_1` | Entries (0,0) and (1,0). `s − p = −z(r + u(u+1))`, and `u(u+1)z` is a unit. Needs `u ≠ −1`. | M |
| 11 | `lemma_6_2` | Substitute `γ = α+β`; three terms with a unique minimal order. Treat `γ = 0` separately. | M |
| 12 | `prop_6_3` | Define `βᵢ` as the coefficient in `AⁱT`. Prove the recurrence by `Int` induction, then take `i` minimising `degree βᵢ` with `Nat.find`. Treat some `βᵢ = 0` first. | H |
| 13 | `prop_7_1` | `St⁻¹` commutes with `A` (uses `t²` central). Then 6.1, 6.3 and `tAⁱ = A⁻ⁱt`. | M |
| 14 | The five transport facts in `theorem_1_1`, `entry_mul`, `exists_admissible` | `b.repr`; triangularity from 7 and 8; periodicity from `h²` commuting with `A` and `t`. | M |

Packages 2–5 are independent of each other and can be done in parallel. Package 12 needs only 2 and 4,
so Section 6 can proceed without the basis work in 7.

Suggested split into files: `Defs` (§0–1), `Laurent` (4), `Automorphism` (2–3), `Basis` (5–8),
`Linearity` (9), `Matrices` (10–12), `Main` (13–14).

**Out of scope:** Examples 8.1–8.2 and Remarks 8.3–8.4. None is needed for Theorem 1.1, and Remark 8.4
would need the finite-dimensional two-involution theorem, which I would not expect to get for free.

## 6. Checking

```
cd ~/mathlib_env && lake env lean <path>/lean/Skeleton.lean
```
When the work is finished, `#print axioms Reversible.theorem_1_1` should list only `propext`,
`Classical.choice` and `Quot.sound`.
