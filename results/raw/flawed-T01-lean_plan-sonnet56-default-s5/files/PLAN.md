# Plan: formalising Theorem 1.1 in Lean 4 / Mathlib

Companion file: `Theorem11.lean`. It type-checks on the installed toolchain with no errors.
35 declarations still use `sorry`. No `axiom` is declared.

**No literature axioms are needed.** Wonenburger, Djoković, Hoffman–Paige and de Seguins Pazzis
appear only in the introduction and remarks. The proof of Theorem 1.1 is self-contained.

## 1. A gap in the paper (Lemma 5.1)

The paper sets `D(g) = Sg − gS` and claims `D(g) = g′·D(z)`. `D` takes values in `End_F V`,
where multiplying by `z` on the left and on the right differ. So one only has
`D(z²) = D(z)∘z + z∘D(z)`, and the line `0 = D(q) = (2u²z − m²)·D(z)` is unjustified.
The formula is false for general `S`: take `S(g) = (constant coefficient of g)`
(`paper_derivation_formula_fails`, proved).

**The lemma is still true, and so is the theorem by this route.** Replacement, fully proved
in the Lean file. Put `y = q − 2 = z·w = u²z·(z − c²)`.

1. `F[y]` is `y`-adically dense in `Λ`. Induct on `n`: if `g − π(y) = yⁿa`, then `y` divides
   `a − a(c²)`, so add `a(c²)·Xⁿ` to `π`. (`approx`)
2. `⋂ yⁿΛ = 0`, by Krull's intersection theorem. (`separated`)
3. So an `F`-linear `f : Λ → Λ` commuting with `y` satisfies `f g = g · f 1`.
   (`end_commuting_with_y`)
4. Apply this to the four coordinate maps of `S : Λ² → Λ²`. (`linear_of_commute_q`)

This shows that commuting with `q` alone forces `Λ`-linearity. It uses `u ∉ {0, 1}`.

I checked the other computations in §§3–7 by hand and found no further problem.
Lean will check them only as the `sorry`s are filled.

## 2. Design decisions

| Paper | Lean | Reason |
|---|---|---|
| column-finite matrices | `Module.End F (ℕ →₀ F)` with `entry` | column-finiteness is automatic |
| `Λ = F[z^±1]` | `F[T;T⁻¹]` | Mathlib's Laurent polynomials |
| `V = F[t^±1]` | `QuadraticAlgebra Λ z 0` | basis `1, t`; norm test for units; avoids a second `Algebra` instance of `F[T;T⁻¹]` on itself |
| `A`, `t` | `V ≃ₗ[Λ] V` | `Λ`-linearity by type; `A ^ (i : ℤ)` is available |
| §6 | `Matrix (Fin 2) (Fin 2) Λ` | independent of `V` |
| indices 1, 2, … | 0, 1, … | `e (2k) = hᵏ`, `e (2k+1) = hᵏ(t − c)` |

One thing to review by eye is `MainStatement`, since everything else is checked against it.

## 3. Key definitions

```lean
abbrev CFEnd := Module.End F (ℕ →₀ F)
noncomputable def entry (φ : CFEnd F) (i j : ℕ) : F := φ (Finsupp.single j 1) i
def IsLowerTriangular (φ : CFEnd F) : Prop := ∀ i j, i < j → entry F φ i j = 0
def IsLowerUnitriangular (φ : CFEnd F) : Prop :=
  IsLowerTriangular F φ ∧ ∀ i, entry F φ i i = 1
def IsPeriodic (n : ℕ) (φ : CFEnd F) : Prop := ∀ i j, entry F φ (i + n) (j + n) = entry F φ i j
def IsProductOfTwoInvolutions {G : Type*} [Group G] (g : G) : Prop :=
  ∃ a b : G, a ^ 2 = 1 ∧ b ^ 2 = 1 ∧ g = a * b
def MainStatement : Prop :=
  ∃ A P : (CFEnd F)ˣ,
    IsLowerUnitriangular F A.val ∧ IsLowerTriangular F P.val ∧
    P * A * P⁻¹ = A⁻¹ ∧ ¬ IsProductOfTwoInvolutions A ∧
    IsPeriodic F 4 A.val ∧ IsPeriodic F 4 P.val

theorem theorem_1_1 (F : Type*) [Field F] (hF : (4 : ℕ∞) ≤ ENat.card F) : MainStatement F

abbrev Lam := F[T;T⁻¹]                              -- z = T 1
abbrev V := QuadraticAlgebra (Lam F) (T 1) 0        -- t = ⟨0, 1⟩
structure Admissible (u : F) : Prop where
  ne_zero : u ≠ 0
  ne_one : u ≠ 1
  ne_neg_one : u ≠ -1

noncomputable def p : Lam F := 1 + C (2 * u - 1) * T 1 + C (u ^ 2) * T 2
noncomputable def r : Lam F := C (u - 1) + C (u ^ 2) * T 1
noncomputable def s : Lam F := 1 - C (u ^ 2) * T 1
noncomputable def w : Lam F := C (u ^ 2) * T 1 - C ((u - 1) ^ 2)
noncomputable def q : Lam F := 2 + T 1 * w u
def c : F := -(u - 1) / u
noncomputable def Amat : Matrix (Fin 2) (Fin 2) (Lam F) := !![p u, -(T 1) * r u; r u, s u]
noncomputable def A : V F ≃ₗ[Lam F] V F            -- matrix `Amat` in the basis 1, t
noncomputable def P : V F ≃ₗ[Lam F] V F            -- multiplication by t
noncomputable def W (n : ℕ) : Submodule (Lam F) (V F) :=
  LinearMap.range (((A u).toLinearMap - 1) ^ n)
noncomputable def h : V F := ⟨0, 1 - C (c u ^ 2) * T (-1)⟩
noncomputable def e (n : ℕ) : V F :=
  h u ^ (n / 2) * (if Even n then 1 else t - algebraMap (Lam F) (V F) (C (c u)))
noncomputable def ord (g : Lam F) : WithTop ℤ := g.coeff.support.min
```

## 4. Important intermediate results

```lean
-- §3
theorem det_Amat : (Amat u).det = 1
theorem A_add_A_symm (v : V F) : A u v + (A u).symm v = q u • v
theorem A_sub_one_sq (v : V F) : A u (A u v - v) - (A u v - v) = (T 1 * w u) • A u v
theorem P_A_conj : P * A u * P⁻¹ = (A u)⁻¹
-- §4
theorem mem_W_even (k : ℕ) (v : V F) :
    v ∈ W u (2 * k) ↔ algebraMap (Lam F) (V F) (w u) ^ k ∣ v
theorem mem_W_odd (k : ℕ) (v : V F) :
    v ∈ W u (2 * k + 1) ↔
      algebraMap (Lam F) (V F) (w u) ^ k * (t - algebraMap (Lam F) (V F) (C (c u))) ∣ v
theorem linearIndependent_e (hu : Admissible F u) : LinearIndependent F (e u)
theorem span_e (hu : Admissible F u) : Submodule.span F (Set.range (e u)) = ⊤
theorem W_eq_span (hu : Admissible F u) (n : ℕ) :
    (W u n).restrictScalars F = Submodule.span F (e u '' Set.Ici n)
-- §5 (proved modulo `A_add_A_symm`)
theorem lemma_5_1 (hu : Admissible F u) (S : V F →ₗ[F] V F)
    (hS : ∀ v, S (A u v) = (A u).symm (S v)) (g : Lam F) (v : V F) : S (g • v) = g • S v
-- §6
theorem lemma_6_1 (hu : Admissible F u) (M : Matrix (Fin 2) (Fin 2) (Lam F))
    (hM : M * Amat u = Amat u * M) : ∃ α β : Lam F, M = α • 1 + β • Amat u
theorem lemma_6_2 (hu : Admissible F u) (α β : Lam F) (hβ : β ≠ 0) :
    ord (α ^ 2 + q u * α * β + β ^ 2) = min (2 • ord (α + β)) (2 • ord β + 1)
theorem no_odd_solution (hu : Admissible F u) (β : ℤ → Lam F)
    (hrec : ∀ i, β (i + 1) + β (i - 1) = q u * β i)
    (hnorm : ∀ i, (β i ^ 2 - β (i - 1) * β (i + 1)).degree ≤ 1)
    (hne : ∀ i, β i ≠ 0) (hord : ∀ i, 0 ≤ ord (β i)) : False
theorem prop_6_3 (hu : Admissible F u) (α β : Lam F)
    (hdet : IsUnit (α • 1 + β • Amat u).det) :
    ∃ (l : F) (j i : ℤ), l ≠ 0 ∧
      α • 1 + β • Amat u
        = (C l * T j) • ((AmatU u ^ i : (Matrix (Fin 2) (Fin 2) (Lam F))ˣ) : Matrix _ _ _)
-- §7 (both proved from the statements above and small lemmas)
theorem classify (hu : Admissible F u) (S : V F ≃ₗ[Lam F] V F) (hS : S * A u * S⁻¹ = (A u)⁻¹) :
    ∃ (l : F) (j i : ℤ), l ≠ 0 ∧ ∀ v, S v = (C l * T j) • (A u ^ i) (P v)
theorem prop_7_1 (hu : Admissible F u) (S : V F ≃ₗ[F] V F)
    (hS : ∀ v, S (A u v) = (A u).symm (S v)) : ¬ ∀ v, S (S v) = v
```

`no_odd_solution` isolates the descent in Proposition 6.3. Its hypothesis `degree ≤ 1` covers
both parities `n ∈ {0, 1}` of `det T = μzⁿ`.

## 5. Already proved

- The replacement for Lemma 5.1. `end_commuting_with_y` and `linear_of_commute_q` depend only on
  the three standard Lean axioms. `lemma_5_1` still depends on `A_add_A_symm`.
- The assembly: `classify`, `prop_7_1` and `theorem_1_1` are derived from the other statements.
  This shows that the interfaces fit. They still depend on `sorryAx` through those statements.

## 6. Remaining work, in order

| Stage | Declarations | Method | Difficulty |
|---|---|---|---|
| 1. Identities | `exists_admissible`, `det_Amat`, `p_add_s`, `Amat_mul_inv`, `AmatInv_mul`, `t_sq`, `tUnit`, `det_pencil`, `P_P`, `h_sq` | `ext`, `simp`, `ring`; rewrite `T 2 = T 1 ^ 2`, `T 1 * T (-1) = 1` | routine |
| 2. §3 | `A_add_A_symm`, `A_sub_one_sq`, `P_A_conj` | 2×2 matrix identities pushed through `Matrix.toLin` | routine |
| 3. Degrees and units | `ord_mul`, `degree_mul`, `isUnit_Lam_iff` | `AddMonoidAlgebra.supDegree` / `infDegree` lemmas, or multiply by `T n` and use `Polynomial` | moderate (API) |
| 4. §4 | `mem_W_even`, `mem_W_odd` | show `A − 1 = t(t−c)·u·C` with `C` invertible (det −1), then use `A_sub_one_sq` | moderate |
| | `not_isUnit_t_sub` | `QuadraticAlgebra.isUnit_iff_norm_isUnit`; the norm is `c² − z` | routine |
| | `t_mul_e_even`, `t_mul_e_odd`, `hsq_smul_e` | `t² = ht + c²`, parity of `n` | routine |
| | `lemma_2_1`, `linearIndependent_e`, `W_eq_span` | smallest nonzero coefficient; needs `V` cancellative (`z` is not a square) | moderate |
| | `span_e` | the span is stable under `t` and `t⁻¹` and contains 1 | moderate |
| 5. §6 | `lemma_6_1` | compare two entries; `u(u+1)z` is a unit | moderate |
| | `lemma_6_2` | substitute `α = γ − β`; the three orders `2k, k+j+1, 2j+1` have a unique minimum | moderate |
| | `no_odd_solution` | minimise `degree (β i)` over `i`; then the left side of `hnorm` has degree ≥ 2 | moderate |
| | `prop_6_3`, `toMatrix_A_zpow` | define `βᵢ` through `AⁱT = αᵢ + βᵢA`; case split on `βᵢ = 0` | hardest |
| 6. Transport | `entry_toMat`, `unitriangular_A`, `triangular_P`, `periodic_of_linear` | `W_eq_span` gives triangularity; `hsq_smul_e` gives periodicity | moderate |

Stages 1–3 are independent of each other. Stage 5 needs only stages 1 and 3, so it can run in
parallel with stage 4.

Examples 8.1–8.2 and Remarks 8.3–8.4 are not needed for Theorem 1.1 and are left out.
