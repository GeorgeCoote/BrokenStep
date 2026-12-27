# Formalising Theorem 1.1 in Lean 4 / Mathlib

The skeleton is in [`Theorem11.lean`](Theorem11.lean). It compiles with Lean/Mathlib v4.37.1.

```
cd ~/mathlib_env && lake env lean <absolute path>/Theorem11.lean
```

## 0. Status

- **Proved:** `theorem_1_1` and Proposition 7.1 (`conjugator_sq_ne_one`), *from the statements below*. The interfaces therefore fit together.
- **Also proved:** the computations that check the transcription of the definitions: `det_Amat`, `trace_Amat`, `det_Cmat`, `A_sub_one`, `t_A_t_inv`, `det_pencil`, the two formulas (4.3) and `h_sq_mul_e`.
- **Open:** 35 declarations still use `sorry`. So `#print axioms` shows `sorryAx`: Theorem 1.1 is **not yet verified**.
- **Axioms:** none declared and none needed. The paper's proof is self-contained. The cited results [1]–[7] appear only in the introduction and remarks.
- **The paper:** I checked Sections 3–7 by hand and found no gap. I also checked the column in Example 8.1 by computer. The remarks and examples of Section 8 are out of scope.

## 1. Design decisions

| Topic | Choice | Reason |
|---|---|---|
| `V = F[t,t⁻¹]` | `LaurentPolynomial F` | domain, degree and `T n` already exist |
| `Λ = F[z,z⁻¹]` | the same type, with `ι : z ↦ t²` | no `Algebra Λ V` instance, which would clash with `Algebra.id` |
| Λ-linear maps | `Matrix (Fin 2) (Fin 2) Λ`, carried to `End F V` by the algebra map `ρ` | Section 6 becomes plain matrix algebra |
| `GL(V)` | `(Module.End F V)ˣ` | powers, inverses and `group` work |
| `GL_cf(F)` | `(Module.End F (ℕ →₀ F))ˣ`, with `entry g i j` | column-finiteness holds by construction |
| Indices | 0-based: `e n` is the paper's `e_{n+1}` | `e (2k) = h^k`, `e (2k+1) = h^k (t-c)` |

The only bridge between the two rings is `Φ : (Fin 2 → Λ) ≃ₗ[F] V`, `(a, b) ↦ ι a + t · ι b`.

## 2. What a reader must trust

Only these need to be compared with the paper. `entry_mul` and `existsUnique_of_colFinite` show that the model of `GL_cf` is faithful, so they should be proved even though the main theorem does not use them.

```lean
abbrev ColEnd := Module.End F (ℕ →₀ F)
abbrev GLcf := (ColEnd F)ˣ
noncomputable def entry (g : ColEnd F) (i j : ℕ) : F := g (Finsupp.single j 1) i
def IsLower (g : ColEnd F) : Prop := ∀ i j, i < j → entry g i j = 0
def IsUnitriangular (g : ColEnd F) : Prop := IsLower g ∧ ∀ i, entry g i i = 1
def IsPeriodic4 (g : ColEnd F) : Prop := ∀ i j, entry g (i + 4) (j + 4) = entry g i j
def IsProdTwoInvolutions {G : Type*} [Monoid G] (g : G) : Prop :=
  ∃ a b : G, a ^ 2 = 1 ∧ b ^ 2 = 1 ∧ g = a * b

theorem theorem_1_1 (hF : 4 ≤ ENat.card F) :
    ∃ A₀ P : GLcf F,
      IsUnitriangular A₀.val ∧ IsLower P.val ∧
      P * A₀ * P⁻¹ = A₀⁻¹ ∧
      ¬ IsProdTwoInvolutions A₀ ∧
      IsPeriodic4 A₀.val ∧ IsPeriodic4 P.val
```

## 3. Key definitions

```lean
noncomputable def p : Λ F := 1 + C (2 * u - 1) * T 1 + C (u ^ 2) * T 2
noncomputable def r : Λ F := C (u - 1) + C (u ^ 2) * T 1
noncomputable def s : Λ F := 1 - C (u ^ 2) * T 1
noncomputable def w : Λ F := C (u ^ 2) * T 1 - C ((u - 1) ^ 2)
noncomputable def q : Λ F := 2 + T 1 * w u
noncomputable def Amat : Mat F := !![p u, -(T 1 * r u); r u, s u]
noncomputable def Jmat : Mat F := !![0, T 1; 1, 0]
noncomputable def c : F := -(u - 1) / u
noncomputable def h : V F := T 1 - C (c u ^ 2) * T (-1)
noncomputable def e (n : ℕ) : V F := h u ^ (n / 2) * (T 1 - C (c u)) ^ (n % 2)
noncomputable def W (n : ℕ) : Submodule F (V F) := LinearMap.range (((A u).val - 1) ^ n)
noncomputable def ord (f : Λ F) : WithTop ℤ := f.coeff.support.min
```

`A u` and `tV` are the units `ρ (Amat u)` and `ρ Jmat`.

## 4. Important intermediate results

```lean
-- Lemma 4.1
theorem W_even (hu0 : u ≠ 0) (k : ℕ) : W u (2 * k) = mulRange (ι (w u) ^ k)
theorem W_odd (hu0 : u ≠ 0) (k : ℕ) :
    W u (2 * k + 1) = mulRange (ι (w u) ^ k * (T 1 - C (c u)))
-- Proposition 4.2
theorem W_eq_span (hu0 : u ≠ 0) (hu1 : u ≠ 1) (n : ℕ) :
    W u n = Submodule.span F (e u '' Set.Ici n)
-- Lemma 5.1
theorem commute_z_of_conj (hu0 : u ≠ 0) (hu1 : u ≠ 1) (S : EndV F)
    (hS : S * (A u).val = ((A u)⁻¹).val * S) : Commute S (mulV (T 2))
-- Lemma 6.1
theorem commutant (hu0 : u ≠ 0) (hu1 : u ≠ 1) (hu2 : u ≠ -1) (M : Mat F)
    (hM : Commute M (Amat u)) : ∃ α β : Λ F, M = α • 1 + β • Amat u
-- Lemma 6.2
theorem ord_norm (hu1 : u ≠ 1) (α β : Λ F) (hβ : β ≠ 0) :
    ord (α ^ 2 + q u * α * β + β ^ 2) = min (2 • ord (α + β)) (2 • ord β + 1)
-- Proposition 6.3
theorem unit_pencil (hu0 : u ≠ 0) (hu1 : u ≠ 1) (α β : Λ F)
    (hdet : IsUnit (α • (1 : Mat F) + β • Amat u).det) :
    ∃ a : F, a ≠ 0 ∧ ∃ j i : ℤ,
      α • (1 : Mat F) + β • Amat u = (C a * T j : Λ F) • (↑(Aunit u ^ i) : Mat F)
-- Proposition 7.1 (proved from the above)
theorem conjugator_sq_ne_one (hu0 : u ≠ 0) (hu1 : u ≠ 1) (hu2 : u ≠ -1)
    (S : (EndV F)ˣ) (hS : S * A u * S⁻¹ = (A u)⁻¹) : S ^ 2 ≠ 1
```

## 5. Dependencies

```
deg_mul, ord_mul ─► isUnit_iff ─┬─► e_mem_W ─┐
                                │            ├─► flag_lemma ─► Prop 4.2 ─► A, t lower and periodic ─┐
Φ, ρ (bridge) ─► Lemma 4.1 ─────┼────────────┘                                                     │
                                ├─► Lemma 5.1 ─┐                                                   ├─► Thm 1.1
Lemma 6.1 ──────────────────────┤              ├─► Prop 7.1 ───────────────────────────────────────┘
Lemma 6.2 ─► recurrence, descent ─► Prop 6.3 ──┘
```

## 6. Work packages, in suggested order

Line counts are rough guesses for the remaining proofs.

### WP1. Laurent polynomial groundwork (about 60 lines)

This comes first because Sections 4–6 all depend on it. I found no ready-made lemma in Mathlib for `isUnit_iff` or for additivity of `degree`.

- `deg_mul`: use that leading coefficients multiply in a domain (`AddMonoidAlgebra.supDegree_mul`), or reduce to `Polynomial` with `exists_T_pow`.
- `ord_mul`: show `ord f = -deg (invert f)` and reuse `deg_mul`.
- `isUnit_iff`: from `f * g = 1`, degrees and orders both add to 0. Since `ord ≤ deg`, we get `ord f = deg f`, so `f` is a monomial.

### WP2. Section 6, matrices over Λ (about 140 lines)

This needs only WP1 and can run in parallel with WP3.

- `commutant`: compare the (0,0) and (1,0) entries, as in the paper. `u(u+1)z` is a unit, so `r` divides `M 1 0`.
- `ord_norm`: substitute `α = γ - β`. Then split on `γ = 0`, `ord γ ≤ ord β` and `ord γ > ord β`. In each case one term has strictly smallest order.
- `pencil_recurrence`: induct over `ℤ` using Cayley–Hamilton, `A² = qA − 1` and `A⁻¹ = q − A`.
- `no_descent`: `ord_norm` gives `ord (b i) ≥ 0`. Choose `i` minimising the natural number `deg (b i)` with `Nat.find`, then compare degrees.
- `unit_pencil`: rescale by a power of `z` so that the determinant exponent is 0 or 1. Split on whether some `b i = 0`.

### WP3. The bridge `Φ`, `ρ` (about 90 lines)

- `Φfun_bijective`: `ι a` is supported on even exponents and `t · ι b` on odd ones.
- `ρ_injective`, `ρ_scalar`, `tV_apply`: apply `ρ_apply` and `Φ_apply`.
- `commute_z_iff`: the columns of `M` are `Φ⁻¹(S 1)` and `Φ⁻¹(S t)`. Extend from monomials by linearity. Commuting with the unit `z` implies commuting with `z⁻¹`.
- `isUnit_ρ_iff`: an inverse of `ρ M` commutes with `z`, so it is some `ρ N`. Injectivity gives `M * N = 1`.

### WP4. Section 4, the triangular basis (about 160 lines)

- `A_add_inv`, `A_sub_one_sq`: apply `ρ` to Cayley–Hamilton.
- `W_even`: `(A-1)^(2k) = (zw)^k A^k`, where `A^k` is surjective and `z` is a unit.
- `W_odd`: use `A_sub_one`, which is already proved, together with `det_Cmat`.
- `e_mem_W`: membership follows from `w = u² t h`. For non-membership, cancel `h^k` and note that `t ∓ c` is not a unit (`isUnit_iff`).
- `span_e`: the span contains 1 and is closed under `t` (by (4.3)) and under `t⁻¹ = c⁻²(t − h)`.
- `linearIndependent_e`, `W_eq_span`: both come from `flag_lemma`, which is Lemma 2.1.

### WP5. Section 5, Λ-linearity (about 50 lines)

- `iInf_range_eq_bot`: a non-zero multiple of `(a − t²)ⁿ` has `deg − ord ≥ 2n`.
- `commute_z_of_conj`: set `D = Sz − zS`, derive `D z = (c² − z) D`, induct, and apply the previous lemma.

### WP6. Transfer to matrices (about 80 lines)

- `isLower_toCF` and `isPeriodic4_toCF` are generic in the basis.
- `A_unitriangular`: use `W_eq_span` and `(A − 1) W n = W (n+1)`.
- `t_lower`: use (4.3).
- Periodicity: `h² ∈ Λ`, so multiplication by it commutes with every `ρ M`. Then use `h_sq_mul_e`.
- `entry_mul`, `existsUnique_of_colFinite`, `exists_admissible`: routine.

## 7. Risks

- **Coercions** between `Mat`, `(Mat)ˣ`, `End F V` and `(End F V)ˣ`. Keep statements about powers at the unit level and move them with `map_zpow`.
- **`simp` loops** on `T` and `C`. `T_add` and `T_pow` rewrite in directions that can fight each other. Use `simp only` with explicit lists, then `ring`.
- **Characteristic 2** (for example `F₄`) is allowed. Never divide by 2 and never assume `-1 ≠ 1`.
- **Open statements** were checked against the paper's arguments by hand only. One may still need a small change once its proof is attempted.
