# Formalisation plan: Theorem 1.1 in Lean 4 / Mathlib

Companion file: `ReversibleLT.lean`, which holds all the statements below.

## 0. Status

- `ReversibleLT.lean` compiles with no errors.
- All definitions are complete. 40 declarations are left as `sorry`.
- Already proved: the matrix identities (`p+s=q`, `ps+zr²=1`, `A·A⁻¹=1`), the equivalence
  `Φ : Λ² ≃ₗ[F] V`, Proposition 7.1 (from Lemmas 5.1, 6.1, 6.3 and module facts), the GL(V)
  non-factorisation, and `theorem_1_1` itself (from the intermediate results).
- `#print axioms theorem_1_1` gives `propext, sorryAx, Classical.choice, Quot.sound`.
- **No literature axioms are needed.** The paper cites [1], [2], [6] and [7] only in the
  introduction and remarks, never in the proof.
- I checked the paper's computations and case analyses by hand and found no gap. This is not a
  machine check: the 40 `sorry`s are where that would happen.

## 1. Design decisions

| Issue | Choice | Reason |
|---|---|---|
| GL_cf(F) | State the theorem for `Matrix ℕ ℕ F` with a column-finiteness predicate and a `finsum` product. Prove it in `Module.End F V`. | The statement can be audited without reading the construction. `Matrix.mul` requires a finite index type. |
| V and Λ | Both are `LaurentPolynomial F`, linked by `ι : z ↦ t²`. No `Algebra Λ V` instance. | An instance would create a diamond with `Algebra.id`. |
| Λ-linear maps | A ring hom `ρ : Mat₂(Λ) →+* End_F V`, built from `Φ v = ι v₀ + t·ι v₁`. | Gives "matrix in the basis 1, t" once, and Λ-linearity becomes `Set.range ρ`. |
| Indices | 0-based: `e n` is the paper's e_{n+1}. | Periodicity `M (i+4) (j+4) = M i j` is unchanged. |
| deg, ord | `f.coeff.support.max : WithBot ℤ` and `.min : WithTop ℤ`. | `ord 0 = ⊤` matches the paper's ord 0 = ∞. |
| Parameter u | `structure Good (u : F)`: u ∉ {0, 1, −1}. | Passed to each lemma that needs it. |

## 2. Key definitions

```lean
def ColFinite (M : Matrix ℕ ℕ F) : Prop := ∀ j, {i | M i j ≠ 0}.Finite
def cfMul (M N : Matrix ℕ ℕ F) : Matrix ℕ ℕ F := fun i j => ∑ᶠ k, M i k * N k j
def LowerTri (M : Matrix ℕ ℕ F) : Prop := ∀ i j, i < j → M i j = 0
def LowerUni (M : Matrix ℕ ℕ F) : Prop := LowerTri M ∧ ∀ i, M i i = 1
def Periodic4 (M : Matrix ℕ ℕ F) : Prop := ∀ i j, M (i + 4) (j + 4) = M i j

structure IsInvPair (M N : Matrix ℕ ℕ F) : Prop where
  left_cf : ColFinite M
  right_cf : ColFinite N
  mul_eq : cfMul M N = 1
  eq_mul : cfMul N M = 1

def IsProdTwoInvolutions (M : Matrix ℕ ℕ F) : Prop :=
  ∃ S₁ S₂ : Matrix ℕ ℕ F, IsInvPair S₁ S₁ ∧ IsInvPair S₂ S₂ ∧ M = cfMul S₁ S₂

def Theorem11Statement (F : Type*) [Field F] : Prop :=
  ∃ A Ai P Pi : Matrix ℕ ℕ F,
    IsInvPair A Ai ∧ IsInvPair P Pi ∧ LowerUni A ∧ LowerTri P ∧
    Periodic4 A ∧ Periodic4 P ∧ cfMul (cfMul P A) Pi = Ai ∧ ¬ IsProdTwoInvolutions A

theorem theorem_1_1 (hF : (4 : ℕ∞) ≤ ENat.card F) : Theorem11Statement F
```

The construction:

```lean
def p : Lam F := 1 + C (2 * u - 1) * T 1 + C (u ^ 2) * T 2
def r : Lam F := C (m u) + C (u ^ 2) * T 1          -- m u = u - 1
def s : Lam F := 1 - C (u ^ 2) * T 1
def w : Lam F := C (u ^ 2) * T 1 - C (m u ^ 2)
def q : Lam F := 2 - C (m u ^ 2) * T 1 + C (u ^ 2) * T 2
def Am : Matrix (Fin 2) (Fin 2) (Lam F) := !![p u, -(T 1 * r u); r u, s u]
def A : (Module.End F (V F))ˣ := Units.map (ρ (F := F)).toMonoidHom (AmU u)

def c : F := -(m u) / u
def h : V F := T 1 - C (c u ^ 2) * T (-1)
def e (n : ℕ) : V F := h u ^ (n / 2) * (if Even n then 1 else T 1 - C (c u))
def W (n : ℕ) : Submodule F (V F) := LinearMap.range (((A u : Module.End F (V F)) - 1) ^ n)
```

## 3. Important intermediate results

(Binders such as `(hu : Good u)` are omitted here; the file has the exact signatures.)

```lean
-- Lemma 2.1
lemma filtration_basis (X : ℕ → Submodule F M) (hX : Antitone X) (h0 : X 0 = ⊤)
    (e : ℕ → M) (he : ∀ n, e n ∈ X n) (he' : ∀ n, e n ∉ X (n + 1)) :
    LinearIndependent F e ∧
      (Submodule.span F (Set.range e) = ⊤ → ∀ n, X n = Submodule.span F (e '' Set.Ici n))
-- Lemma 3.1
lemma Am_sub_one_sq : (Am u - 1) ^ 2 = (T 1 * w u) • Am u
lemma t_conj_A : tU * A u * tU⁻¹ = (A u)⁻¹
-- Lemma 4.1
lemma A_sub_one : (A u : Module.End F (V F)) - 1 = mulV (T 1 * (C u * T 1 + C (m u))) * ρ (Cm u)
lemma W_even (k) : W u (2 * k) = LinearMap.range (mulV (ι (w u) ^ k))
lemma W_odd (k) : W u (2 * k + 1) = LinearMap.range (mulV (ι (w u) ^ k * (T 1 - C (c u))))
-- Proposition 4.2
lemma A_lowerUni : LowerUni (toMat (eBasis u hu) (A u))
lemma A_periodic : Periodic4 (toMat (eBasis u hu) (A u))
-- (and the same two statements for t)
-- Lemma 5.1
lemma commute_z_of_conj (S : Module.End F (V F)) (hS : S * A u = (A u)⁻¹ * S) :
    Commute S (mulV (T 2))
-- Lemmas 6.1, 6.2
lemma centralizer_Am (M) (hM : M * Am u = Am u * M) : ∃ α β : Lam F, M = α • 1 + β • Am u
lemma ord_norm (α β : Lam F) (hβ : β ≠ 0) :
    ord (α ^ 2 + q u * α * β + β ^ 2) = min (ord (α + β) + ord (α + β)) (ord β + ord β + 1)
-- Proposition 6.3
lemma no_orbit (b : ℤ → Lam F) (hb : ∀ i, b i ≠ 0)
    (hrec : ∀ i, b (i + 1) + b (i - 1) = q u * b i)
    (μ : F) (hμ : μ ≠ 0) (n : ℤ) (hn : n = 0 ∨ n = 1)
    (hdet : ∀ i, b i ^ 2 - b (i - 1) * b (i + 1) = C μ * T n) : False
lemma unit_pencil (α β : Lam F) (hdet : IsUnit (α • 1 + β • Am u).det) :
    ∃ a : F, a ≠ 0 ∧ ∃ j i : ℤ, α • 1 + β • Am u = (C a * T j : Lam F) • ↑(AmU u ^ i)
-- Proposition 7.1
lemma conjugator_sq (S : (Module.End F (V F))ˣ) (hS : S * A u * S⁻¹ = (A u)⁻¹) :
    ∃ a : F, a ≠ 0 ∧ ∃ j : ℤ, (S : Module.End F (V F)) ^ 2 = mulV (C (a ^ 2) * T (4 * j + 2))
theorem not_prod_two_involutions :
    ¬ ∃ S₁ S₂ : (Module.End F (V F))ˣ, S₁ * S₁ = 1 ∧ S₂ * S₂ = 1 ∧ A u = S₁ * S₂
```

## 4. Work packages

Line counts are rough guesses. M1, M2 and M6 are independent of each other. M3–M5 depend on
M1 and M2 as shown.

### M1. The representation ρ (needs nothing; ~100 lines)
- `ρ_injective`: a composite of injective maps.
- `ρ_scalar`, `ρ_J`: write `f = Φ v`, then compute.
- `mem_range_ρ_iff`: commuting with `T 2` implies commuting with every `T (2n)`, hence with
  `ι γ` (`LaurentPolynomial.induction_on`). Transport through `Φ` to a Λ-linear map and take
  `LinearMap.toMatrix'`.
- `isUnit_det_of_isUnit_ρ`: the inverse of `ρ M` also commutes with z, so it lies in the range.
  Injectivity gives a matrix inverse, then use `Matrix.isUnit_iff_isUnit_det`.

### M2. deg, ord, units (needs nothing; ~100 lines)
- `deg_mul`, `deg_add_of_lt`: go through `AddMonoidAlgebra.supDegree` (`supDegree_mul` with
  `D = WithBot.some`; the leading coefficients are non-zero because F is a field).
- `ord_*`: transport along `LaurentPolynomial.invert`, using `ord f = -deg (invert f)`.
- `isUnit_iff_monomial`: from `f*g = 1` get `deg f = ord f`.

### M3. A and the triangular basis (needs M1, M2; ~300 lines)
1. `Am_sub_one_sq`: entrywise with `ps_add`. `t_conj_A`: `ρ_J` and `J * Am = Ainv * J`.
2. `A_sub_one`: check both sides on 1 and t. `det_Cm = -1` is proved, so `ρ Cm` is bijective.
3. `W_even`, `W_odd`: `(A-1)^(2k) = (zw)^k A^k`, then apply item 2 once more.
4. `e_mem_W`: immediate from item 3. `e_not_mem_W`: reduces to `t ∓ c` not being units (M2),
   using `w = u² t h` and `h = t⁻¹(t−c)(t+c)`.
5. `e_span`: the span is stable under multiplication by t and t⁻¹ and contains 1.
6. `filtration_basis`: smallest non-zero coefficient, as in the paper. `W_antitone` is direct.
7. `A_lowerUni`: `W n = span (e '' Ici n)` and `(A−1) (W n) ≤ W (n+1)`; then use
   `Module.Basis.mem_span_image`. `t_lowerTri`: t commutes with A−1, so it preserves `W n`.
8. `h_sq`, `h_sq_mul_e`, periodicity: `h² = ι γ` commutes with A and t and shifts e by 4.

### M4. Linearity, Lemma 5.1 (needs M2; ~60 lines)
Set `D = S z − z S`. Derive `D z = (c² − z) D`, then by induction
`D = (c² − z)ⁿ D z⁻ⁿ`. A non-zero element of `(c² − z)ⁿ V` has `deg − ord ≥ 2n`, so `D = 0`.
Here z means `T 2` in V.

### M5. Matrices over Λ (needs M2; ~180 lines)
- `centralizer_Am`: two entries of `M·Am = Am·M`. It needs `r ≠ 0` and that `u(u+1) z` is a unit.
- `ord_norm`: put γ = α+β and compare the orders 2·ord γ, ord γ + ord β + 1 and 2·ord β + 1.
- `exists_orbit`: take `b i = α·cᵢ + β·cᵢ₊₁`, where `cᵢ = (Polynomial.Chebyshev.S _ (i-1))`
  evaluated at `q`. Then `Amⁱ = cᵢ Am − cᵢ₋₁`, and Mathlib supplies the recursion for all i : ℤ.
  This replaces the paper's existence-and-uniqueness argument for the coefficients.
- `no_orbit`: `ord_norm` gives `ord (b i) ≥ 0`. Pick i with `deg (b i)` minimal
  (`Int.exists_least_of_bdd`) and compare degrees.
- `unit_pencil`: normalise n to {0,1} by a power of z, then split on whether some `b i = 0`.

### M6. Transfer to matrices (needs nothing; ~80 lines)
`toMat_*`: `Module.Basis.sum_repr`, `finsum_eq_sum_of_support_subset`, and `Basis.constr` for
surjectivity. Also `exists_good` (a set of at most three elements cannot exhaust F).

## 5. Order of work and risks

1. **M2, then M5.** This is the mathematical core and uses only Λ. Errors would show up here.
2. **M1**, then M4.
3. **M3**, the largest block, mostly bookkeeping.
4. **M6.**

Likely friction points:
- `WithBot ℤ` / `WithTop ℤ` arithmetic in `no_orbit`. If it is awkward, add `ℤ`-valued degree
  lemmas for non-zero elements and work with those.
- `AddMonoidAlgebra` is a structure in this Mathlib version, so coefficients need `.coeff`.
  Older `Finsupp`-style proofs will not transfer.
- Parity and `n / 2` cases for `e`. Prove `e (2k)` and `e (2k+1)` simp lemmas first.
- Name clashes between `Matrix.*` and root lemmas, since both namespaces are open
  (`mul_inv_rev`, `inv_zpow`). Use `_root_.`.

## 6. Out of scope

- Examples 8.1–8.2 and Remarks 8.3–8.4. Remark 8.4 would need the Wonenburger–Djoković theorem.
- The converse of Proposition 7.1 (every `λ zʲ Aⁱ t` does conjugate A to A⁻¹). The abstract's
  "determined explicitly" uses it, but Theorem 1.1 does not.
- [3] is credited with the construction. I have not seen it, so this plan follows only `paper.pdf`.
