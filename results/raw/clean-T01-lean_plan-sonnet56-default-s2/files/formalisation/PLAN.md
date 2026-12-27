# Formalisation plan for Theorem 1.1

Companion file: `Theorem11.lean` (all definitions and statements).

Check it with `cd ~/mathlib_env && lake env lean <absolute path>/Theorem11.lean`.

## Status

- The file type-checks with Lean / Mathlib v4.37.1.
- There are **38 `sorry`s** and **no `axiom`s**.
- `theorem_1_1` is assembled from the intermediate statements, so they fit together. It is **not yet proved**: it depends on `sorryAx`.
- Already proved: the 2×2 identities of Lemma 3.1, `tU_conj`, formula (6.1), the two bridge lemmas for multiplication by `z` and `t`, and the final deductions from Proposition 7.1.
- Those bridge lemmas and `tU_conj` still rest on the open `splitMap_bijective`.

## Axioms

None are needed. Theorem 1.1 uses only linear algebra and Laurent polynomials. The results cited in the introduction are context. Remark 8.4 does use the Wonenburger–Djoković–Hoffman–Paige theorem, but it is not part of Theorem 1.1 and is out of scope here, as are the examples and Remark 8.3.

## The target statement

It mentions only matrices, so a reader can audit it without trusting the Laurent polynomial model.

```lean
def ColFinite (M : Matrix ℕ ℕ F) : Prop := ∀ j, (Function.support fun i => M i j).Finite

def cfMul (M N : Matrix ℕ ℕ F) : Matrix ℕ ℕ F := fun i k => ∑ᶠ j, M i j * N j k

def Theorem11Statement (F : Type*) [Field F] : Prop :=
  ∃ A B P Q : Matrix ℕ ℕ F,
    (ColFinite A ∧ ColFinite B ∧ ColFinite P ∧ ColFinite Q) ∧
    (cfMul A B = 1 ∧ cfMul B A = 1 ∧ cfMul P Q = 1 ∧ cfMul Q P = 1) ∧
    ((∀ i, A i i = 1) ∧ (∀ i j, i < j → A i j = 0) ∧ (∀ i j, i < j → P i j = 0)) ∧
    cfMul (cfMul P A) Q = B ∧
    ((∀ i j, A (i + 4) (j + 4) = A i j) ∧ (∀ i j, P (i + 4) (j + 4) = P i j)) ∧
    ¬ ∃ S₁ S₂ : Matrix ℕ ℕ F, ColFinite S₁ ∧ ColFinite S₂ ∧
      cfMul S₁ S₁ = 1 ∧ cfMul S₂ S₂ = 1 ∧ A = cfMul S₁ S₂

theorem theorem_1_1 (hF : 4 ≤ ENat.card F) : Theorem11Statement F
```

`finsum` returns 0 on an infinite support. Every product in the statement has a column-finite right factor, so each sum there is the true finite sum.

## Design decisions

| Paper | Lean | Reason |
|---|---|---|
| `V = F[t,t⁻¹]`, `Λ = F[z,z⁻¹]`, `z = t²` | both are `LaurentPolynomial F`, joined by `ι : z ↦ t²` | Avoids a second `Algebra` instance of the ring over itself, which would clash with `Algebra.id` |
| `V` free over `Λ` on `1, t` | `split : (Fin 2 → Λ) ≃ₗ[F] V` | |
| Matrix of a Λ-linear map | `opOfMatrix : Matrix (Fin 2) (Fin 2) Λ →ₐ[F] End F V` | Ring identities between matrices transfer for free |
| "S is Λ-linear" | `Commute S (mulOp (T 2))` | The paper's own criterion |
| `A`, `t` as automorphisms | `AU`, `tU` in `(End F V)ˣ` | Gives integer powers `Aⁱ` |
| `e_{n+1}` | `ee u n = h^(n/2) * (t - c)^(n%2)` | Indices start at 0; one closed formula |
| `W_{2k}`, `W_{2k+1}` | `W u n = range (mulOp (ee u n))` | Lemma 4.1 becomes one statement with no parity split |

## Key definitions

```lean
structure Adm (u : F) : Prop where
  ne_zero : u ≠ 0
  ne_one : u ≠ 1
  ne_neg_one : u ≠ -1

def pp : L F := 1 + C (2 * u - 1) * T 1 + C (u ^ 2) * T 2
def rr : L F := C (u - 1) + C (u ^ 2) * T 1
def ss : L F := 1 - C (u ^ 2) * T 1
def ww : L F := C (u ^ 2) * T 1 - C ((u - 1) ^ 2)
def qq : L F := 2 + T 1 * ww u
def Amat : Matrix (Fin 2) (Fin 2) (L F) := !![pp u, -(T 1 * rr u); rr u, ss u]

def AU : (Module.End F (L F))ˣ := Units.map (opOfMatrix (F := F)).toMonoidHom (AmatU u)

def cc : F := -(u - 1) / u
def hh : L F := T 1 - C (cc u ^ 2) * T (-1)
def ee (n : ℕ) : L F := hh u ^ (n / 2) * (T 1 - C (cc u)) ^ (n % 2)

def W (n : ℕ) : Submodule F (L F) :=
  LinearMap.range (((AU u : Module.End F (L F)) - 1) ^ n)
```

## Important intermediate results

```lean
-- Lemma 2.1
theorem filtration_eq_span (X : ℕ → Submodule F V) (hX : Antitone X)
    (e : ℕ → V) (he : ∀ n, e n ∈ X n) (he' : ∀ n, e n ∉ X (n + 1))
    (hspan : Submodule.span F (Set.range e) = ⊤) (n : ℕ) :
    X n = Submodule.span F (e '' Set.Ici n)

-- Lemma 4.1
theorem W_eq_range (hu : Adm u) (n : ℕ) : W u n = LinearMap.range (mulOp (ee u n))

-- Proposition 4.2
def basisE (hu : Adm u) : Module.Basis ℕ F (L F)
theorem AU_lower (hu : Adm u) :
    (∀ i, toMat (basisE hu) (AU u) i i = 1) ∧
    (∀ i j, i < j → toMat (basisE hu) (AU u) i j = 0)

-- Lemma 5.1
theorem commute_z_of_reverses (hu : Adm u) (S : Module.End F (L F))
    (hS : S * AU u = ((AU u)⁻¹ : (Module.End F (L F))ˣ) * S) :
    Commute S (mulOp (T 2))

-- Lemma 6.1
theorem commutant_Amat (hu : Adm u) (M : Matrix (Fin 2) (Fin 2) (L F))
    (h : Commute M (Amat u)) : ∃ α β : L F, M = α • 1 + β • Amat u

-- Lemma 6.2
theorem ord_norm (hu : Adm u) (α β : L F) (hβ : β ≠ 0) :
    ord (α ^ 2 + qq u * α * β + β ^ 2)
      = min (2 • ord (α + β)) (2 • ord β + 1)

-- Proposition 6.3
theorem unit_det_classification (hu : Adm u) (α β : L F)
    (h : IsUnit (α • 1 + β • Amat u).det) :
    ∃ a : F, a ≠ 0 ∧ ∃ j i : ℤ,
      α • 1 + β • Amat u
        = (C a * T j : L F) • ((AmatU u ^ i : (Matrix (Fin 2) (Fin 2) (L F))ˣ) :
            Matrix (Fin 2) (Fin 2) (L F))

-- Proposition 7.1
theorem reverser_sq (hu : Adm u) (S : (Module.End F (L F))ˣ)
    (hS : S * AU u * S⁻¹ = (AU u)⁻¹) :
    ∃ a : F, a ≠ 0 ∧ ∃ j : ℤ,
      (S : Module.End F (L F)) ^ 2 = mulOp (C (a ^ 2) * T (4 * j + 2))
```

## Work stages

Dependencies: stages 1 and 2 are independent of everything else. Stage 3 comes next, then 4 and 5 in either order. Stage 6 needs only stage 1 and the matrix definitions.

### Stage 1: Laurent polynomial toolbox (§1 of the file)

Mathlib has `degree` and `invert`, and knows `L F` is a domain. I found no lower order, no description of the units, and no Noetherian or UFD instance.

| Obligation | Route |
|---|---|
| `ord_eq_top_iff` | `Finset.min` is `⊤` iff the support is empty |
| `degree_mul` | Reduce to polynomials with `exists_T_pow`, or use `AddMonoidAlgebra.supDegree_mul` |
| `ord_mul` | `ord f = -degree (invert f)`, then `degree_mul` |
| `ord_add_eq_left`, `degree_add_eq_left` | Compare coefficients at the extreme exponent |
| `isUnit_iff_monomial` | For `f * g = 1`, additivity forces `ord f = degree f` |
| `eq_zero_of_forall_pow_dvd` | A non-zero non-unit `a` has width `degree - ord ≥ 1`, so `width f ≥ n` for all `n` |

### Stage 2: column-finite matrices and filtrations (§2)

- `toMat_mul`, `toMat_injective`: expand in the basis and turn the `finsum` into a sum over a finite support.
- `exists_toMat_eq`: build the map with `b.constr`.
- `toMat_lower`: the support of `b.repr` on a span lies in the index set.
- Lemma 2.1: follow the paper, taking the least index with a non-zero coefficient.

### Stage 3: the model (§3)

- `splitMap_bijective`: do this first. Split a support into even and odd exponents (`Finsupp.comapDomain`).
- `opOfMatrix_injective`: evaluate on `split` of the two unit vectors.
- `exists_matrix_of_commute`: `S` commutes with `T 2`, hence with its inverse and with all of `ι Λ`. Read the columns from `split.symm (S 1)` and `split.symm (S (T 1))`.
- `isUnit_det_of_isUnit`: the inverse also commutes with `z`, so it has a matrix `N`, and `M * N = 1`.
- `exists_adm`, `Amat_sub_one_sq`: routine.

### Stage 4: triangular basis (§4)

1. `AU_sub_one`: `A - id = t(ut+m)·C`. With `det_Cmat`, `C` is bijective.
2. `W_eq_range`: even `n` from `(A - id)^{2k} = (zw)^k A^k`; odd `n` by one more application of `A - id`. Then use `w = u² t h` with `u² t` a unit.
3. `ee_not_mem_W`: cancel `h^k` in the domain. This reduces to `t ∓ c` not being units, which follows from `isUnit_iff_monomial` and `c ≠ 0`.
4. `span_ee`: the span contains 1 and is stable under `t` and `t⁻¹`. Use `t_mul_ee_even` and `t_mul_ee_odd`, plus `t⁻¹ = c⁻²(t - h)`. Prove those two formulae first; they are ring identities.
5. `AU_lower`, `tU_lower`, `hh_sq`, `toMat_periodic`, `AU_commute_hh_sq`, `W_antitone`: short consequences.

### Stage 5: linearity (§5)

`commute_z_of_reverses` follows the paper:

- `S` commutes with `A + A⁻¹ = q`.
- With `D = Sz - zS`, this gives `Dz = (c² - z)D`.
- By induction, `(c² - z)^n` divides every value of `D`.
- `eq_zero_of_forall_pow_dvd` then gives `D = 0`.

Here `c² - z` means `C (c²) - T 2` in `V`.

### Stage 6: matrices over Λ (§6 and §7)

- `commutant_Amat`: compare the (1,1) and (2,1) entries. It needs `r ≠ 0` and `u(u+1) ≠ 0`.
- `ord_norm`: put `γ = α + β`. Split into `γ = 0`, `ord γ ≤ ord β` and `ord γ > ord β`.
- `no_descent`: the degree argument, stated on its own for an integer-indexed sequence. Take a minimal `degree (β i)` by well-ordering on `ℕ`.
- `unit_det_classification`: the step needing the most care.
  1. Multiply by a power of `z` so that `det = μ zⁿ` with `n ∈ {0,1}`.
  2. For each `i : ℤ`, `AmatU^i * T` commutes with `A`. Get `α i, β i` from `commutant_Amat` and `choose`. They are unique because entry (2,1) is `β i * r`.
  3. Uniqueness gives the recursion.
  4. If some `β i = 0`, finish directly. Otherwise `ord_norm` gives `0 ≤ ord (β i)`, and `no_descent` applies.
- `reverser_classification`, `reverser_sq`: apply stages 5 and 6 to `S * t⁻¹`, then use `t Aⁱ = A⁻ⁱ t`.

## Order of attack and risk

1. `splitMap_bijective` and `degree_mul` / `ord_mul`, because most other results rest on them.
2. `unit_det_classification` and `exists_matrix_of_commute`, where I expect the most friction from coercions and integer powers of units.
3. Everything else.

My rough guess is that completing the proofs adds 500–800 lines. This is an estimate, not a measurement.

## Checks made on the paper

I found no error in the argument. These are sanity checks, not proofs:

- The determinant, trace and `A - id` factorisation identities, symbolically.
- For every admissible `u` in `F₁₀₁`: lower triangularity of `A` and `t`, unit diagonal of `A`, and period 4, on the first 24 columns.
- The first column of Example 8.1, reduced mod 101.
- Lemma 6.2 on random inputs over `F₅`, `F₇` and `F₁₁`.

The 38 open statements have been type-checked and compared with the paper by hand. A statement that turns out to need an extra hypothesis would only show up when it is proved.
