# Formalisation plan for Theorem 1.1

Files:

- `lean/Skeleton.lean`: all definitions and statements. It type-checks, with 27 declarations still `sorry`. The final theorem is already derived from the intermediate results.
- `lean/Gap.lean`: a counterexample to the argument used for Lemma 5.1. No `sorry`.

No axioms are needed. The proof of Theorem 1.1 is self-contained. The literature results cited ([1], [2], [7]) are used only in Remark 8.4, which is out of scope.

## 0. A gap in the paper, and its repair

**Problem (Lemma 5.1).** The paper sets `D(g) = Sg − gS` and concludes `D(g) = g′·D(z)`. `D` takes values in `End_F V`, where the product rule reads `D(fg) = D(f)∘g + f∘D(g)`. So `D(z²) = D(z)z + zD(z)`, which is `2z·D(z)` only if `D(z)` already commutes with `z`. The step `0 = (2u²z − m²)·D(z)` is therefore unjustified.

The argument would apply unchanged over `F[z]`, where `z ↦ m²/u² − z` commutes with `q` but not with `z` (`Gap.lean`). A correct proof must use that `z` is invertible.

**Repair.** The lemma is true. Put `a = m²/u² = c²` and `D = Sz − zS`.

1. `S` commutes with `q = 2 − m²z + u²z²`, so `Dz + zD = a·D`, that is, `D∘z = (a − z)∘D`.
2. Hence `D∘zⁿ = (a − z)ⁿ∘D`.
3. As `z` is invertible, `D x = (a − z)ⁿ · D(z⁻ⁿx)` for every `n`.
4. `a − z = c² − t²` is not a unit (it vanishes at `t = c ≠ 0`). By Krull's intersection theorem, `D x = 0`.

This is proved in full as `commute_z_of_commute_q`; `#print axioms` shows no `sorryAx`. It needs only that `S` commutes with `q`. `lemma_5_1` follows from it, and still depends on the `sorry`s in `A_add_inv` and `split`.

I checked the other computations in Sections 3 to 7 by hand and found no further problem. The unproved Lean statements are not thereby verified.

## 1. Design decisions

| Topic | Choice | Reason |
|---|---|---|
| `GL_cf(F)` | `LinearMap.GeneralLinearGroup F (ℕ →₀ F)` | Endomorphisms of `ℕ →₀ F` are exactly the column-finite matrices. This also forces the inverse to be column-finite. |
| Indices | 0-based | Paper's `e_{n+1}` is `e n`. |
| `Λ` and `V` | both `LaurentPolynomial F`, with `ι : z ↦ t²` | A `Module Λ V` instance would clash with the ring's action on itself. |
| `Λ`-linear maps | `act : Matrix (Fin 2) (Fin 2) Λ →ₐ[F] End_F V`, via `split : Λ² ≃ₗ[F] V` | Determinants and Cayley–Hamilton stay in matrix land; operators stay in `End_F V`. |
| `A`, `t` | units | `t A t⁻¹ = A⁻¹` and `Aⁱ` for `i : ℤ` are plain group expressions. |
| Field size | `4 ≤ ENat.card F` | Covers infinite fields. |

## 2. Statements to audit by hand

A reader has to trust only these definitions and the final statement.

```lean
abbrev GLcf (F : Type*) [Field F] := LinearMap.GeneralLinearGroup F (ℕ →₀ F)

def entry (g : GLcf F) (i j : ℕ) : F := (g : Module.End F (ℕ →₀ F)) (Finsupp.single j 1) i

def IsLowerTriangular (g : GLcf F) : Prop := ∀ i j, i < j → entry g i j = 0
def IsLowerUnitriangular (g : GLcf F) : Prop := IsLowerTriangular g ∧ ∀ i, entry g i i = 1
def IsPeriodic4 (g : GLcf F) : Prop := ∀ i j, entry g (i + 4) (j + 4) = entry g i j

def IsProductOfTwoInvolutions {G : Type*} [Group G] (g : G) : Prop :=
  ∃ a b : G, a * a = 1 ∧ b * b = 1 ∧ g = a * b

theorem theorem_1_1 (F : Type*) [Field F] (hF : 4 ≤ ENat.card F) :
    ∃ A P : GLcf F,
      IsLowerUnitriangular A ∧ IsLowerTriangular P ∧ P * A * P⁻¹ = A⁻¹ ∧
      IsPeriodic4 A ∧ IsPeriodic4 P ∧ ¬ IsProductOfTwoInvolutions A
```

`a * a = 1` allows `a = 1`, matching the paper's definition of involution.

## 3. Construction and main intermediate results

```lean
def m : F := u - 1
def c : F := -(m u) / u
def p : Lp F := 1 + C (2 * u - 1) * T 1 + C (u ^ 2) * T 2     -- here T 1 is z
def r : Lp F := C (m u) + C (u ^ 2) * T 1
def s : Lp F := 1 - C (u ^ 2) * T 1
def w : Lp F := C (u ^ 2) * T 1 - C (m u ^ 2)
def q : Lp F := 2 + T 1 * w u
def Amat : Matrix (Fin 2) (Fin 2) (Lp F) := !![p u, -(T 1 * r u); r u, s u]

def hh : Lp F := T 1 - C (c u ^ 2) * T (-1)                    -- here T 1 is t
def e (n : ℕ) : Lp F := hh u ^ (n / 2) * (T 1 - C (c u)) ^ (n % 2)

-- Lemma 4.1, both parities at once
theorem range_A_sub_one_pow (n : ℕ) :
    LinearMap.range (((A u : Module.End F (Lp F)) - 1) ^ n) = LinearMap.range (mul (e u n))

def eBasis : Module.Basis ℕ F (Lp F)                           -- Proposition 4.2

-- Lemma 5.1
theorem lemma_5_1 (S : Module.End F (Lp F))
    (hS : S * (A u : Module.End F (Lp F)) = ((A u)⁻¹ : (Module.End F (Lp F))ˣ) * S) :
    Commute S (mul (ι (T 1)))

-- Lemmas 6.1, 6.2, Proposition 6.3
theorem lemma_6_1 (M : Matrix (Fin 2) (Fin 2) (Lp F)) (h : Commute M (Amat u)) :
    ∃ α β : Lp F, M = α • 1 + β • Amat u

theorem lemma_6_2 (α β : Lp F) (hβ : β ≠ 0) :
    ord (α ^ 2 + q u * α * β + β ^ 2)
      = min (ord (α + β) + ord (α + β)) (ord β + ord β + 1)

theorem prop_6_3 (α β : Lp F) (h : IsUnit (α • 1 + β • Amat u).det) :
    ∃ (l : Fˣ) (i j : ℤ), α • 1 + β • Amat u =
      (C (l : F) * T j) • ((Au u ^ i : (Matrix (Fin 2) (Fin 2) (Lp F))ˣ) : Matrix _ _ (Lp F))

-- Proposition 7.1 (only the part about S² is needed)
theorem prop_7_1 (S : (Module.End F (Lp F))ˣ) (hS : S * A u * S⁻¹ = (A u)⁻¹) :
    ∃ (l : Fˣ) (j : ℤ),
      (S : Module.End F (Lp F)) ^ 2 = mul (C ((l : F) ^ 2) * T (4 * j + 2))
```

Hypotheses on `u` (`u ≠ 0`, `u ≠ 1`, and `u ≠ -1` where used) are section variables in the file.

## 4. Work packages

Sizes: S = a few lines, M = tens of lines, L = around a hundred or more. These are judgements, not measurements. WP1 to WP5 can be done independently against the stated interfaces.

**Already proved:** `ι_T`, `det_Amat`, `trace_Amat`, `Au`, `det_alpha_beta` (formula 6.1), `commute_z_of_commute_q`, `lemma_5_1` (modulo the above), `mul_C_T_ne_one`, `A_not_product`, and the assembly of `theorem_1_1`.

### WP1. The module `V` over `Λ`
| Item | Size | Proof |
|---|---|---|
| `split` bijective | M | Compare coefficients by parity: `ι a` is supported on even exponents, `t·ι b` on odd ones. `mapDomain_injective` gives injectivity; `induction_on'` gives surjectivity. |
| `act_injective`, `act_scalar`, `act_J` | S | Unfold the conjugation by `split`. |
| `mem_range_act_iff` | M | Commuting with the unit `ι z` implies commuting with its inverse, hence with all of `ι Λ`. Then `split.symm ∘ S ∘ split` is `Λ`-linear. |

### WP2. Lemma 3.1
| Item | Size | Proof |
|---|---|---|
| `A_add_inv` | S | `Amat + Amat' = q • 1`, then `act_scalar`. |
| `A_sub_one_sq` | S | From `det_Amat` and `trace_Amat` (Cayley–Hamilton), mapped by `act`. |
| `t_conj_A` | S | `Jmat * Amat = Amat' * Jmat` by `ext; fin_cases; ring`, then `act_J`. |

### WP3. The triangular basis (Section 4, Lemma 2.1)
| Item | Size | Proof |
|---|---|---|
| `lemma_2_1` | M | As in the paper: take the least index with non-zero coefficient. |
| `range_A_sub_one_pow` | L | Show `(A − 1) = t(ut+m)·C` with `det C = −1`. Then use `(A−1)^{2k} = (zw)^k A^k` and `w = u²·t·h`, and absorb units. |
| `e_not_mem_succ` | M | Reduces to `t ∓ c` not dividing 1: evaluate at `±c`. Uses `c ≠ 0`. |
| `span_e` | M | The span is stable under `t` and `t⁻¹` (`t² = h·t + c²`) and contains 1. |
| `linearIndependent_e`, `range_eq_span` | S | Apply `lemma_2_1` to `X n = range (mul (e n))`. |
| `t_mul_e_even`, `t_mul_e_odd` | S | Ring identities using `h·t = t² − c²`. |
| `toMat_A_unitriangular`, `toMat_t_triangular` | M | `range_eq_span` with stability of each ideal; strict lower triangularity of `A − 1` from `range_A_sub_one_pow`. |
| `toMat_*_periodic` | M | `h² ∈ ι Λ`, `h²·e n = e (n+4)`, and both `A` and `t` commute with `h²`. |

### WP4. Matrices over `Λ` (Section 6)
| Item | Size | Proof |
|---|---|---|
| `lemma_6_1` | M | Entries (1,1) and (2,1) of `MA = AM`; `u(u+1)z` is a unit. Uses `u ≠ −1`. |
| additivity of `ord` and `degree` on products | M | Not found for Laurent polynomials in a quick search. Either use `AddMonoidAlgebra.supDegree_mul`, or clear denominators (`exists_T_pow`) and use `natDegree_mul` and `natTrailingDegree_mul`. Do this first. |
| `lemma_6_2` | M | Rewrite as `γ² + zwγβ − zwβ²`; exactly one term has least order. |
| `alpha_beta_seq` | M | `Int.induction_on`, or define `b i` as entry (2,1) of `Aⁱ·M` divided by `r`. |
| `no_descent` | M | Choose `i` minimising `(b i).degree.toNat` (`Nat.find`), then compare degrees. |
| `prop_6_3` | M | Normalise `n` to 0 or 1 by a power of `z`; split on whether some `b i = 0`; use `lemma_6_2` for non-negativity. Needs units of `Λ` to be monomials, again from degree additivity. |

### WP5. Endgame
| Item | Size | Proof |
|---|---|---|
| `prop_7_1` | M | `lemma_5_1`, then `mem_range_act_iff` for `S t⁻¹`, `lemma_6_1`, bijectivity gives `IsUnit det`, then `prop_6_3`; finally `tAⁱ = A⁻ⁱt`. |
| `exists_good_u` | S | Four elements cannot all lie in `{0, 1, −1}`. |

For `prop_7_1`, "bijective and `Λ`-linear implies unit determinant" comes from applying `mem_range_act_iff` to the inverse and then `act_injective`.

**Order.** WP1 first, since everything operator-level rests on it. Then WP2, WP3 and WP4 in parallel, then WP5. The main risks are the degree and order API in WP4 and the coercions between units, operators and matrices in WP3 and WP5.

## 5. Suggested note to the author

Replace the proof of Lemma 5.1 by the four steps in §0. The statement of the lemma and everything that uses it stay as they are.
