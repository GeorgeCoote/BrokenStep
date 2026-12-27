# Formalisation plan for Theorem 1.1

Companion file: `Theorem11.lean`. It type-checks with Lean/Mathlib v4.37.1:

    cd ~/mathlib_env && lake env lean <path>/Theorem11.lean

## 0. Read this first: the proof of Lemma 5.1 has a gap

The paper sets `D(g) = Sg − gS` and says that `D` is a derivation on `Λ`, so `D(g) = g′·D(z)`.
But `D` takes values in `End_F(V)`, and the product rule is `D(fg) = D(f)∘g + f∘D(g)`.
So `D(z²) = D(z)∘z + z∘D(z)`, which equals `2z∘D(z)` only if `D(z)` commutes with `z`.
That is what is being proved. (In characteristic 2 the formula would say that *every*
`F`-linear `S` commutes with `z²`.)

The inference "`S` commutes with `q`, hence with `z`" is also false in general. On `F[z]`,
the map `z ↦ c² − z` fixes `q` and moves `z` (`commute_q_not_imp_commute_X`, proved).
Any correct proof must use that `z` is invertible in `Λ`.

**The lemma is true, and Theorem 1.1 stands.** Replacement proof, fully checked in Lean
(`lambdaLinear_of_conj`, no `sorry`):

1. Let `π = q − 2 = z·w = u²z(z − c²)`. Since `c ≠ 0`, `π` is a unit times `z − c²`.
2. `Λ/πΛ = F`. By induction, every `g ∈ Λ` satisfies `g ≡ f(q) (mod πⁿ)` for some `f ∈ F[X]`.
3. Write `g = f(q) + πⁿy`. As `S` commutes with `q`, `S∘g − g∘S = πⁿ(S∘y − y∘S)`.
4. So every value of `S∘g − g∘S` is divisible by `πⁿ` for all `n`, hence is zero.

If you are in touch with the author, this can replace the second half of their proof.

## 1. Scope and axioms

**No axioms are needed.** The paper is self-contained. The results of Wonenburger, Djoković,
Hoffman–Paige, de Seguins Pazzis and Nhan are context only. Examples 8.1, 8.2 and
Remarks 8.3, 8.4 are not needed for Theorem 1.1 and are left out.

## 2. Design decisions

| Object | Lean choice | Reason |
|---|---|---|
| `GL_cf(F)` | `(Module.End F (ℕ →₀ F))ˣ` | Column-finiteness is built in. Indices are 0-based. |
| `Λ = F[z,z⁻¹]` | `LaurentPolynomial F` | |
| `V = F[t,t⁻¹]` | `QuadraticAlgebra Λ z 0` | Basis `1, t` over `Λ` and the norm come for free. No even/odd splitting. |
| `A` over `Λ` | unit of `Matrix (Fin 2) (Fin 2) Λ` | `zpow` gives `Aⁱ`, `i ∈ ℤ`. |
| `e_n` | `h^(n/2) * (t − c)^(n%2)` | A single closed formula. |
| parameter | `u : F` with `Admissible u` | |

The isomorphism `V ≅ F[t,t⁻¹]` is never used, because the theorem does not mention `V`.

## 3. Key statements

The statement to audit by hand is the theorem with its vocabulary:

```lean
abbrev GLcf (F) [Field F] := (Module.End F (ℕ →₀ F))ˣ
def entry (g : GLcf F) (i j : ℕ) : F := (g : Module.End F (ℕ →₀ F)) (Finsupp.single j 1) i
def IsLowerTriangular (g : GLcf F) : Prop := ∀ i j, i < j → entry g i j = 0
def IsLowerUnitriangular (g : GLcf F) : Prop := IsLowerTriangular g ∧ ∀ i, entry g i i = 1
def IsPeriodic (k : ℕ) (g : GLcf F) : Prop := ∀ i j, entry g (i + k) (j + k) = entry g i j
def IsProdTwoInvolutions {G} [Monoid G] (g : G) : Prop :=
  ∃ a b : G, a ^ 2 = 1 ∧ b ^ 2 = 1 ∧ g = a * b

theorem theorem_1_1 (hF : 4 ≤ Cardinal.mk F) :
    ∃ A P : GLcf F, IsLowerUnitriangular A ∧ IsLowerTriangular P ∧
      P * A * P⁻¹ = A⁻¹ ∧ ¬ IsProdTwoInvolutions A ∧ IsPeriodic 4 A ∧ IsPeriodic 4 P
```

Main intermediate results, all stated in the file:

| Paper | Lean name | State |
|---|---|---|
| Lemma 2.1 | `filtration_basis` | to do |
| Lemma 3.1 | `det_identity`, `p_add_s`, `A_add_Ainv` | proved |
| | `A_sub_one_sq`, `t_conj_A` | to do |
| Lemma 4.1 | `mem_W_even`, `mem_W_odd` | to do |
| Prop 4.2 | `span_e`, `linearIndependent_e`, `W_eq_span`, `t_mul_e_even/odd` | to do |
| | `A_lowerUnitriangular`, `t_lowerTriangular`, `A_periodic`, `t_periodic` | to do |
| Lemma 5.1 | `lambdaLinear_of_commute_q`, `lambdaLinear_of_conj` | **proved (new argument)** |
| (6.1) | `det_pencil` | proved |
| Lemma 6.1 | `commutant` | to do |
| Lemma 6.2 | `ord_det_pencil` | to do |
| Prop 6.3 | `no_positive_orbit`, `unit_pencil` | to do |
| Prop 7.1 | `conjugators`, `conjugator_sq` | to do |
| | `conjugator_sq_ne_one`, `A_not_prod_two_involutions` | proved from the above |
| Theorem 1.1 | `theorem_1_1` | assembled from the above |

`theorem_1_1` still depends on `sorryAx`. Its proof body shows that the intermediate
statements fit together, not that they have been proved.

## 4. Remaining work, in suggested order

There are 26 `sorry`s. Sizes: S is under 20 lines, M is 20–60, L is over 60. These are
estimates.

### Phase A: algebra of `V` (no dependencies)
- `instance : IsDomain (V F)` (M). `norm(a + bt) = a² − zb²`. The degree of `a²` is even and
  that of `zb²` is odd, so the norm vanishes only at 0. The norm is multiplicative.
- `isUnit_Lam_iff` (M). Compare the highest and lowest exponents of `f·f⁻¹ = 1`.
- `not_isUnit_t_sub_c`, `not_isUnit_t_add_c` (S). The norm is `c² − z`, which is killed by
  evaluation at `z = c²`. Use `QuadraticAlgebra.isUnit_iff_norm_isUnit`.
- `A_sub_one_sq`, `t_conj_A` (S). 2×2 matrix identities.

### Phase B: triangular basis (needs A)
- `filtration_basis` (M). Induct on the lowest index with a non-zero coefficient.
- `mem_W_even`, `mem_W_odd` (M). First show `(A−1)V = (t−c)V`, using
  `A − 1 = u·t·(t−c)·C` with `det C = −1`. Then use `(A−1)^(2k) = (zw)^k A^k`.
- `e_mem_W` (M). Uses `w = u²·t·h`, the two non-unit lemmas and cancellation in `V`.
- `span_e` (M). The span contains 1 and is stable under `t` and `t⁻¹`.
- `linearIndependent_e`, `W_eq_span` (S). From `filtration_basis`, with `X n = W u n`.
  Antitonicity is `LinearMap.range` of powers.
- `t_mul_e_even/odd`, `h_sq_mem` (S). `t² = ht + c²` and `h² = z⁻¹(z − c²)²`.
- Four matrix properties (M in total). Prove one lemma
  `entry (toGL u hu f) i j = (eBasis u hu).repr (f (e u j)) i`, then use `W_eq_span`
  (triangular) and `h_sq_mul_e` (periodic). The `h²` step needs `A` to be `Λ`-linear.

### Phase C: matrices over `Λ` (needs only `isUnit_Lam_iff`, independent of B)
- `commutant` (M). Compare two entries. `r ≠ 0`, and `u(u+1)z` is a unit.
- `ord_det_pencil` (M). The main missing API is for `ord`. Suggested route: embed into
  `HahnSeries ℤ F` with `HahnSeries.ofFinsupp`, show the embedding is multiplicative, and
  use `orderTop_mul` and `orderTop_add_eq_left`.
- `no_positive_orbit` (M). Take `i` minimising `deg (β i)`, which is well founded because
  `0 ≤ ord`. `deg q = 2`. Get `2·deg + 2 ≤ n ≤ 1`.
- `unit_pencil` (L). Reduce to `n ∈ {0,1}`. Show `∀ i, ∃ α β, Aⁱ·M = α + βA` by
  `Int.induction_on`, choose such functions, derive the recurrence from `r ≠ 0`, then
  split on whether some `β i = 0`.

### Phase D: conclusion (needs A and C)
- `conjugators` (L). `S∘t⁻¹` commutes with `A` and is `Λ`-linear by `lambdaLinear_of_conj`.
  Turn it into a matrix with `(Matrix.toLinAlgEquiv bV).symm`; its determinant is a unit.
  Apply `commutant` and `unit_pencil`. Most of the work is coercions between the four
  views of `A` (matrix, `End_Λ`, `End_F`, `GLcf`).
- `conjugator_sq` (M). `tAⁱ = A⁻ⁱt`.

## 5. Module layout once the file grows

    Involutions/Statement.lean     vocabulary and the statement only
    Involutions/Construction.lean  §3
    Involutions/Basis.lean         §2, §4
    Involutions/Linearity.lean     §5
    Involutions/Laurent.lean       units, ord, deg
    Involutions/Matrices.lean      §6
    Involutions/Main.lean          §7

## 6. What has and has not been checked

- Proved in Lean, standard axioms only: the rows marked "proved", `exists_admissible`, and
  the counterexample in §0.
- Tested in exact arithmetic over ℚ for `u ∈ {2, 3, 5/7, −3}`, on truncations: the
  triangularity, periodicity, formula (4.3), `PAP⁻¹ = A⁻¹`, and the first column of
  Example 8.1 (which matches the paper). This is not a test in positive characteristic.
- Checked by hand only: the other arguments of §§4, 6 and 7. I found no other gap.
- The `sorry`'d statements may still need small adjustments when they are proved.
