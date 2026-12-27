# Lean 4 / Mathlib plan: Theorem 1.1 (weak closedness of shallow ReLU networks)

Paper: *Weak closedness of shallow ReLU networks of fixed width in Sobolev spaces* (paper.pdf).
Files:

- `ReLUClosed.lean`: definitions and statements of all key objects and intermediate results.
  It typechecks with `cd ~/mathlib_env && lake env lean <path>`. The only warnings are `sorry`
  warnings, so every proof is still open. The one axiom is `rellich_kondrachov_ball`.
- `Plan.md`: this file.

## 0. Summary of findings

1. **Proposition 5.1 has a gap as written.** Claim (5.2), uniform convergence
   `v_{k,n} → A_k σ(z_k)` on compact D, is false in general. The proof bounds
   `|v_{k,n}| ≤ C δ_n` on the strip `|z_k| ≤ δ_n`, but this needs `Σ_{i∈C_k} |a_{i,n}|` bounded,
   and the paper never assumes that. Counterexample (checked numerically): Ω = (−1,1), d = 1,
   one cluster with neurons `(a,t) = (M,0), (−2M,1/M), (M,2/M)`, so `z_i = x − t_i`. Then
   `Σa = 0`, `Σ a t = 0`, so `P ≡ 0 = 0·z`, but `sup|v| = 1` for every M while `‖v‖_{L¹} = 2/M → 0`.
   The uniform claim fails; the L¹ statement is true.
   **Repair (used in the Lean statement).** The theorem survives with a simpler argument
   that never touches the strip. See §3.5.
2. **Lemma 2.2's proof uses a surface integral** `∫_H q φ dH^{d−1}` and the divergence theorem
   on a half-space. Neither is in Mathlib. Route in §3.3 avoids both.
3. **Corollary 6.2 uses an unproved product rule** (`u/φ ∈ W^{1,1}_loc` for `u ∈ W^{1,1}_loc`
   and φ locally Lipschitz). This is standard but needs either a proof or an axiom.
4. **Proposition 4.1 uses an unproved "generic point" claim** (a point of H_k ∩ Ω off all other
   hyperplanes exists). It is elementary and is stated as a lemma in the file (§3.4).

## 1. What the paper proves, as a dependency graph

```
Lemma 2.1 (affine L¹-limits ⇒ 𝒜-convergence)                     [finite-dim norms]
Lemma 2.2 (q·1_{z>0} ∈ W^{1,1}(B) ⇒ q = A z)                     [test with ψ·χ(m z)]
   │
   ▼
Prop 3.1 (sorting: clusters, sign normalisation, (i), (ii))       [subsequences; ±θ classes]
   │
   ▼
Prop 4.1 (P_{k,n} → A_k z_k in 𝒜, for active k)                  [ball B off other H_j; L¹ on B^±]
   │
   ▼
Prop 5.1 (u = Σ_k A_k σ(z_k) + ℓ a.e., ℓ_n → ℓ in 𝒜)             [CORRECTED, see §3.5]
   │
   ▼
Thm 1.1 (i)  : count neurons: |K| ≤ N−1 ⇒ affine part costs 1 neuron (2.2);
               |K| = N ⇒ ℓ constant (Prop 3.1(ii)).                  [pure bookkeeping]
Thm 1.1 (ii) : weak W^{1,p} / weak-∗ ⇒ W^{1,1}(B) weakly ⇒ (Rellich) L¹(B) on balls
               ⇒ L¹_loc on Ω (finite cover of compacts) ⇒ apply (i).
Cor 6.1 : direct method (reflexivity / Banach–Alaoglu) + lsc + Thm 1.1(ii).
Cor 6.2 : u/φ is the L¹_loc limit of v_n = un/φ; apply Thm 1.1(i).
```

## 2. Lean statements: what each name is

| Lean | Paper | Notes |
|---|---|---|
| `relu`, `affEval`, `zf`, `hyp`, `IsUnitPar` | §2 | `AffPar d = ℝ^d × ℝ`, product topology = 𝒜 |
| `IsNet N f`, `NNset Ω N` | (1.1) | "at most N neurons": N slots, zero weights allowed; `NNset` is a.e. on Ω |
| `IsTest`, `partialDeriv`, `IsWeakGrad`, `W11loc`, `W11`, `W1pGrad` | Sobolev spaces | Mathlib has only Bessel-potential spaces, so weak derivatives are defined by hand |
| `L1locConv Ω un u` | L¹_loc convergence | Lintegral form, quantified over compacts K ⊆ Ω |
| `WeakConvW1p Ω q un gn u g` | weak / weak-∗ in W^{1,p} | Defined by duality against L^q(Ω)^{1+d} (equivalent by Riesz + Hahn–Banach) |
| `clusterSum`, `clusterP`, `activeSet` | (3.2), (4.1), K | `clusterP` is P_{k,n} ∈ 𝒜 |
| `Decomp Ω N g` | Prop 3.1 output | bundles L, clusters, limits ϑ_k, affine parts ℓ_n, sign normalisation, (i), (ii) |
| `rellich_kondrachov_ball` | Rellich–Kondrachov | **axiom** (standard, not in Mathlib) |
| `affine_L1_limit` | Lemma 2.1 | statement only |
| `affine_times_halfspace` | Lemma 2.2 | statement only (ball B) |
| `sorting` | Prop 3.1 | ∃ subsequence and a `Decomp` |
| `cluster_limit` | Prop 4.1 | ∃ A_k with P_{k,n} → A_k z_k in 𝒜 |
| `limit_identity` | Prop 5.1 (corrected) | ∃ ℓ with u = Σ A_k σ(z_k) + ℓ a.e. on Ω |
| `main_L1loc` | Thm 1.1, first part | assembly; counting argument |
| `main_W1p` | Thm 1.1, second part | uses the axiom |
| `cor_minimiser` | Cor 6.1 | p ∈ (1,∞) only; weak-∗ case analogous |
| `cor_multiplicative` | Cor 6.2 | needs the product-rule fact |

Some hypotheses in the statements are unused for now (e.g. `hd`, `hN`, `hΩc` in some
lemmas). They are kept so the statements match the paper, and the linter warnings are benign.

## 3. Proof plan for each lemma

### 3.1 Lemma 2.1 (`affine_L1_limit`)
- The map `ℓ ↦ ‖affEval ℓ‖_{L¹(K)}` is a norm on `AffPar d`. Its kernel is trivial because an
  affine function vanishing a.e. on K vanishes on an open set, hence is 0.
- Norms are equivalent on the finite-dimensional space `AffPar d`
  (`FiniteDimensional`, `LinearMap.continuous_of_finiteDimensional`, `Cauchy`), so ℓ_n is
  Cauchy in 𝒜 and converges to some ℓ∞ (`CompleteSpace`).
- Then `g = affEval ℓ∞` a.e. on K by uniqueness of L¹ limits (`ae_eq_of_lintegral_eq_zero`-type lemmas).
- Mathlib pieces: `ENNReal.ofReal`, `lintegral_mono`, `Filter.Tendsto`, `Metric`.

### 3.3 Lemma 2.2 (`affine_times_halfspace`)
Paper route: test with φ(x) = ψ(x) χ(m z(x)) and let m → ∞. This needs the divergence theorem on
the half-space. Plan that avoids surface measure:
1. Choose an orthonormal basis with first vector w (Gram–Schmidt, or `OrthonormalBasis`).
   Use `LinearIsometryEquiv.measurePreserving` to transport Lebesgue measure to ℝ × ℝ^{d−1}
   (coordinates t = w·x + ... , y).
2. Compute `∫ u ∂_w φ` for u = q 1_{z>0} directly. The part `∫_{z>0} q m ψ χ'(m z) dx` splits by
   `MeasureTheory.integral_prod`. The inner 1-D integral over s = z ∈ (0,∞) is
   `∫_0^∞ m χ'(m s) ds = −χ(0)`. Dominated convergence gives the limit
   `−χ(0) ∫_{ℝ^{d−1}} q(y) ψ(y) dy`. This is the surface integral without naming H^{d−1}.
3. Conclude `∫_H q ψ = 0` for all ψ ∈ C_c^1(B), so q vanishes on H ∩ B
   (`continuous` + `ae_eq`-style argument). A nonempty relatively open subset of a hyperplane is a
   set where the affine q vanishes, so `q = A z` (affine functions vanishing on an open subset of
   an affine hyperplane vanish on it; use `AffineSubspace` or a dimension count).
- Mathlib pieces: `MeasureTheory.integral_prod`, `MeasureTheory.tendsto_integral_of_dominated_convergence`,
  `LinearIsometryEquiv.measurePreserving`, `ContDiffBump`, `Real.iteratedDeriv`/`deriv`.

### 3.4 Proposition 3.1 (`sorting`)
Paper route, subsequence by subsequence:
1. Pass to a subsequence so that for each neuron, `H_{i,n} ∩ Ω` is either nonempty for all n or
   empty for all n. In the empty case `z_{i,n}` has constant sign on connected Ω
   (`IsConnected` ⇒ `IsPreconnected` ⇒ intermediate value), so neuron i is affine on Ω.
2. For the remaining indices, |b_{i,n}| ≤ ρ (from a zero x ∈ Ω and |w| = 1), so `θ_{i,n}` is bounded.
   Extract convergent subsequences (`tendsto_subseq` / `IsCompact.tendsto_subseq`), using `ρ`
   from boundedness of Ω.
3. Define the classes as the equivalence classes of `θ_i = ±θ_j` on the limits. Pick the
   representative θ(k), and flip the sign of θ(k) when H_k ∩ Ω = ∅ so z < 0 on Ω.
4. Flip neurons by (2.1), `relu t = relu (−t) + t`, and absorb `a z` into ℓ_n.
5. Items (i) and (ii) follow from uniform convergence on compacts, which uses `ρ`-bounds,
   and from the count (|K| = N forces all neurons non-affine, so ℓ_n is constant).
- The `Decomp` structure records exactly this output. Its fields are proved in order.
- Mathlib pieces: `Filter.Tendsto`, `IsCompact.tendsto_subseq`, `Finset.sum`,
  `Equiv` for classes (`Setoid`), `Set.ncard`.

### 3.5 Proposition 5.1 (`limit_identity`), CORRECTED
Replace the paper's (5.2) and the strip estimate by the following, which uses only the sign
structure off the hyperplanes.

Let `S = ⋃_k H_k`. This is a finite union of hyperplanes, so it is closed and Lebesgue-null
(`finite_hyperplanes_null`). Its complement `Ω ∖ S` is open and has full measure in Ω.

(a) **Balls off hyperplanes.** Let B be an open ball with closure in `Ω ∖ S`. On B each `z_k`
(k ∈ all clusters) has constant sign. Since `z_{i,n} → z_k` uniformly on `closure B`, for large n
each neuron `i ∈ C_k` has the sign of z_k on B. Hence:
- if z_k < 0 on B (inactive or on the negative side): v_{k,n} = 0 on B for large n;
- if z_k > 0 on B: v_{k,n} = P_{k,n} on B for large n, and P_{k,n} → A_k z_k uniformly on B by
  Prop 4.1 (𝒜-convergence is uniform on bounded sets).
So `v_{k,n} → A_k σ(z_k)` **uniformly on B** for every k. (This is the only place a limit of
v_{k,n} is used, and the bound on coefficients never appears.)

(b) **Identify ℓ.** For large n on B, `ℓ_n = g_n − Σ_k v_{k,n}` (the identity from `Decomp`,
pointwise on Ω). Thus `ℓ_n → u − Σ_k A_k σ(z_k)` in `L¹(B)`, since `g_n → u` in L¹_loc. By
`affine_L1_limit`, ℓ_n converges in 𝒜 to some ℓ∞, and `u = Σ_k A_k σ(z_k) + ℓ∞` a.e. on B.
The limit ℓ∞ does not depend on B, because ℓ_n is a single sequence.

(c) **Cover.** Cover `Ω ∖ S` by such balls, which is possible since it is open. Null sets
(`S`) are invisible to a.e. equality, so the identity holds a.e. on Ω.

Inactive clusters: their σ(z_k) vanishes on Ω by `off_sign`, so they add nothing. Hence the
statement sums over all k.

Why this fixes the gap: (a) needs no bound on a_{i,n}. The argument never estimates v_{k,n} on the
strip, which is where the counterexample of §0 lives. Balls are chosen inside `Ω ∖ S`, so each
sign pattern is constant there. The strip is avoided because only measure-zero sets are excluded.

### 3.6 Proposition 4.1 (`cluster_limit`)
Paper route, with one fix: the point x₀ needs `generic_point_on_hyperplane`.
1. Pick x₀ ∈ (H_k ∩ Ω) ∖ ⋃_{j≠k} H_j, which is possible by `generic_point_on_hyperplane`. Pick
   a ball B around x₀ whose closure lies in Ω and misses all H_j with j ≠ k.
2. On B, every v_{j,n} (j ≠ k) is affine for large n, so `g_n = v_{k,n} + m_n` on B with m_n ∈ 𝒜.
3. On K ⊂ B^− compact with nonempty interior, v_{k,n} = 0, so `m_n → m` in 𝒜 by
   `affine_L1_limit`, and `u = m` a.e. on B^−.
4. On K ⊂ B^+, v_{k,n} = P_{k,n}, so `P_{k,n} = g_n − m_n → u − m` in L¹(K). Then `P_{k,n} → q`
   in 𝒜 and `u = m + q` a.e. on B^+.
5. Hence `u = m + q 1_{z_k > 0}` a.e. on B. Since `u ∈ W^{1,1}_loc` and m is affine,
   `q 1_{z_k>0} ∈ W^{1,1}(B)`. Lemma 2.2 gives `q = A_k z_k`.
6. The limit of P_{k,n} is A_k z_k, which is the statement.
Note: K must be a *compact with nonempty interior*, so use closed balls inside B^±.

### 3.7 Theorem 1.1, first part (`main_L1loc`)
1. Choose representatives `f n` (networks) with `un n =ᵐ f n` on Ω. L¹_loc convergence and
   W^{1,1}_loc are unaffected by a.e. changes (`ae` congruence of integrals).
2. Apply `sorting` to get φ and a `Decomp` for `g_n := f (φ n)`. `L1locConv` passes to the
   subsequence (`Tendsto.comp` with `StrictMono.tendsto_atTop`).
3. Let K = `activeSet Ω ϑ`. For each active k, apply `cluster_limit`, choose A_k.
4. Apply `limit_identity` to get u = Σ_k A_k σ(z_k) + ℓ∞ a.e. on Ω.
5. Counting. Let `s = |K|` (active count, `s ≤ L ≤ N`).
   - If `s = N`, then `ℓ_n` is constant (`full_const`), so ℓ∞ has zero linear part. Then
     u is a network with N neurons (the N active neurons, constant absorbed into the constant term).
   - If `s ≤ N − 1`, write ℓ∞ as one neuron by `affine_is_one_neuron`. Total `s + 1 ≤ N`
     neurons. Pad with zero weights if needed.
   - Inactive k contribute zero on Ω (`off_sign`).
   Conclude `u ∈ NNset Ω N`.
Mathlib pieces: `Finset.sum_le_sum`, `Fin` padding (`Fin.castLE` / `Function.extend`), `Set.ncard`.

### 3.8 Theorem 1.1, second part (`main_W1p`)
1. Fix a ball B with closure in Ω. Testing `WeakConvW1p Ω q` with functions supported in B
   (extended by zero) gives `WeakConvW1p (ball) ⊤` for `un` restricted to B. The hypotheses
   allow this: `f0 ∈ L^∞(B)` extended by zero lies in `L^q(Ω)` because B is bounded.
2. The Rellich–Kondrachov axiom then gives `un → u` in L¹(B). A finite cover of each compact
   K ⊆ Ω by such balls gives L¹_loc convergence. (Compactness of K gives a finite subcover:
   `IsCompact.elim_finite_subcover`.)
3. `u ∈ W^{1,p}(Ω) ⊆ W^{1,1}_loc(Ω)`: `MemLp.integrableOn` on the bounded Ω, and
   the weak gradient restricts. Apply `main_L1loc`.

### 3.9 Corollary 6.1 (`cor_minimiser`)
Proof outline: take a minimising sequence in `NNset Ω N`. Its W^{1,p} norms are bounded by
`hcoer` applied at `M = inf + 1`. For 1 < p < ∞, W^{1,p} is reflexive, so a subsequence converges
weakly. This step needs an axiom or a Mathlib-level fact. The paper cites reflexivity without
proof, and Mathlib has no W^{1,p} space. Then `hlsc` gives `E u ≤ inf`, and `main_W1p` gives
`u ∈ NNset Ω N`. Networks lie in `W^{1,p}`, since they are Lipschitz on bounded Ω.

### 3.10 Corollary 6.2 (`cor_multiplicative`)
Let `v_n = un / φ`. Then `v_n ∈ NN` and `v_n → u/φ` in L¹_loc, because 1/φ is bounded on compacts.
Also `u/φ ∈ W^{1,1}_loc` by the product rule (Lipschitz times W^{1,1}_loc; standard). Apply
`main_L1loc`.

## 4. Standard results used (axioms), and what is not an axiom

| Result | Used in | Status |
|---|---|---|
| Rellich–Kondrachov for W^{1,1}(ball) ↪ L¹ | `main_W1p` | **axiom in file** (`rellich_kondrachov_ball`) |
| Product rule: W^{1,1}_loc × locally Lipschitz ∈ W^{1,1}_loc | `cor_multiplicative` | planned axiom (not yet stated) |
| Reflexivity of W^{1,p} (1<p<∞) / sequential compactness of bounded sets | `cor_minimiser` | planned axiom (not yet stated) |
| Riesz + Hahn–Banach: weak convergence in W^{1,p} ⇔ duality formulation | definition of `WeakConvW1p` | definitional here, so no axiom |

Everything else is proved in the paper and should be proved in Lean. The paper's proofs of
Lemma 2.2 (surface integral) and of the uniform claim (5.2) are replaced as described above.

## 5. Suggested order of work

1. `affine_L1_limit` (3.1): short, uses finite-dimensional norms.
2. `relu_neg_identity`, `affine_is_one_neuron`, `hyperplane_null`, `finite_hyperplanes_null`:
   easy lemmas that unlock the rest.
3. `affine_times_halfspace` (3.3): the most technical part. Prove it on the ball via Fubini.
4. `generic_point_on_hyperplane`: needs a Baire or measure argument inside a hyperplane.
5. `sorting` (3.4): the longest combinatorial proof. Build `Decomp` field by field.
6. `cluster_limit` (3.6), then `limit_identity` (3.5, corrected).
7. `main_L1loc` (3.7), which is bookkeeping.
8. `main_W1p` (3.8), using the axiom.
9. Corollaries 6.1 and 6.2.

Each step can be checked with `lake env lean` on the file. Replace one `sorry` at a time.

## 6. Choices I made (for the user to redirect)

- Weak derivatives are defined by hand, since Mathlib has no W^{1,p}. The test-function
  definition is the standard one.
- Networks are functions on all of ℝ^d, and `NNset` is the a.e.-on-Ω closure. This matches the
  paper's "agrees a.e. with" in the definition of 𝒩_N.
- "At most N neurons" is modelled as N slots with allowed zero weights.
- Weak convergence in W^{1,p} is defined by duality. This is equivalent to the usual definition
  and avoids building the dual space.
- Corollary 6.1 is stated for 1 < p < ∞ only. The weak-∗ case is analogous.
- Proposition 5.1 is stated in the corrected form (§3.5). The paper's version is not provable
  as written, though its conclusion (5.1) is true.
