# Plan: Lean 4 / Mathlib formalisation of Theorem 1.1

Paper: *Weak closedness of shallow ReLU networks of fixed width in Sobolev spaces* (`paper.pdf`).

Skeleton: `formalisation/ShallowReLU.lean`. It type-checks with **0 errors** against the
installed Mathlib (v4.37.1) and contains **17 `sorry`s**, which are the proof obligations below.
The only axioms are two standard results from the literature (Section 3). Every statement is my
reading of the paper and should be reviewed before the proofs are attempted.

## 1. Gap found in the paper (fix before formalising §5)

**Proposition 5.1, claim (5.2), is false as stated.** The proof bounds `|a_{i,n}|` as if the output
weights were bounded, but the paper never shows this, and they can diverge. Counterexample
(d = 1, N = 3, Ω = (-1,1)): take `t → 0`, `M = 1/t`, and neurons `M σ(x+t) - 2M σ(x) + M σ(x-t)`.
Then `P_{k,n} = 0` (so `A_k = 0`), `v_{k,n} → 0` in `L^1` (L^1 norm ≈ t), but
`sup |v_{k,n}| = 1` for all `n`, so the convergence is not uniform. I checked this numerically.

**Repair (keeps the paper's structure, and I believe it is correct):**

* Replace uniform convergence on compacts by *local L^1 convergence on balls*. Lemma 4.2 (the
  paper's §4 argument restricted to a ball `B` meeting no `H_j`, `j ≠ k`) already gives
  `v_{k,n} → A_k σ(z_k)` in `L^1(B)`, because `u = m + A_k σ(z_k)` on `B` by (4.2).
* For balls meeting no hyperplane, uniform convergence holds (sign of `z_k` is constant on `B`).
* Let `Z` = union of pairwise intersections of the hyperplanes `H_j`. It is Lebesgue-null
  (`badSet_null`). For `x ∈ Ω \ Z`, pick a ball `B_x` avoiding every `H_j` not through `x`.
  Then `B_x` meets at most one hyperplane.
* `ℓ_n` is a single sequence in `A`. It converges (Lemma 2.1 on one ball), and on each `B_x` it
  equals `u_n - Σ v_{k,n}`, which converges in `L^1(B_x)`. So `u = Σ A_k σ(z_k) + ℓ` a.e. on
  each `B_x`. Lindelöf gives countably many `B_x`, and `Z` is null, so the identity holds a.e. on Ω.
* Nothing is needed about `L^1` on compact sets, so no `δ_n`-strip estimate is required. The
  conclusion (5.1) and Theorem 1.1 are unaffected.

Other points I checked and found correct: Lemma 2.1, Lemma 2.2 (the test function `ψχ(m z)` argument),
the sign-flip identity (2.1), formula (2.2), Proposition 3.1 (i)/(ii), Proposition 4.1 (given the
local lemma), the second statement of Theorem 1.1, Corollaries 6.1 and 6.2, Remark 5.2, and
Examples 6.3 and 6.4 (the Heaviside limit is not continuous, and the one-sided limits of Example 6.4
at 0 differ).

## 2. Design

* **Ambient space.** `Vec d := EuclideanSpace ℝ (Fin d)`, so `|w| = 1` and `‖·‖` agree with the paper.
* **Parameters.** `Param d` is a structure `(w, b)` with `‖w‖ = 1`. `Param.z`, `Param.H`, `Param.neg`.
* **Networks.** `Net d N` has a fixed-size tuple `(a, θ, c)`, so zero output weights give "at most N".
  `NN Ω N := {u | ∃ f, u =ᵐ[Ω] f.eval}`, matching the paper's a.e. convention.
* **Sobolev notions.** Mathlib (this version) has no weak derivatives or `W^{1,p}`. I defined
  `HasWeakGrad`, `IsW11`, `IsW11loc`, `WeakConvW1p` and `BoundedW1p` locally, using directional
  weak derivatives against `C^1_c(Ω)` test functions. `WeakConvW1p` uses the conjugate exponent
  `ENNReal.conjExponent p`, so `p = ∞` gives weak-∗.
* **Clusters.** `Rep` is a sequence of representations. `ClusterDecomp` bundles the output of
  Proposition 3.1 (subsequence, sign-flipped representation `R`, affine remainder `ℓ n`, clusters
  `C k`, limits `θ0 k`, and the `L^1_loc` hypothesis). The later lemmas take a `ClusterDecomp`,
  so the subsequence and sign-flip bookkeeping is done once.

## 3. Standard results taken as axioms (not in Mathlib, not proved in the paper)

1. `rellich_weak_to_strong`: on a ball, a weakly convergent sequence in `W^{1,1}(B)` converges
   strongly in `L^1(B)` (compact embedding, Rellich–Kondrachov).
2. `weak_subseq_W1p`: bounded sequences in `W^{1,p}(Ω)`, `1 < p ≤ ∞`, have weakly (weak-∗)
   convergent subsequences (reflexivity; separable predual for `p = ∞`).

Lemma 2.2 uses a half-space Gauss–Green formula. I prefer to prove it (Fubini plus FTC in
coordinates with `e₁ = w`) rather than axiomatise it, since it is elementary. If that proves too
costly, it can become a third axiom.

## 4. Dependency graph and Lean names

```
relu_neg (proved)            affine_costs_one_neuron      Lemma 2.1: affine_limit_of_L1
Lemma 2.2: jump_forces_multiple
badSet_null (Z null)
sorting_neurons  (Prop 3.1)  -> ClusterDecomp
  cluster_inactive_vanishes (3.1 i),  all_active_const (3.1 ii)
local_cluster_identification (Lemma 4.2, repaired form)
  -> cluster_affine_limit (Prop 4.1)
  -> limit_cluster_form (5.1; repaired proof via balls B_x, Z null)
main_theorem (Thm 1.1, part 1)  -> main_theorem_weak (Thm 1.1, part 2, via rellich axiom)
minimiser_exists (Cor 6.1, via weak_subseq_W1p and main_theorem_weak)
weighted_closed  (Cor 6.2)
example_heaviside, example_disconnected, abs_sharp  (Ex 6.3, 6.4, Remark 5.2)
```

## 5. Proof plan per obligation

| Lean name | Plan | Difficulty |
|---|---|---|
| `affine_costs_one_neuron` | `a = ‖v‖`, `w = v/‖v‖`, `b = ρ`, `c = q - ‖v‖ρ`. Argument `≥ 0` on Ω by Cauchy–Schwarz. | easy |
| `affine_limit_of_L1` | `‖·‖_{L¹(K)}` is a norm on finite-dim `A`; norms are equivalent; the sequence is Cauchy, so it converges. Use `LinearMap`/`FiniteDimensional` norm equivalence. | medium |
| `jump_forces_multiple` | Paper's argument: `∫_H qφ = ∫(g − 1_{z>0}∂_w q)φ` (half-space Gauss–Green, FTC in coordinates), then `φ = ψχ(mz)`, `m → ∞`, dominated convergence, so `q = 0` on `H ∩ B`, hence `q = A z`. | hard |
| `badSet_null` | Each `H_j ∩ H_l` (`j ≠ l`) is an affine subspace ≠ ⊤, or empty. `Measure.addHaar_affineSubspace` gives measure 0. Finite union. | easy |
| `sorting_neurons` | Subsequence with bounded `θ_{i,n}` (bias bounded by ρ for inactive hyperplanes); classes `θ_i = ±θ_j` in the limit; sign flips via (2.1); remaining neurons absorbed in `ℓ n`. Case split on `K` as in the paper. | hard (combinatorics) |
| `cluster_inactive_vanishes` | `z_{i,n} → z_k` uniformly on compacts, and `z_k < 0` on Ω (normalised sign), so every neuron in the cluster is zero on `K` for large `n`. | easy |
| `all_active_const` | `|K| = N = L` forces all classes to be singletons and `I = {1..N}`, so no affine neurons remain and `ℓ n = c_n`. | easy |
| `local_cluster_identification` | Paper §4 on `B`: `m_n := ℓ_n + Σ_{j≠k} v_{j,n}` is affine on `B` for large `n`. Lemma 2.1 on `B^-` and `B^+` gives `m_n → m` and `P_{k,n} → q`; (4.2) and Lemma 2.2 give `q = A z_k`. Then `v_{k,n} = u_n − m_n → A σ(z_k)` in `L¹(B)`. | medium |
| `cluster_affine_limit` | Choose `x₀ ∈ H_k ∩ Ω` off the other hyperplanes (exists: finitely many lower-dim sets), take a ball there, and apply the local lemma. Limit `A` is unique since `P_{k,n}` is one sequence. | easy |
| `limit_cluster_form` | Repaired §5 (see §1). | medium |
| `main_theorem` | Apply `sorting_neurons` to the chosen representatives (L¹ unchanged by a.e. modification), then `limit_cluster_form`. Count neurons: if `|K| ≤ N−1` write `ℓ` as one neuron via `affine_costs_one_neuron`; if `|K| = N`, `ℓ` is constant (`all_active_const`). | medium |
| `main_theorem_weak` | Weak convergence in `W^{1,p}(Ω)` ⇒ weak in `W^{1,1}(B)` for each ball `B` with closure in Ω (restriction is bounded and `B` is bounded). `rellich_weak_to_strong` gives `L¹(B)`; cover compacts by finitely many balls; apply `main_theorem`. | medium |
| `minimiser_exists` | Minimising sequence in `NN` is bounded (coercivity), so `weak_subseq_W1p` gives a subsequence. `main_theorem_weak` puts the limit in `NN`; lower semicontinuity gives `E u ≤ inf`. Networks are Lipschitz, so `NN ⊆ W^{1,p}` (Ω bounded). | medium |
| `weighted_closed` | `1/φ` is bounded and Lipschitz on compacts, so `v_n = u_n/φ → u/φ` in `L¹_loc`, and `u/φ ∈ W^{1,1}_loc`. Apply `main_theorem`. | easy–medium |
| `example_heaviside`, `example_disconnected` | Networks are continuous on ℝ, but the one-sided limits differ, so no network equals the limit a.e. on Ω. Heaviside is not in `W^{1,1}_loc` (its gradient would be δ). Convergence by direct computation. | medium |
| `abs_sharp` | `|x| = 2σ(x) − x` on `(-1,1)` (two neurons); `|x| ∉ NN_1` since a one-neuron network is affine on one side of its kink. | easy |

Suggested order: the easy lemmas (`affine_costs_one_neuron`, `badSet_null`,
`cluster_inactive_vanishes`, `all_active_const`, `abs_sharp`), then `affine_limit_of_L1`,
`jump_forces_multiple`, then `local_cluster_identification` and `cluster_affine_limit`,
then `sorting_neurons` (the largest piece), then `limit_cluster_form`, `main_theorem`,
`main_theorem_weak`, and finally the corollaries and examples.

## 6. Things I'd flag for review

* The `ClusterDecomp` fields (especially `rep`, `conv`, `distinct`) are my transcription of the
  output of Proposition 3.1. A mistake there would make `sorting_neurons` either false or vacuous.
* `IsW11loc` quantifies over balls-like `U` with compact closure in Ω. This is the W^{1,1}_loc
  notion I need. It is a definition, not a theorem.
* `WeakConvW1p` requires convergence of gradients as well as values. This is the standard weak
  convergence in `W^{1,p}`, but the definition is mine and should be checked.
* `Rep.netFun` / `ClusterDecomp.rep` are pointwise on Ω, while `NN` is a.e. The first step of
  `main_theorem` replaces each `u_n` by its representative. This is harmless for `L¹` convergence.
