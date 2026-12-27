# Formalisation plan: Theorem 1.1 (closedness of shallow ReLU networks)

Statements are in `ShallowReLU.lean`. It type-checks on the installed Mathlib with 11 `sorry`s.
The assembly of Theorem 1.1 from the intermediate results is already proved, so those statements
are sufficient to give the theorem. That does not show that each of them is provable.

Check: `cd ~/mathlib_env && lake env lean <path>/ShallowReLU.lean`

## 1. Scope

In scope: both statements of Theorem 1.1 (`theorem_1_1`, `theorem_1_1_weak`).
Out of scope: Corollaries 6.1 and 6.2 and Examples 6.3 and 6.4.

**Axiom (one):** `rellich_kondrachov_ball`, W^{1,1}(B) compactly embedded in L^1(B).
It is used only for the weak/weak-∗ statement. My searches of Mathlib found no Rellich–Kondrachov
and no Sobolev spaces on domains (its Sobolev spaces are Fourier-defined, on the whole space).

## 2. Modelling decisions (please review these, Lean cannot check them)

| Paper | Lean | Comment |
|---|---|---|
| ℝ^d | finite-dim real inner product space `E` | `Nontrivial E` is d ≥ 1 |
| θ = (w,b), affine v·x+q | both `E × ℝ`, evaluated by `ev` | so (4.1) is `Σ aᵢ • θᵢ`, Prop. 4.1 is `P → A • θ` |
| u ∈ N_N | a.e. equality with `Network.eval` on Ω | |
| L¹_loc convergence | `eLpNorm` → 0 on each compact K ⊆ Ω | avoids the Bochner integral's value 0 on non-integrable functions |
| W^{1,1}_loc | `MemW11loc`: weak gradient against C_c^∞ tests | |
| weak / weak-∗ in W^{1,p} | `WeakTendstoW1p`: u_n and ∇u_n tested against L^q | equivalence with the abstract weak topology is standard and **not** formalised |

## 3. Dependency graph

```
exists_clustering (3.1) ───────────────┬──────────────────────────────┐
exists_point_on_single_hyperplane ─┐   │                              │
affine_tendsto_of_L1 (2.1) ────────┴─ local_form (4.2) ─┐             │
tendsto_boundary_layer ── Lemma 2.2 ────────────────────┴ cluster_limit (4.1)
affine_tendsto_of_L1 ─────────────────────────────── affine_part_limit (5.1)
mem_NN_of_repr (2.2 + count) ──────────────────────────────────────────┤
                                                   closed_of_networks ─ theorem_1_1   [proved]
rellich (axiom) ── tendstoL1loc_of_weak ─┬─ theorem_1_1_weak           [proved]
memW11loc_of_memW1p ─────────────────────┘
```

## 4. Proof strategy for each `sorry`

One shared helper should be written first (not yet in the file): **locality of a.e. equality**.
If U is open and f = g a.e. on every closed ball K ⊆ U, then f = g a.e. on U
(`measure_null_of_locally_null`). It is used in 4.2 and 5.1.

### `affine_tendsto_of_L1` (Lemma 2.1)
Linear map `E × ℝ →ₗ L¹(K)`. It is injective: an affine function that is a.e. zero on an open set
is zero there (`Measure.eqOn_open_of_ae_eq`). Apply `LinearMap.isClosedEmbedding_of_injective`.
The range is closed, so the L¹ limit g lies in it, and inducing gives ℓₙ → l.

### `tendsto_boundary_layer` and Lemma 2.2 (**differs from the paper**)
The paper integrates over H_θ with respect to surface measure. We avoid surface measure and
Fubini by a rescaling in the normal direction. Let M = m+1 and T x = x + (1/M − 1) z(x) w.
Then z(Tx) = z(x)/M, x ↦ x − z(x)w is unchanged by T, and det DT = 1/M
(`LinearMap.transvection.det`, `map_linearMap_addHaar_eq_smul_addHaar`, translation invariance).
So
  ∫_{z>0} M χ'(M z) F = ∫_{z>0} χ'(z(x)) F(Tx) → ∫_{z>0} χ'(z(x)) F(x − z(x)w)
by dominated convergence.

Lemma 2.2 then goes as follows.
1. Take x₁ ∈ H ∩ B and a smooth bump η at x₁ supported in B. Put ψ = η·q and
   χ(t) = `smoothTransition (2 − t²)`, so χ(0)=1, χ has compact support and χ' ≤ 0 on t>0.
2. Test the weak derivative with φ_m = ψ·χ(M z). Here ∂_w z = 1.
3. As m → ∞, the term with ∂_wψ and the term with g both vanish by dominated convergence
   (H is null: `Measure.addHaar_affineSubspace`).
4. Hence ∫_{z>0} χ'(z(x)) (q²η)(x − z(x)w) = 0. The integrand is continuous and ≤ 0,
   so it vanishes everywhere on {z>0}.
5. Pick t₀ > 0 with χ'(t₀) < 0 and set x = y + t₀w for y ∈ H. This gives q²η = 0 on H.
6. So q = 0 on a relative neighbourhood of x₁ in H, and linear algebra gives q = A • θ.

I have checked this argument by hand only. It is the first thing to formalise.

### `exists_clustering` (Proposition 3.1)
The most bookkeeping. The steps are:
1. Pigeonhole on the finitely many patterns `i ↦ Meets Ω (θ i n)`, giving a subsequence with a
   constant pattern I.
2. For i ∈ I, |b| ≤ sup_Ω |x|. Extract one subsequence in the compact product (sphere × interval)^I
   (`IsCompact.tendsto_subseq`).
3. Quotient I by the setoid θᵢ = ±θⱼ, choosing representatives. If H misses Ω, orient the
   representative so that z < 0 on Ω (intermediate value theorem, preconnectedness).
4. Neurons outside I are affine on Ω. Put them, and the a·z terms from sign flips, into ℓₙ.
5. For (ii), card K = N forces singleton classes, I = everything and no flips, so ℓₙ = (0, c).

It is worth splitting steps 1–2 into a separate extraction lemma.

### `exists_point_on_single_hyperplane`
Parametrise H by y ↦ x₁ + y with y ∈ w^⊥. Each other H_j pulls back to a proper affine subspace
(if it were everything, then η_j = ±θ). That subspace is null for Haar measure on w^⊥, while the
preimage of Ω is open and non-empty. This also covers d = 1.

### `local_form` and `cluster_limit` (equation (4.2), Proposition 4.1)
As in the paper. Take a ball B around the point, with closure in Ω and missing the other
hyperplanes. Uniform convergence of z_{i,n} on the closure makes the other clusters affine on B
for large n. Apply Lemma 2.1 on closed balls in B⁻, then in B⁺, and use locality.
For 4.1, the function q·1_{z>0} = u − m has weak normal derivative ⟪G, w⟫ − ⟪m.1, w⟫ on B.
Apply Lemma 2.2 and uniqueness of limits.

### `affine_part_limit` (Proposition 5.1) (**small simplification**)
Instead of the sets D_ε, use closed balls D ⊂ Ω that miss every H_k, k ∈ K. On such D each
v_{k,n} is eventually P_{k,n} or 0, and clusters outside K vanish. So ℓₙ converges in L¹(D),
and Lemma 2.1 applies. These balls cover Ω minus a null set, so locality finishes the proof.
One such ball exists because Ω is non-empty and open.

### `mem_NN_of_repr`
Enumerate s inside `Fin N` and pad with aᵢ = 0 and a fixed unit vector (needs d ≥ 1).
If card s < N and l.1 ≠ 0, one spare neuron is (a,w,b) = (‖v‖, v/‖v‖, ρ), with c = q − ‖v‖ρ.

### `tendstoL1loc_of_weak`
The paper's three lines expand to the following.
1. On a ball B with closure in Ω, the functionals h ↦ ∫_B uₙh on L^∞(B) are pointwise bounded.
   `banach_steinhaus` and h = sign uₙ bound ‖uₙ‖_{L¹(B)}. Do the same for each gradient component.
2. Apply the axiom to get a subsequence converging in L¹(B) to some g.
3. Test against bounded h to get g = u a.e.
4. Every subsequence has such a further subsequence, so the whole sequence converges
   (`tendsto_of_subseq_tendsto`).
5. Cover the compact set by finitely many balls.

### `memW11loc_of_memW1p`
`MemLp` with p ≥ 1 gives local integrability on Ω.

## 5. Order of work

Line counts are rough guesses.

| Step | Content | Lines | Risk |
|---|---|---|---|
| 1 | boundary layer and Lemma 2.2 | 200–300 | medium: new argument, test-function calculus |
| 2 | Lemma 2.1, locality, hyperplane facts | 150 | low |
| 3 | Proposition 3.1 | 200–300 | medium: subsequences and quotient indexing |
| 4 | `local_form`, Propositions 4.1 and 5.1 | 250–350 | low to medium |
| 5 | neuron counting | 60 | low |
| 6 | weak convergence part | 150 | low to medium: Lᵖ duality plumbing |

After steps 1–5 the first statement is complete. Once the files grow, split them into `Defs`,
`Prelim`, `BoundaryLayer`, `Sorting`, `Cluster`, `Main` and `Weak`.

**Done means:** no `sorry`; `#print axioms theorem_1_1` shows only `propext`, `Classical.choice`
and `Quot.sound`; `theorem_1_1_weak` shows those plus `rellich_kondrachov_ball`.

## 6. Observations on the paper

I found no error in the proof of Theorem 1.1 on reading it. Formalising needs these points made
explicit:
- Proposition 5.1 needs Ω ≠ ∅, otherwise ℓₙ is unconstrained. "Connected" supplies this.
- Padding with unused neurons needs a unit vector, so d ≥ 1 (the paper assumes it).
- The second statement omits identifying the limit and passing from a subsequence to the whole
  sequence (steps 3 and 4 above).
- Lemma 2.2 only uses the derivative in the normal direction, so it is stated that way.
