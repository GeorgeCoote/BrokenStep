# Formalisation plan for Theorem 1.1

Statements are in `Theorem11.lean`. It type-checks against the local Mathlib:

    cd ~/mathlib_env && lake env lean <path>/Theorem11.lean

## Status

- **Proved:** `relu_neg_param` (2.1), `Clustering.L_le`, `exists_netFun_of_card_le`,
  `closed_L1loc` (first statement) and `closed_weak_W1p` (second statement). The last two
  are proved *from* the lemmas below, so the interfaces fit together.
- **Open:** 12 `sorry`s. They have been checked by hand for plausibility, not by Lean.
- **Axiom:** `rellich_kondrachov_ball` only. It is used only for the second statement.

## Finding in the paper

In the proof of Proposition 3.1(i): "for large n all the functions z_{i,n}, i ∈ C_k, are
negative on Ω". This is false. Take Ω = (0,1) and z_n(x) = 1/n − x. Each kink 1/n lies in Ω,
the limit z(x) = −x is negative on Ω and its hyperplane misses Ω, but z_n > 0 on (0, 1/n).

Proposition 3.1(i) itself is true, because it only concerns compact D ⊂ Ω. There
max_D z < 0, so uniform convergence applies. The field `Clustering.vanish` is stated this way
and must be proved this way. Theorem 1.1 is unaffected.

## Modelling decisions

| Paper | Lean | Comment |
|---|---|---|
| \|w\| = 1 | `Param d = sphere 0 1 × ℝ` | compactness and `-θ` come for free |
| space A | `Aff d = E d × ℝ` | convergence in A is product convergence |
| u ∈ N_N | `InNN`, a.e. equality on Ω | as in the paper |
| weak derivative | `HasWeakDeriv`, any direction | Mathlib has no Sobolev spaces on domains |
| L¹_loc convergence | `eLpNorm` on compacts | avoids the junk value of a non-integrable integral |
| weak / weak-∗ in W^{1,p} | test u and ∂ᵢu against all of L^q | **check this**: it is the usual dual characterisation, not derived from a Mathlib weak topology |
| subsequences | `Clustering.ψ` | chosen once; later results concern `S.un` |

The main theorems need neither `1 ≤ N` nor `1 ≤ d`, so these are not assumed.
`limit_representation` does need `Ω.Nonempty`: for Ω = ∅ the functions ℓ_n are unconstrained.

## Dependencies

| Result | Paper | Needs |
|---|---|---|
| `exists_clustering` | Prop. 3.1 | `hyperplane_eq_iff`, `relu_neg_param` |
| `local_representation` | (4.2) | `affine_L1_limit` (Lemma 2.1), `volume_hyperplane` |
| `cluster_limit` | Prop. 4.1 | `local_representation`, `affine_jump` (Lemma 2.2) |
| `cluster_tendstoUniformlyOn` | (5.2) | none |
| `limit_representation` | Prop. 5.1 | (5.2), `affine_L1_limit`, `volume_hyperplane` |
| `closed_L1loc` | Thm. 1.1, first part | 3.1, 4.1, 5.1, `affine_eq_neuron` (eq. 2.2) |
| `tendstoL1Loc_of_tendstoWeakW1p` | second part | Rellich axiom |
| `closed_weak_W1p` | Thm. 1.1, second part | `closed_L1loc`, previous row, `MemW1p.memW11loc` |

## Work packages, in suggested order

### A. `HasWeakDeriv` API (not yet stated; needed by C, D and F)
Restriction to a smaller open set; a.e. congruence; sum and difference; a C¹ function has its
classical derivative; a.e. uniqueness (`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`);
linearity in the direction `v`.

### B. Geometry and finite dimensions (routine)
- `hyperplane_eq_iff`: if H = H', translating a point of H by w^⊥ shows w' = ±w.
- `volume_hyperplane`: a proper affine subspace, so `Measure.addHaar_affineSubspace`.
- `affine_eq_neuron`: w = v/‖v‖ and b = sup over Ω of ‖x‖.
- `affine_L1_limit`: the map `Aff d → L¹(K)` is linear and injective, because K has interior.
  Its domain is finite-dimensional, so it is a closed embedding. This replaces the paper's
  Cauchy argument and gives the limit and the a.e. identity together.

### C. `affine_jump`, Lemma 2.2 (the hardest analysis)
I suggest **departing from the paper**, which integrates by parts on a half-space and needs
surface measure on H. Use Fubini instead.
1. Put r = 1_{z>0}·q − (∂_w q)·relu(z) = 1_{z>0}·(q∘π), where π projects onto H.
2. r has a weak derivative along w. It vanishes off H, and so a.e.
3. Write x = π x + z(x)·w, using an isometry `E d ≃ w^⊥ × ℝ` (measure preserving).
4. Test with φ = ψ(π x)·η(z x) supported in the ball. Then 0 = ∫ r ∂_w φ = −η(0) ∫_H q ψ.
5. So q = 0 on a relatively open part of H, hence on H, hence q = A·z.

Step 2 needs the weak derivative of relu∘z, also by Fubini or by smooth approximation.

### D. `exists_clustering`, Proposition 3.1 (long bookkeeping)
1. Pigeonhole on the finitely many patterns `Fin N → Bool` to fix which H_{i,n} meet Ω.
2. For those that meet Ω, |b| ≤ sup‖x‖. Apply `IsCompact.tendsto_subseq` to the product.
3. Take the quotient by θᵢ = ±θⱼ and enumerate the classes with `Fin L`.
4. Choose signs; use `IsPreconnected.intermediate_value` for constant sign, and
   `relu_neg_param` to move the affine term into ℓ_n.
5. `vanish`: argue on compact D (see the finding above).
6. `const`: N classes force singletons, no flips and ℓ_n = (0, c_n).

Split this into one lemma per step before filling it in.

### E. `local_representation`, (4.2)
- x₀ ∈ H_k ∩ Ω off the other H_j: each H_j ∩ H_k is closed with empty interior in H_k.
- On a small closed ball the other clusters are affine for large n, so u_n = v_{k,n} + m_n.
- Apply 2.1 on one compact ball on the negative side to get m_n → m. Limits are unique, so
  every other compact ball there gives the same m. Exhaust by countably many balls.
- Repeat on the positive side for P_{k,n}.

Then `cluster_limit` is short: subtract m (package A) and apply `affine_jump`.

### F. Limit and weak convergence
- `cluster_tendstoUniformlyOn`: as in the paper (`Metric.tendstoUniformlyOn_iff`).
- `limit_representation`: D a closed ball in Ω; choose a point off ⋃H_k to see that D_ε has
  interior; apply 2.1; exhaust Ω by countably many balls.
- `MemW1p.memW11loc`: L^p ⊂ L¹_loc, and linearity in the direction.
- `tendstoL1Loc_of_tendstoWeakW1p`, on a ball B with closure in Ω:
  1. Banach–Steinhaus on L^q for h ↦ ∫u_n h, then h = 1_B·sign u_n, bounds ‖u_n‖_{L¹(B)}.
     The same applies to each ∂ᵢu_n.
  2. Rellich gives an L¹(B) limit of a subsequence; testing with bounded h identifies it as u.
  3. `tendsto_of_subseq_tendsto` gives the whole sequence; cover K by finitely many balls.

## Done criterion

No `sorry`, and `#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound` for
`closed_L1loc`, plus `rellich_kondrachov_ball` for `closed_weak_W1p`.

## Outside the scope of Theorem 1.1

Corollaries 6.1 and 6.2 and Examples 6.3 and 6.4. Example 6.3 and Remark 5.2 would make cheap
tests that the definitions mean what they should.

## Possible later split into files

`Defs`, `WeakDeriv`, `Affine`, `Jump`, `Clustering`, `Limit`, `WeakConvergence`, `Main`.
