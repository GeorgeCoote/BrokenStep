# Formalisation plan for Theorem 1.1

Statements are in [`Statements.lean`](Statements.lean) (Lean v4.37.1 with Mathlib).
The file elaborates. Open proofs are `sorry`, and there are no `axiom`s.
`exists_positive_partition` and `cyclic_phase_inequality` are fully proved.

## 1. Main decisions

**No axioms.** Mathlib has no Hilbert–Schmidt class, trace class or Parseval frames as far as
my searches showed. The parts needed are small enough to define and prove directly.

**Definitions**

```lean
def hsSq (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (v : Fin n → E) (_ : Orthonormal ℂ v), ∑ i, ‖X (v i)‖ₑ ^ 2

def IsNuclearRep (X : E →L[ℂ] F) (u : ℕ → F) (v : ℕ → E) : Prop :=
  ∀ x, HasSum (fun n => ⟪v n, x⟫_ℂ • u n) (X x)
def traceNorm (X : E →L[ℂ] F) : ℝ≥0∞ :=
  ⨅ (u) (v) (_ : IsNuclearRep X u v), ∑' n, ‖u n‖ₑ * ‖v n‖ₑ
def IsAlmostNormal (T) : Prop := traceNorm (star T * T - T * star T) ≠ ⊤

def IsParsevalFrame (ψ : κ → E) : Prop := ∀ u, ∑ k, ‖⟪ψ k, u⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2
def frameError (A B : E →L[ℂ] E) : ℝ≥0∞ :=
  ⨅ (n) (ψ : Fin n → E) (x y : Fin n → ℝ) (_ : IsParsevalFrame ψ), frameCost A B ψ x y
```

- Values are in `ℝ≥0∞`, so `‖X‖₂ = ∞` and divergent sums need no side conditions.
- `traceNorm` is the **nuclear norm**. It equals `Tr|X|` on Hilbert spaces, but that equality is
  not proved here. A reader of the final theorem has to accept it, or we add it as a lemma.
- `H = ⨁ H_j` is `lp E 2`, `T` is `lp.mapCLM`, and `T ⊕ S` acts on `WithLp 2 (H × K)`.
- Mathlib's inner product is linear in the second slot, so the paper's `⟨u, ψ⟩` is `⟪ψ, u⟫`.

## 2. Two departures from the paper

**(a) Lemma 2.1(i) without a joint spectral measure.** Put `N = C + iD` and
`P_k = f_k(N)`, where the `f_k` are products of tent functions on a δ-grid. The `P_k` are
positive, not projections. Since `∑P_k = 1` and `∑x_k P_k = C`, the cross terms cancel exactly:

    ∑ₖ tr((A−x_k) J*P_kJ (A−x_k)) = ‖CJ−JA‖₂² + tr J*[∑ₖ (C−x_k) P_k (C−x_k)]J
                                  ≤ ‖CJ−JA‖₂² + δ² dim H.

Writing each `J*P_kJ` as `∑ₗ |ψ_kl⟩⟨ψ_kl|` gives the Parseval frame. Then let δ → 0.
This needs only the continuous functional calculus. The key lemma is proved.

**(b) A Lipschitz cut-off in Section 5.** Replace the smooth `f` by `f(z) = (Im z − ½)₊`.

- Step 2: in an eigenbasis of a unitary `R`, `[X, f(R)]` has entries `(f(λ_b) − f(λ_a)) X_ab`.
  So `‖[X,f(R)]‖₂ ≤ ‖[X,R]‖₂`. This removes the Fourier series and `N_f`; both `K` terms are ≤ 8.
- Step 3: only continuity of `g = f²` is needed. Approximate `g` uniformly by a trigonometric
  polynomial `p` of degree `< L`, for which `⟨e_z, p(U) e_z⟩` is the mean of `p`.
- The constants become `c = g₀²/256` and error `17/2`, with `g₀` the mean of `f²`.

## 3. Key statements

```lean
-- Lemma 2.1(i)
theorem frameError_le_intertwining (A B) (hA) (hB) (J : E →ₗᵢ[ℂ] K) (C D) (hC) (hD)
    (hCD : Commute C D) :
    frameError A B ≤ hsSq (C ∘L J - J ∘L A) + hsSq (D ∘L J - J ∘L B)     -- coercions elided

-- Theorem 1.1(a)
theorem theorem_1_1a : P.totalError ≤ dilationDist P.T ∧ dilationDist P.T ≤ 2 * P.totalError
theorem theorem_1_1a_iff  : (∃ K S M, IsStarNormal M ∧ hsSq (opSum P.T S - M) ≠ ⊤) ↔ P.totalError ≠ ⊤
theorem theorem_1_1a_extra : P.totalError ≠ ⊤ → ∃ K S M, … IsAlmostNormal S ∧
    (IsCompactOperator P.T → IsCompactOperator S ∧ IsCompactOperator M)
```

The upper bound is split in two. This separates the analysis from the operator plumbing.

- `BlockPair.exists_intertwiner`: from frames, build `J` and a normal `M₀` with
  `‖M₀J−JT‖₂² + ‖M₀*J−JT*‖₂² ≤ 2·∑d + ε`, with `M₀` compact if `T` is.
- `dilation_of_intertwiner`: for any `T`, `J` and normal `M₀` with both defects in S₂, compress to
  `(range J)ᗮ` to get `S` and `M`.

```lean
-- Section 4
theorem weight_le (m) (ζ η) (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) (u) :
    ∑ z, weight m z * ‖u z‖ ^ 2 ≤ ‖U (8*m) u - ζ • u‖ ^ 2 + ‖V (8*m) u - η • u‖ ^ 2
-- Section 5
theorem prop_5_1 : ∃ c C₀ : ℝ, 0 < c ∧ ∀ (m : ℕ) [NeZero m],
    ENNReal.ofReal (c * Real.log (8*m) - C₀) ≤ frameError (AL (8*m)) (BL (8*m))
-- Section 6
theorem theorem_1_1b : ∃ H (T : H →L[ℂ] H), IsCompactOperator T ∧ IsAlmostNormal T ∧
    ∀ K S M, IsStarNormal M → hsSq (opSum T S - M) = ⊤                  -- instances elided
```

## 4. Dependencies

    hsSq basics ─┬─ Lemma 2.1(ii) ─ exists_intertwiner ─┐
                 ├─ dilation_of_intertwiner ────────────┼─ Thm 1.1(a) ─┐
                 └─ Lemma 2.1(i) ─ lower_bound ─────────┘              │
    positive_partition + frame_of_partition ─┘                         ├─ Thm 1.1(b)
    cyclic inequality ─ weight_le ─┐                                   │
    spectral + Schur bounds ───────┼─ YL_le, le_trace_YL ─ Prop 5.1 ───┘
    moments + Weierstrass ─────────┘

## 5. Work packages

Line counts are rough guesses at finished Lean.

| # | Content | Route and Mathlib tools | Lines |
|---|---|---|---|
| 1 | `hsSq_eq_tsum`, adjoint, composition | Parseval (`l2Space`), swap `ENNReal` sums | 150 |
| 2 | S₂·S₂* ⊆ S₁, block sums of nuclear reps | nuclear representation from a Hilbert basis | 150 |
| 3 | Frame lemmas, (1.3), trace bound, 2.1(ii) | rescale labels; `Tr Y = ∑⟨ψ,Yψ⟩` | 150 |
| 4 | Rest of Lemma 2.1(i) | `CFC.sqrt` for `ψ_kl`; identity in §2(a) | 120 |
| 5 | Block operators, compactness iff norms → 0 | finite-rank limits, `isCompactOperator_of_tendsto` | 150 |
| 6 | `lower_bound` | `J_j = lp.single`; union of orthonormal families; `‖Re E‖₂²+‖Im E‖₂² = ‖E‖₂²` | 100 |
| 7 | `exists_intertwiner` | `K₀ = ℓ²(Σ j, Fin n_j)`; clip labels to `±‖A_j‖`, `±‖B_j‖` | 200 |
| 8 | `dilation_of_intertwiner` | `W(u,v)=Ju+v` as a `LinearIsometryEquiv`; 2×2 block identities | 250 |
| 9 | Shifts, Lemma 4.1 | basis computations; rank-two commutator | 150 |
| 10 | Loops, (4.3), Lemma 4.2 | `loop` injective/disjoint by `omega` cases; product of phases is −1; proved cyclic lemma; `AntitoneOn.integral_le_sum` | 250 |
| 11 | Spectral and Schur bounds | `cfc_le_iff`; eigenbasis of normal `R` from `directSum_isInternal_of_commute` on Re `R`, Im `R` | 150 |
| 12 | Rows/columns, moments, Step 3 | `span_fourier_closure_eq_top`, transferred from `AddCircle` to the spectrum | 200 |
| 13 | `YL_le`, `le_trace_YL`, Prop 5.1 | algebra as in the paper; small `m` absorbed into `C₀` | 150 |
| 14 | Section 6 and Example 6.1 | `L_j = 8·2^(8^j)`; anticommutation gives `a²+b² ≤ 1` | 200 |

**Order.** Do 8, 12 and 11 first, as I expect the most friction there: `WithLp` coercions,
`AddCircle` versus `Circle`, and the missing ready-made eigenbasis for normal operators (I found
none in `InnerProductSpace/Spectrum.lean`). Then 1–7 complete part (a). Packages 9–13 do not
depend on part (a) and can run in parallel with it. Finish with 14.

**Suggested files:** `Ideals` (1–2), `Frames` (3–4), `BlockDiagonal` (5–7), `Dilation` (8),
`Torus` (9–10), `Growth` (11–13), `Main` (14).

## 6. Fidelity notes and checks

- I found no error in the paper's argument on reading it through.
- `L = 8m` needs `m ≥ 1`, since `ZMod 0 = ℤ`.
- The blocks are indexed by `ℕ` from 0. Block `j` in Lean is block `j+1` in the paper.
- The upper bound of (a) is stated for blocks and `K` in universe `Type`. The lower bound is
  universe-polymorphic. `dilationDist` ranges over separable `K : Type`, as the paper's spaces
  are separable.
- Elaboration does not show that a `sorry`d statement is true. I checked numerically for
  `m = 1,2,3` (random `ζ, η, x, y`): loop adjacency and disjointness, Lemma 4.1, Lemma 4.2,
  (5.1) with the new cut-off, the two `K` bounds, and the `g₀²/4` diagonal bound. The other
  statements are checked by reading only.
