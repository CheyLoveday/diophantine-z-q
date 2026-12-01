import ZInQKernel.Contrib.OneProof.MsHeegnerStages.BaseZeroAnchored

/-!
# The conductor-one Heegner data of the anchored point

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-base-zero` (tex 4330–4346: "The conductor-one
height formula makes the specified point torsion"; the specified point is the unaveraged
ring-class point, tex 4345, 2411–2416) with the CM points of the point relations (tex 2914–2917:
"Choose the CM points `x_d ∈ X₀(N)(H_d)` by compatible proper ideal lattices and the fixed
orientations at `N`, and put `y_d = π(x_d)`").

`BaseZeroModelGA` asks, as a field, for `HeegnerDataSqrt` of the anchored point
`anchorBasePoint (printDatum_anchor print hu)`. That proposition is existential (newform,
lattice, scale, Heegner form, embedding of `H_1`, a point `y ∈ E(H_1)` with `ι(y) = φ(τ)` and
`P = Tr_{H_1/K} y`) together with conditions on `K`. For the anchored point every existential is
supplied by the anchor itself: the newform, lattice and scale are those of the parametrization
`cp`, the Heegner form is the anchored form of `y_1` (`exists_anchored_form`), the embedding is
`ι ∘ (H_1 ⊆ Kˢ ⊆ K̄ ≃ ℚ̄)`, the point is `y_1` (`anchorPt`) and the trace is `anchorBasePoint_spec`.
So the conductor-one point of the height formula *is* the anchored point; no comparison of two
independently chosen Heegner points is needed here.

* **`heegnerDataSqrt_of_anchor`** (PROVED): `HeegnerDataSqrt` of `anchorBasePoint hA`, from the
  conditions on `K` alone;
* **`heegnerDataSqrt_of_staged`** (PROVED): the same with `[K : ℚ] = 2`, `K` totally complex,
  `disc K ∉ {−3, −4}` and `√k ∈ K ∖ ℚ` derived from a staged presentation (`K = ℚ(√k)`) and the
  companion conditions `k < 0`, `k` squarefree, `k ≡ 1 mod 4`, `k ≠ −3`; the splitting of the
  primes of `2N` in `K` (tex 2720–2722) remains a hypothesis;
* **`unitFactor_eq_one_of_staged`** (PROVED): the Cai–Chen–Liu unit factor is one under the same
  companion conditions (tex 2920–2922).

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Heegner

open ZInQ.Manuscript.RC.PrintsArith ZInQ.Contrib.CloudB3RC53.CST
open ZInQ.Contrib.CloudB3E2.NormCochain
open ZInQ.Contrib.OneProof.MsHeegnerStages
open ZInQ.Manuscript.RC.Wiring (HeegnerDataSqrt)
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields NumberField
open WeierstrassCurve WeierstrassCurve.Affine

open Classical

variable {K : Type} [Field K] [NumberField K] {E : WeierstrassCurve ℚ} {p : CSTParam E}
  {ι : Qbar →ₐ[ℚ] ℂ} {κ : Qbar ≃ₐ[ℚ] AlgebraicClosure K} {D : HeegnerPointData E}

/-- **The conductor-one Heegner data of the anchored point** (PROVED; tex 2914–2917, 4330–4346):
the parametrization's newform, lattice and scale, the anchored Heegner form of `y_1`, the embedding
`ι ∘ embQ`, the point `y_1` and `anchorBasePoint = Tr_{H_1/K} y_1`, with the conditions on `K`
as hypotheses. -/
theorem heegnerDataSqrt_of_anchor (hE : E.IsElliptic) (k : ℚ) (hA : FullAnchor E K p ι κ D)
    (hK2 : Module.finrank ℚ K = 2) (hKc : IsTotallyComplex K) (hD3 : discr K ≠ -3)
    (hD4 : discr K ≠ -4) (hsplit : ∀ q : ℕ, q.Prime → q ∣ newformLevel E → SplitsIn K q)
    (h2 : SplitsIn K 2) (ht : ∃ t : K, t ∉ (algebraMap ℚ K).range ∧ t ^ 2 = algebraMap ℚ K k) :
    HeegnerDataSqrt E hE k K (anchorBasePoint hA) := by
  obtain ⟨A₀, B₀, C₀, hH₀, h₀⟩ := exists_anchored_form hA
  refine ⟨p.f, p.hf, p.Lat, p.hLat, p.hCM, p.κ, p.hκ, hK2, hKc, hD3, hD4, hsplit, A₀, B₀, C₀, hH₀,
    ι.comp (embQ κ (ringField K 1)), anchorPt hA 1 (Nat.coprime_one_left _), ?_,
    anchorBasePoint_spec hA, h2, ht⟩
  rw [← Point.map_map, anchorPt_spec]
  exact h₀

/-- `√k` is not rational when `k < 0` (PROVED). -/
theorem sqrt_not_rat {r : K} {k : ℤ} (hr : r ^ 2 = (k : K)) (hk0 : k < 0) :
    r ∉ (algebraMap ℚ K).range := by
  rintro ⟨q, rfl⟩
  have h : algebraMap ℚ K (q ^ 2) = algebraMap ℚ K (k : ℚ) := by
    rw [map_pow, hr, map_intCast]
  have h' : q ^ 2 = (k : ℚ) := (algebraMap ℚ K).injective h
  have hq : (0 : ℚ) ≤ q ^ 2 := sq_nonneg q
  rw [h'] at hq
  have : (0 : ℤ) ≤ k := by exact_mod_cast hq
  omega

/-- **The conditions on `K = ℚ(√k)` from the companion facts** (PROVED; tex 2595–2603, 2720):
`[K : ℚ] = 2`, `K` totally complex, `disc K = k ∉ {−3, −4}`, and `√k ∈ K ∖ ℚ`. -/
theorem fieldFacts_of_sqrt {r : K} {k : ℤ} (hr : r ^ 2 = (k : K))
    (hgen : Algebra.adjoin ℚ {r} = ⊤) (hk0 : k < 0) (hksq : Squarefree k)
    (hk4 : k % 4 = 1) (hk3 : k ≠ -3) :
    Module.finrank ℚ K = 2 ∧ IsTotallyComplex K ∧ discr K ≠ -3 ∧ discr K ≠ -4 ∧
      ∃ t : K, t ∉ (algebraMap ℚ K).range ∧ t ^ 2 = algebraMap ℚ K ((k : ℤ) : ℚ) := by
  have hdisc : discr K = k := ZInQ.Manuscript.RC.Wiring.discr_of_sqrt hr hgen hk0 hksq hk4
  refine ⟨ZInQ.Manuscript.RC.Wiring.finrank_of_sqrt hr hgen hk0,
    ZInQ.Manuscript.RC.Wiring.isTotallyComplex_of_sqrt hr hk0, ?_, ?_,
    ⟨r, sqrt_not_rat hr hk0, by rw [hr, map_intCast]⟩⟩
  · rw [hdisc]; exact hk3
  · rw [hdisc]; intro h; rw [h] at hk4; norm_num at hk4

/-- **The conductor-one Heegner data of the anchored point over `K = ℚ(√k)`** (PROVED): as
`heegnerDataSqrt_of_anchor`, with the conditions on `K` from `fieldFacts_of_sqrt`; the splitting
of the primes of `2N` in `K` (tex 2720–2722) is the remaining hypothesis. -/
theorem heegnerDataSqrt_of_staged (hE : E.IsElliptic) (hA : FullAnchor E K p ι κ D) {r : K}
    {k : ℤ} (hr : r ^ 2 = (k : K)) (hgen : Algebra.adjoin ℚ {r} = ⊤) (hk0 : k < 0)
    (hksq : Squarefree k) (hk4 : k % 4 = 1) (hk3 : k ≠ -3)
    (hsplit : ∀ q : ℕ, q.Prime → q ∣ newformLevel E → SplitsIn K q) (h2 : SplitsIn K 2) :
    HeegnerDataSqrt E hE ((k : ℤ) : ℚ) K (anchorBasePoint hA) := by
  obtain ⟨hK2, hKc, hD3, hD4, ht⟩ := fieldFacts_of_sqrt hr hgen hk0 hksq hk4 hk3
  exact heegnerDataSqrt_of_anchor hE _ hA hK2 hKc hD3 hD4 hsplit h2 ht

/-- **The unit factor of Cai–Chen–Liu is one over `K = ℚ(√k)`** (PROVED; tex 2920–2922:
`𝒪_K^× = {±1}`). -/
theorem unitFactor_eq_one_of_sqrt {r : K} {k : ℤ} (hr : r ^ 2 = (k : K))
    (hgen : Algebra.adjoin ℚ {r} = ⊤) (hk0 : k < 0) (hksq : Squarefree k)
    (hk4 : k % 4 = 1) (hk3 : k ≠ -3) : cclUnitFactor K 1 = 1 := by
  apply cclUnitFactor_eq_one_of_discr_lt (ZInQ.Manuscript.RC.Wiring.finrank_of_sqrt hr hgen hk0)
  rw [ZInQ.Manuscript.RC.Wiring.discr_of_sqrt hr hgen hk0 hksq hk4]
  omega

end ZInQ.Contrib.OneProof.Ms2Heegner
