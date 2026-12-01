import ZInQKernel.Contrib.OneProof.Ms7HK.TwoTorsion
import ZInQKernel.Contrib.OneProof.Ms7TS.Rational

/-!
# The `tateRep` interface and the Eichler–Shimura leaves from the torsion layer over `ℚ̄`

The standalone layer `Ms7TS` proves, from the points of `E`, that reduction at a place over an
odd good prime `r` gives a `ℤ₂`-linear isomorphism `T₂(E(ℚ̄)) ≃ T₂((E mod r)(𝔽̄_r))` carrying a
decomposition-group element inducing `x ↦ x^r` to Frobenius (`exists_tateEquiv_frob_rat`). This
file connects it to the leaves:

* **`TateRepInterface`** (the remaining residual): a
  `ℤ₂`-linear isomorphism of `TateMod E 2` with the Tate module `T₂(E(ℚ̄))` intertwining
  `tateRep E 2 h` with an automorphism `σ_h` of `ℚ̄ = AlgebraicClosure ℚ`, where `σ_h`
  preserves a place over `r` and induces `x ↦ x^r` there whenever `IsFrobAt h r`. `GalQ`,
  `TateMod` and `tateRep` enter as in `TateSpecializationFrob`.
* **`TateSpecializationFrobModel`**: the specialization glue with target `E mod r` (`modP`), the
  reduction of `E`'s own model, in place of the reduction of Mathlib's chosen minimal model.
* `tateSpecializationFrobModel_of_interface`: PROVED from the interface and `Ms7TS`.
* `natCard_modP_eq_redCurve` (model choice) and `eichlerShimuraReduction_of_model`,
  `eichlerShimuraReduction_of_interface`, `frobeniusTateTracePrint_of_interface`: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7HK

open NumberField IsDedekindDomain WeierstrassCurve WeierstrassCurve.Affine TauCeti
open ZInQ.Manuscript.RC.PrintsArith (GalQ TateMod tateRep)
open ZInQ.Contrib.OneProof.Ms7TS (GoodRat modP)
open ZInQ.Contrib.OneProof.Ms3Interface (placeBaseChange)
open ZInQ.Contrib.RC53Assist.NewformPeriodsDictionary (primeIdealQ residueFieldEquivZModQ)

attribute [local instance] Classical.propDecidable

/-- **The `tateRep` interface** (residual). For every
`E/ℚ` with `Δ ≠ 0` there is a `ℤ₂`-linear isomorphism `e : TateMod E 2 ≃ T₂(E(ℚ̄))`,
`ℚ̄ = AlgebraicClosure ℚ`, such that every `h` acts through an automorphism `σ_h` of `ℚ̄`
(`e ∘ tateRep E 2 h = T₂(σ_h) ∘ e`), and whenever `IsFrobAt h r` for a prime `r`, `σ_h` preserves
a valuation subring `O` of `ℚ̄` over `r` (`v(r) < 1`) and induces `x ↦ x^r` on its residue field
(`v(σ_h x - x^r) < 1` on `O`). -/
def TateRepInterface : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.Δ ≠ 0 →
    ∃ e : TateMod E 2 ≃ₗ[ℤ_[2]]
        TateModule 2 (E.toAffine.baseChange (AlgebraicClosure ℚ)).Point,
      ∀ h : GalQ, ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
        (∀ x, e (tateRep E 2 h x) = TateModule.mapLinearMap
          (Point.map (W' := E.toAffine) (σ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ))
            (e x)) ∧
        ∀ r : ℕ, r.Prime → ZInQ.Contrib.ChebFD.C10.IsFrobAt h r →
          ∃ O : ValuationSubring (AlgebraicClosure ℚ),
            O.valuation (r : AlgebraicClosure ℚ) < 1 ∧ (∀ x, x ∈ O ↔ σ x ∈ O) ∧
              ∀ x ∈ O, O.valuation (σ x - x ^ r) < 1

/-- **Specialization of the `2`-adic Tate module with Frobenius, own model** (GLUE, adjusted
target). At an odd prime `r` at which `E` is good and an arithmetic Frobenius `h` at `r`, there
is a `ℤ₂`-linear isomorphism `e : T₂E ≃ T₂(E mod r)` over `𝔽̄_r` with `e ∘ ρ_T(h) = π ∘ e`. -/
def TateSpecializationFrobModel : Prop :=
  ∀ (E : WeierstrassCurve ℚ) (r : ℕ) (hr : r.Prime), r ≠ 2 →
    ZInQ.Manuscript.RC.Nonvanishing.GoodAt E r → ∀ h : GalQ,
      ZInQ.Contrib.ChebFD.C10.IsFrobAt h r →
        haveI := Fact.mk hr
        ∃ e : TateMod E 2 ≃ₗ[ℤ_[2]] T2Red (ZMod r) (modP E r),
          ∀ x, e (tateRep E 2 h x) = frobT (ZMod r) (modP E r) (e x)

/-- The leaves' good-reduction predicate is `GoodRat`. -/
theorem goodRat_of_goodAt {E : WeierstrassCurve ℚ} {r : ℕ}
    (hg : ZInQ.Manuscript.RC.Nonvanishing.GoodAt E r) : GoodRat E r :=
  hg

/-- **`TateSpecializationFrobModel` from `TateRepInterface`**: compose the interface's `e` with the
reduction isomorphism of `Ms7TS` on `T₂(E(ℚ̄))`. PROVED. -/
theorem tateSpecializationFrobModel_of_interface (hI : TateRepInterface) :
    TateSpecializationFrobModel := by
  intro E r hr hr2 hg h hF
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨e, he⟩ := hI E hg.2.2.2.2.2.1
  obtain ⟨σ, hσ, hplace⟩ := he h
  obtain ⟨O, hO, hOσ, hfr⟩ := hplace r hr hF
  obtain ⟨e₂, he₂⟩ := ZInQ.Contrib.OneProof.Ms7TS.exists_tateEquiv_frob_rat hO hr2
    (goodRat_of_goodAt hg) (σ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ) hOσ hfr
  exact ⟨e.trans e₂, fun x => by
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hσ, he₂]⟩

/-! ### Model choice -/

/-- The place of `ℚ` over `r` is `primeIdealQ r`. -/
theorem eq_primeIdealQ {r : ℕ} (hr : r.Prime) {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : ((r : ℕ) : 𝓞 ℚ) ∈ v.asIdeal) : v = primeIdealQ r hr := by
  have hmax := (primeIdealQ r hr).isMaximal
  have hle : (primeIdealQ r hr).asIdeal ≤ v.asIdeal :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hv)
  exact HeightOneSpectrum.ext ((hmax.eq_of_le v.isPrime.ne_top hle).symm)

/-- **Residues of `r`-integral rationals**: an element `x` of the completion's integers equal to
an `r`-integral rational `q` has residue the image of `q ∈ ZMod r`. -/
theorem residue_eq_of_rat {r : ℕ} (hr : r.Prime) [Fact r.Prime]
    (x : (primeIdealQ r hr).adicCompletionIntegers ℚ) {q : ℚ} (hq : ¬r ∣ q.den)
    (hx : algebraMap _ ((primeIdealQ r hr).adicCompletion ℚ) x =
      algebraMap ℚ ((primeIdealQ r hr).adicCompletion ℚ) q) :
    IsLocalRing.residue _ x = (residueFieldEquivZModQ r hr).symm (q : ZMod r) := by
  set f := (residueFieldEquivZModQ r hr).symm
  have hxR : x * (q.den : (primeIdealQ r hr).adicCompletionIntegers ℚ) = (q.num : _) := by
    apply IsFractionRing.injective _ ((primeIdealQ r hr).adicCompletion ℚ)
    rw [map_mul, map_natCast, map_intCast, hx,
      ← map_natCast (algebraMap ℚ ((primeIdealQ r hr).adicCompletion ℚ)),
      ← map_intCast (algebraMap ℚ ((primeIdealQ r hr).adicCompletion ℚ)), ← map_mul,
      Rat.mul_den_eq_num]
  have h1 := congrArg (IsLocalRing.residue _) hxR
  rw [map_mul, map_natCast, map_intCast] at h1
  have hdZ : ((q.den : ℕ) : ZMod r) ≠ 0 := by
    rwa [ne_eq, CharP.cast_eq_zero_iff (ZMod r) r]
  have h2 : f (q : ZMod r) * ((q.den : ℕ) : resField (primeIdealQ r hr)) =
      (q.num : resField (primeIdealQ r hr)) := by
    rw [← map_natCast f, ← map_intCast f, ← map_mul, Rat.cast_def, div_mul_cancel₀ _ hdZ]
  have hden : ((q.den : ℕ) : resField (primeIdealQ r hr)) ≠ 0 := by
    rw [← map_natCast f]
    exact (_root_.map_ne_zero f).mpr hdZ
  exact mul_right_cancel₀ hden (h1.trans h2.symm)

/-- **The reduction of `E`'s own model at the place over a good `r` is `E mod r`.** -/
theorem reduction_placeBaseChange_eq_modP {E : WeierstrassCurve ℚ} {r : ℕ} (hr : r.Prime)
    [Fact r.Prime] (hg : ZInQ.Manuscript.RC.Nonvanishing.GoodAt E r)
    [WeierstrassCurve.HasGoodReduction ((primeIdealQ r hr).adicCompletionIntegers ℚ)
      (placeBaseChange E (primeIdealQ r hr))] :
    WeierstrassCurve.reduction ((primeIdealQ r hr).adicCompletionIntegers ℚ)
        (placeBaseChange E (primeIdealQ r hr)) =
      (modP E r).map ((residueFieldEquivZModQ r hr).symm : ZMod r →+* _) := by
  rw [WeierstrassCurve.reduction]
  apply WeierstrassCurve.ext
  · exact residue_eq_of_rat hr _ hg.1 (by
      rw [WeierstrassCurve.integralModel_a₁_eq]; simp [WeierstrassCurve.baseChange])
  · exact residue_eq_of_rat hr _ hg.2.1 (by
      rw [WeierstrassCurve.integralModel_a₂_eq]; simp [WeierstrassCurve.baseChange])
  · exact residue_eq_of_rat hr _ hg.2.2.1 (by
      rw [WeierstrassCurve.integralModel_a₃_eq]; simp [WeierstrassCurve.baseChange])
  · exact residue_eq_of_rat hr _ hg.2.2.2.1 (by
      rw [WeierstrassCurve.integralModel_a₄_eq]; simp [WeierstrassCurve.baseChange])
  · exact residue_eq_of_rat hr _ hg.2.2.2.2.1 (by
      rw [WeierstrassCurve.integralModel_a₆_eq]; simp [WeierstrassCurve.baseChange])

/-- **Model choice**: `E mod r` is elliptic and has as many `𝔽_r`-points as the reduction of the
minimal model at the place over `r`. -/
theorem modP_isElliptic_natCard {E : WeierstrassCurve ℚ} {r : ℕ} (hr : r.Prime) [Fact r.Prime]
    (hg : ZInQ.Manuscript.RC.Nonvanishing.GoodAt E r) (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : ((r : ℕ) : 𝓞 ℚ) ∈ v.asIdeal) :
    (modP E r).IsElliptic ∧
      Nat.card (modP E r).toAffine.Point = Nat.card (redCurve E v).toAffine.Point := by
  obtain rfl := eq_primeIdealQ hr hv
  have hg' := hg
  rw [← ZInQ.Contrib.OneProof.Ms3Interface.natGenerator_eq_of_natCast_mem hr hv] at hg'
  have hgr : WeierstrassCurve.HasGoodReduction ((primeIdealQ r hr).adicCompletionIntegers ℚ)
      (placeBaseChange E (primeIdealQ r hr)) :=
    ZInQ.Contrib.OneProof.Ms3Interface.hasGoodReduction_baseChange_congr _ _ _
      (ZInQ.Manuscript.RC.GlueSweep.Ana.hasGoodReduction_of_goodAt (primeIdealQ r hr) hg')
  have hred := reduction_placeBaseChange_eq_modP hr hg
  have hell : (modP E r).IsElliptic := by
    have h := (WeierstrassCurve.hasGoodReduction_iff_isElliptic_reduction
      ((primeIdealQ r hr).adicCompletionIntegers ℚ)).mp hgr
    rw [hred] at h
    refine ⟨isUnit_iff_ne_zero.mpr fun h0 => ?_⟩
    have hu := h.isUnit
    rw [WeierstrassCurve.map_Δ, h0, map_zero] at hu
    exact not_isUnit_zero hu
  refine ⟨hell, ?_⟩
  have h1 := ZInQ.Literature.natCard_point_reduction_minimal
    (R := (primeIdealQ r hr).adicCompletionIntegers ℚ) (placeBaseChange E (primeIdealQ r hr))
  rw [hred] at h1
  rw [← ZInQ.Literature.natCard_point_map_ringEquiv (modP E r)
    (residueFieldEquivZModQ r hr).symm]
  exact h1.symm

/-! ### The leaves -/

/-- **`EichlerShimuraReduction` from Hasse III and the adjusted glue.** By
`TateSpecializationFrobModel`, `ρ_T(h)` is conjugate to `π` on `T₂(E mod r)`, so
`tr ρ_T(h) = r + 1 - #(E mod r)(𝔽_r)` (`trace_det_frobT`, `katzMazurEtale`), which is
`r + 1 - #Ẽ_v(κ_v)` by model choice. PROVED. -/
theorem eichlerShimuraReduction_of_model (hH : HasseFrobeniusQuadratic)
    (hS : TateSpecializationFrobModel) (hNS : FrobNonScalarPrime) :
    ZInQ.Contrib.OneProof.Ms3Interface.EichlerShimuraReduction := by
  intro E r hr hr2 hg h hF v hv
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨hell, hcount⟩ := modP_isElliptic_natCard hr hg v hv
  obtain ⟨e, he⟩ := hS E r hr hr2 hg h hF
  have hconj : e.conj (tateRep E 2 h) = frobT (ZMod r) (modP E r) := by
    ext y
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [he, LinearEquiv.apply_symm_apply]
  have htr := (trace_det_frobT hH katzMazurEtale hNS (by rw [ZMod.card]; exact hr)
    (by rw [ZMod.ringChar_zmod_n]; exact hr2) (modP E r)).1
  rw [← LinearMap.trace_conj' (tateRep E 2 h) e, hconj, htr, traceTarget, ZMod.card, hcount]

/-- **`EichlerShimuraReduction` from Hasse III, the interface and `FrobNonScalarPrime`.**
PROVED. -/
theorem eichlerShimuraReduction_of_interface (hH : HasseFrobeniusQuadratic)
    (hI : TateRepInterface) (hNS : FrobNonScalarPrime) :
    ZInQ.Contrib.OneProof.Ms3Interface.EichlerShimuraReduction :=
  eichlerShimuraReduction_of_model hH (tateSpecializationFrobModel_of_interface hI) hNS

/-- **`FrobeniusTateTracePrint` from Hasse III, the interface and `FrobNonScalarPrime`.**
PROVED. -/
theorem frobeniusTateTracePrint_of_interface (hH : HasseFrobeniusQuadratic)
    (hI : TateRepInterface) (hNS : FrobNonScalarPrime) :
    ZInQ.Contrib.OneProof.Ms2Calibration.Blocks.FrobeniusTateTracePrint :=
  frobeniusTateTracePrint_of_eichlerShimura (eichlerShimuraReduction_of_interface hH hI hNS)

end ZInQ.Contrib.OneProof.Ms7HK
