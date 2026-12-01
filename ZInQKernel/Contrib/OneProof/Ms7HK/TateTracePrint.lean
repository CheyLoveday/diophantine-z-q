import ZInQKernel.Contrib.OneProof.Ms7HK.EichlerShimura
import ZInQKernel.Contrib.OneProof.Ms2Calibration.Blocks.FrobeniusDet
import ZInQKernel.Contrib.OneProof.RC.CalLocalLengths.Suppliers
import ZInQKernel.Contrib.RC53Assist.NewformPeriodsDictionary.Dictionary
import ZInQKernel.RouteK.Rank.LFunctionCd

/-!
# `FrobeniusTateTracePrint` from `EichlerShimuraReduction`

The leaf `FrobeniusTateTracePrint` asks, for an elliptic `E / ℚ` with an integral model `E_ℤ`,
an odd prime `r ∤ Δ(E_ℤ)`, a number field `K`, a place `v ∋ r` of `K` with residue field of
cardinality `r`, and a local Frobenius lift `φ` at `v`, that the Tate-module matrix of `φ` has
trace `r + 1 - #(E_ℤ mod r)(𝔽_r)`.

It follows from `EichlerShimuraReduction` with no further input:

* the tree's Frobenius dictionary `moving_isFrobAt_of_residueDegreeOne` makes the global image of
  `φ` an arithmetic Frobenius at `r` (`IsFrobAt`);
* `trace_tateMatrix` turns the matrix trace into the trace of `ρ_T` on `T₂E`;
* **model choice** (`natCard_redCurve_primeIdealQ`): the reduction of the minimal model of `E`
  at the place over `r` has as many points as `E_ℤ mod r`. The model `E_ℤ` is already good at
  `r` (`goodAt_of_integral`), its reduction is `E_ℤ ⊗ κ_v`
  (`reduction_placeBaseChange_eq_map`), and `κ_v ≅ 𝔽_r`.

Main results (PROVED): **`frobeniusTateTracePrint_of_eichlerShimura`**, and
**`frobeniusTateTracePrint_of_hasse_km`**, the leaf from the inputs of `Ms7HK.Frobenius` (the
print `HasseFrobeniusQuadratic` and `KatzMazurEtale`, now PROVED as `Ms7HK.katzMazurEtale`) and the
two glue statements of `Ms7HK.EichlerShimura`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7HK

open NumberField IsDedekindDomain
open ZInQ.Contrib.RC53Assist.NewformPeriodsDictionary (primeIdealQ residueFieldEquivZModQ)
open ZInQ.Contrib.OneProof.Ms3Interface (placeBaseChange)

/-- **An integral model with discriminant prime to `r` is good at `r`** (in the sense of
`Nonvanishing.GoodAt`). PROVED. -/
theorem goodAt_of_integral {E : WeierstrassCurve ℚ} {Ez : WeierstrassCurve ℤ}
    (hEz : Ez.map (Int.castRingHom ℚ) = E) {r : ℕ} (hr : r.Prime) (hΔ : ¬ (r : ℤ) ∣ Ez.Δ) :
    ZInQ.Manuscript.RC.Nonvanishing.GoodAt E r := by
  subst hEz
  have hden (a : ℤ) : ¬ r ∣ ((Int.castRingHom ℚ) a).den := by
    simp [hr.ne_one]
  have hΔ0 : Ez.Δ ≠ 0 := fun h => hΔ (h ▸ dvd_zero _)
  unfold ZInQ.Manuscript.RC.Nonvanishing.GoodAt
  refine ⟨hden _, hden _, hden _, hden _, hden _, ?_, ?_⟩
  · rw [WeierstrassCurve.map_Δ, eq_intCast]
    exact_mod_cast hΔ0
  · rw [WeierstrassCurve.map_Δ, eq_intCast, padicValRat.of_int,
      padicValInt.eq_zero_of_not_dvd hΔ, Nat.cast_zero]

/-- The rational prime `r` lies in the place `primeIdealQ r`. -/
theorem mem_primeIdealQ {r : ℕ} (hr : r.Prime) :
    ((r : ℕ) : 𝓞 ℚ) ∈ (primeIdealQ r hr).asIdeal :=
  Ideal.subset_span (Set.mem_singleton _)

/-- **The reduction of a good integral model is its reduction mod `v`**: for `E_ℤ` with good
reduction at `v`, the reduction of `E_ℤ ⊗ ℚ_v` (`placeBaseChange`) is `E_ℤ ⊗ κ_v`. PROVED. -/
theorem reduction_placeBaseChange_eq_map (Ez : WeierstrassCurve ℤ)
    (v : HeightOneSpectrum (𝓞 ℚ))
    [WeierstrassCurve.HasGoodReduction (v.adicCompletionIntegers ℚ)
      (placeBaseChange (Ez.map (Int.castRingHom ℚ)) v)] :
    WeierstrassCurve.reduction (v.adicCompletionIntegers ℚ)
        (placeBaseChange (Ez.map (Int.castRingHom ℚ)) v) =
      Ez.map (Int.castRingHom (resField v)) := by
  set R := v.adicCompletionIntegers ℚ
  set W := placeBaseChange (Ez.map (Int.castRingHom ℚ)) v
  have hint : W.integralModel R = Ez.map (Int.castRingHom R) := by
    apply WeierstrassCurve.ext
    · apply IsFractionRing.injective R (v.adicCompletion ℚ)
      rw [WeierstrassCurve.integralModel_a₁_eq]
      simp [W, WeierstrassCurve.baseChange]
    · apply IsFractionRing.injective R (v.adicCompletion ℚ)
      rw [WeierstrassCurve.integralModel_a₂_eq]
      simp [W, WeierstrassCurve.baseChange]
    · apply IsFractionRing.injective R (v.adicCompletion ℚ)
      rw [WeierstrassCurve.integralModel_a₃_eq]
      simp [W, WeierstrassCurve.baseChange]
    · apply IsFractionRing.injective R (v.adicCompletion ℚ)
      rw [WeierstrassCurve.integralModel_a₄_eq]
      simp [W, WeierstrassCurve.baseChange]
    · apply IsFractionRing.injective R (v.adicCompletion ℚ)
      rw [WeierstrassCurve.integralModel_a₆_eq]
      simp [W, WeierstrassCurve.baseChange]
  rw [WeierstrassCurve.reduction, hint, WeierstrassCurve.map_map]
  congr 1

/-- **Model choice**: for an integral model `E_ℤ` of `E` with `r ∤ Δ(E_ℤ)`, the reduction of the
minimal model of `E` at the place over `r` has as many points as `E_ℤ mod r`. PROVED. -/
theorem natCard_redCurve_primeIdealQ {E : WeierstrassCurve ℚ} {Ez : WeierstrassCurve ℤ}
    (hEz : Ez.map (Int.castRingHom ℚ) = E) {r : ℕ} (hr : r.Prime) (hΔ : ¬ (r : ℤ) ∣ Ez.Δ) :
    Nat.card (redCurve E (primeIdealQ r hr)).toAffine.Point =
      Nat.card (Ez.map (Int.castRingHom (ZMod r))).toAffine.Point := by
  have hg := goodAt_of_integral hEz hr hΔ
  rw [← ZInQ.Contrib.OneProof.Ms3Interface.natGenerator_eq_of_natCast_mem hr
    (mem_primeIdealQ hr)] at hg
  subst hEz
  have hgr : WeierstrassCurve.HasGoodReduction ((primeIdealQ r hr).adicCompletionIntegers ℚ)
      (placeBaseChange (Ez.map (Int.castRingHom ℚ)) (primeIdealQ r hr)) :=
    ZInQ.Contrib.OneProof.Ms3Interface.hasGoodReduction_baseChange_congr _ _ _
      (ZInQ.Manuscript.RC.GlueSweep.Ana.hasGoodReduction_of_goodAt (primeIdealQ r hr) hg)
  have h1 := ZInQ.Literature.natCard_point_reduction_minimal
    (R := (primeIdealQ r hr).adicCompletionIntegers ℚ)
    (placeBaseChange (Ez.map (Int.castRingHom ℚ)) (primeIdealQ r hr))
  rw [reduction_placeBaseChange_eq_map] at h1
  refine h1.trans ?_
  have : Fact r.Prime := ⟨hr⟩
  have hell : (Ez.map (Int.castRingHom (ZMod r))).IsElliptic := by
    refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
    rw [WeierstrassCurve.map_Δ, eq_intCast]
    exact fun h => hΔ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have key := ZInQ.Literature.natCard_point_map_ringEquiv (Ez.map (Int.castRingHom (ZMod r)))
    (residueFieldEquivZModQ r hr).symm
  rw [WeierstrassCurve.map_map] at key
  have hall : ∀ f : ℤ →+* resField (primeIdealQ r hr),
      Ez.map f = Ez.map (Int.castRingHom (resField (primeIdealQ r hr))) :=
    fun f => by rw [RingHom.ext_int f (Int.castRingHom _)]
  rw [hall] at key
  exact key

/-- **`FrobeniusTateTracePrint` from `EichlerShimuraReduction`.** The global image of `φ` is an
arithmetic Frobenius at `r` (`moving_isFrobAt_of_residueDegreeOne`), so its trace on `T₂E` is
`r + 1 - #Ẽ(κ)` at the place over `r` (`EichlerShimuraReduction`), which is
`r + 1 - #(E_ℤ mod r)` by model choice. PROVED. -/
theorem frobeniusTateTracePrint_of_eichlerShimura
    (hES : ZInQ.Contrib.OneProof.Ms3Interface.EichlerShimuraReduction) :
    ZInQ.Contrib.OneProof.Ms2Calibration.Blocks.FrobeniusTateTracePrint := by
  intro E _ Ez hEz r hr hr2 hΔ K _ _ S v φ hv hres hφ
  have hnorm : Ideal.absNorm v.1.asIdeal = r := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, hres]
  have hF := ZInQ.Contrib.RC53Assist.Calibration.moving_isFrobAt_of_residueDegreeOne v hr hv
    hnorm φ hφ
  rw [ZInQ.Contrib.RC53Assist.Calibration.localTateMatrix,
    ZInQ.Manuscript.RC.TateWiring.trace_tateMatrix,
    hES E r hr hr2 (goodAt_of_integral hEz hr hΔ) _ hF (primeIdealQ r hr) (mem_primeIdealQ hr),
    natCard_redCurve_primeIdealQ hEz hr hΔ]

/-- **`FrobeniusTateTracePrint` from Hasse III, Katz–Mazur 2.3.1 and the two glue statements**
(`TateSpecializationFrob`, `FrobNonScalarPrime`). PROVED. -/
theorem frobeniusTateTracePrint_of_hasse_km (hH : HasseFrobeniusQuadratic)
    (hK : KatzMazurEtale) (hS : TateSpecializationFrob) (hNS : FrobNonScalarPrime) :
    ZInQ.Contrib.OneProof.Ms2Calibration.Blocks.FrobeniusTateTracePrint :=
  frobeniusTateTracePrint_of_eichlerShimura (eichlerShimuraReduction_of_hasse_km hH hK hS hNS)

end ZInQ.Contrib.OneProof.Ms7HK
