import ZInQKernel.Contrib.OneProof.K16ConcMilneDet
import ZInQKernel.Contrib.OneProof.K16EllInstantiation
import ZInQKernel.Contrib.OneProof.RC.Even.EllMilneConstrained

/-! # The local determinants of the K16 cone of `E_ℓ` at every deleted odd place

For `C := katoK16EllConeData ℓ hℓ fam x 𝔭` and `q : C.ι` (a deleted odd place, `p q = #κ(q)`):

* `katoK16ConeDataConc_eq_gen` (`rfl`): the separable-closure cone `katoK16ConeDataConc` is
  `katoK16ConeDataConcGen` at `Ω = katoGapAΩ`, `Ω' = katoGapAΩ'`;
* `katoK16EllType ℓ fam x q = ellPlaceType ℓ fam x (p q)` (active / inactive good / old bad);
* `katoK16EllE ℓ fam x 𝔭 q = cycToLocalization 𝔭 (katoEulerFactor a_q χ_x(ρ_q Φ) (p q))`,
  `a_q = ellTraceOfFrob (ecurveZ ℓ) (p q)` (tex (K9));
* `katoK16Ell_hactive`: at active places `det (C.φ q)` is a unit (it is `1`);
* `katoK16Ell_hinactive`: at good inactive places `det (C.φ q) = katoK16EllE ℓ fam x 𝔭 q`;
* `katoK16Ell_hE0`: `katoK16EllE ℓ fam x 𝔭 q ≠ 0` there; `katoK16ConeData_det_ne_zero` covers the old
  bad places.

The only hypotheses are Milne's constrained nodes `MilneEC2Prop81C (Ecurve ℓ) (ellBadSet ℓ)` and
`MilneEC2Prop83C (ecurveZ ℓ) (ellBadSet ℓ)` (side conditions `two_mem_ellBadSet`,
`ecurve_Δ_unit_outside`), with `ℓ ≠ 0` as `[NeZero ℓ]`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open IsLocalRing NumberField Polynomial
open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.ProcyclicCohomology ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.TwistedCoefficients
  ZInQ.Contrib.K16Finiteness ZInQ.Contrib.K16LocalCone ZInQ.Contrib.TwoAdicCohomology
  ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.CloudB3RC53

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

section Ell

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra
  katoGapAΩAlgebra katoGapAΩ_isScalarTower katoGapAΩ'FracAlgebra katoGapAΩ'StrictAlgebra
  katoGapAΩ'_isScalarTowerFrac katoGapAΩ'_isScalarTowerStrict katoGapAΩ_isSeparableHensel
  katoK16ConcΩField katoK16ConcΩ'Field katoK16ConcΩResAlgebra katoK16ConcΩ'FracStrictAlgebra
  katoK16ConcΩ_isSepClosure katoK16ConcΩ'_isSepClosure katoK16ConcΩ_isSepClosed
  katoK16ConcΩ'_isSepClosed k16Place_compactSpace k16Place_t2Space k16Place_totallyDisconnectedSpace

/-- **The separable-closure cone is the generic one at the separable closures** (`rfl`). -/
theorem katoK16ConeDataConc_eq_gen {M : ℕ} [NeZero M] (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (χ : Gal(Qb/ℚ) →* ℤˣ) (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ))) (R : Type) [CommRing R] [IsDomain R]
    [Algebra cycIwasawaRing R] [Module.Flat cycIwasawaRing R]
    (hR : Function.Injective (algebraMap cycIwasawaRing R)) (h2 : IsUnit (2 : R)) :
    katoK16ConeDataConc (M := M) E χ hχ R hR h2 =
      katoK16ConeDataConcGen (M := M) (katoGapAΩ ℚ) (katoGapAΩ' ℚ) E χ hχ R hR h2 :=
  rfl

variable {N₀ : ℕ} (ℓ : ℕ) [NeZero ℓ] (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2)

/-- `M = 3ℓF ≠ 0`. -/
theorem katoK16EllM_neZero : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero (NeZero.ne ℓ) fam⟩

attribute [local instance] katoK16EllM_neZero

/-- `E_ℓ` is elliptic. -/
theorem katoK16Ell_isElliptic : (Ecurve ℓ).IsElliptic := ecurve_isElliptic_of_ne_zero (NeZero.ne ℓ)

attribute [local instance] katoK16Ell_isElliptic

/-- **The place type** of the deleted odd place `q`: `ellPlaceType ℓ fam x (#κ(q))`. -/
def katoK16EllType (q : oddClosedSupport ℚ (ellFamilyM ℓ fam)) : OddPrimeType :=
  ellPlaceType ℓ fam x (Nat.card (ResidueField (katoOddPlaceLocalRing ℚ q)))

/-- **The Euler factor** at `q` in `A_𝔭` (tex (K9)):
`cycToLocalization 𝔭 (E_q(χ_x))`, `a_q = ellTraceOfFrob (ecurveZ ℓ) q`, `c = χ_x(ρ_q Φ)`. -/
def katoK16EllE (𝔭 : Ideal lamHalf) [𝔭.IsPrime] (q : oddClosedSupport ℚ (ellFamilyM ℓ fam)) :
    Localization.AtPrime 𝔭 :=
  cycToLocalization 𝔭
    (katoEulerFactor (ellTraceOfFrob (ecurveZ ℓ) (Nat.card (ResidueField (katoOddPlaceLocalRing ℚ q))))
      (concχq (familyChar Qb fam x) (katoK16ConcEmb q)
        (k16PlaceFrobLift ℚ q (katoGapAΩ ℚ q) (katoGapAΩ' ℚ q)))
      (Nat.card (ResidueField (katoOddPlaceLocalRing ℚ q)))
      (k16Place_q_odd ℚ q (katoGapAΩ ℚ q) (katoGapAΩ' ℚ q)))

variable (hM81C : MilneEC2Prop81C (Ecurve ℓ) (ellBadSet ℓ))
  (hM83C : MilneEC2Prop83C (ecurveZ ℓ) (ellBadSet ℓ)) (𝔭 : Ideal lamHalf) [𝔭.IsPrime]

theorem katoK16Ell_hΔW : ∀ p : ℕ, p.Prime → p ∉ ellBadSet ℓ →
    padicValRat p ((ecurveZ ℓ).map (Int.castRingHom ℚ)).Δ = 0 := by
  rw [ecurveZ_map]
  exact ecurve_Δ_unit_outside (NeZero.ne ℓ)

include hM81C hM83C in
/-- **`hactive`**: at the active places (`q` good, `q ∣ h_x`), `det (C.φ q)` is a unit (`= 1`). -/
theorem katoK16Ell_hactive :
    ∀ q : (katoK16EllConeData ℓ (NeZero.ne ℓ) fam x 𝔭).ι, katoK16EllType ℓ fam x q = .activeGood →
      IsUnit (LinearMap.det ((katoK16EllConeData ℓ (NeZero.ne ℓ) fam x 𝔭).φ q)) := by
  intro q hq
  obtain ⟨hg, hd⟩ := (ellPlaceType_activeGood_iff ℓ fam x _).mp hq
  let _ := (k16RSide 𝔭).alg
  have := (k16RSide 𝔭).isDomain
  have := (k16RSide 𝔭).flat
  have h1 : LinearMap.det ((katoK16EllConeData ℓ (NeZero.ne ℓ) fam x 𝔭).φ q) = 1 :=
    katoK16ConcMilneC_det_active (Ω := katoGapAΩ ℚ) (Ω' := katoGapAΩ' ℚ) (Ecurve ℓ) (ecurveZ ℓ)
      (ecurveZ_map ℓ) (ellBadSet ℓ) (two_mem_ellBadSet ℓ) (ecurve_Δ_unit_outside (NeZero.ne ℓ))
      (katoK16Ell_hΔW ℓ) hM81C hM83C (familySqrt Qb fam x) (familySqrt_sq Qb fam x)
      (familySqrt_ne_zero Qb fam x) (fam.sqfree x) (Localization.AtPrime 𝔭) (k16RSide 𝔭).hR
      (k16RSide 𝔭).h2 q (not_mem_ellBadSet_of_good hg) hd
  rw [h1]
  exact isUnit_one

include hM81C hM83C in
/-- **`hinactive`**: at the good inactive places (`q` good, `q ∤ h_x`),
`det (C.φ q) = katoK16EllE ℓ fam x 𝔭 q`. -/
theorem katoK16Ell_hinactive :
    ∀ q : (katoK16EllConeData ℓ (NeZero.ne ℓ) fam x 𝔭).ι, katoK16EllType ℓ fam x q = .inactiveGood →
      LinearMap.det ((katoK16EllConeData ℓ (NeZero.ne ℓ) fam x 𝔭).φ q) =
        katoK16EllE ℓ fam x 𝔭 q := by
  intro q hq
  obtain ⟨hg, hnd⟩ := (ellPlaceType_inactiveGood_iff ℓ fam x _).mp hq
  let _ := (k16RSide 𝔭).alg
  have := (k16RSide 𝔭).isDomain
  have := (k16RSide 𝔭).flat
  exact katoK16ConcMilneC_det_inactive (Ω := katoGapAΩ ℚ) (Ω' := katoGapAΩ' ℚ) (Ecurve ℓ)
    (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ) (two_mem_ellBadSet ℓ)
    (ecurve_Δ_unit_outside (NeZero.ne ℓ)) (katoK16Ell_hΔW ℓ) hM81C hM83C (familySqrt Qb fam x)
    (familySqrt_sq Qb fam x) (familySqrt_ne_zero Qb fam x) (fam.sqfree x) (Localization.AtPrime 𝔭)
    (k16RSide 𝔭).hR (k16RSide 𝔭).h2 q (not_mem_ellBadSet_of_good hg) hnd

include hM81C hM83C in
/-- **`hE0`**: `katoK16EllE ℓ fam x 𝔭 q ≠ 0` at the good inactive places. -/
theorem katoK16Ell_hE0 :
    ∀ q : (katoK16EllConeData ℓ (NeZero.ne ℓ) fam x 𝔭).ι, katoK16EllType ℓ fam x q = .inactiveGood →
      katoK16EllE ℓ fam x 𝔭 q ≠ 0 := by
  intro q hq
  rw [← katoK16Ell_hinactive ℓ fam x hM81C hM83C 𝔭 q hq]
  exact katoK16ConeData_det_ne_zero _ q

/-- **Old bad places**: `det (C.φ q) ≠ 0` (every place). -/
theorem katoK16Ell_det_ne_zero :
    ∀ q : (katoK16EllConeData ℓ (NeZero.ne ℓ) fam x 𝔭).ι,
      LinearMap.det ((katoK16EllConeData ℓ (NeZero.ne ℓ) fam x 𝔭).φ q) ≠ 0 :=
  katoK16ConeData_det_ne_zero _

end Ell

end ZInQ.Manuscript.RC.KatoSupport
