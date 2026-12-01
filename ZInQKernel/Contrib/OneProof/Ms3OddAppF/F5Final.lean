import ZInQKernel.Contrib.OneProof.Ms2Final.W4OddSide
import ZInQKernel.Contrib.OneProof.Ms3OddAppF.F5

/-!
# The fields `C` and `hF5` of `W4OAppF` (lane T8-B)

Manuscript `diophantine_zq.tex`, Proposition `ex:app-odd-minimum`, proof (tex 10171–10188):
(F.4) from (3.5), (3.4) and (F.3); (F.5) from (F.4) and (O.8), on the intrinsic odd filter
`positivePrepared (avoidSet ℓ h) ∧ stageTest` of the canonical label data at the final datum.

* `f5_hlevel`, `f5_hstar` (PROVED): the unit support `avoidSet ℓ h` contains the primes of `2N`
  and of `h_* = h`;
* **`f5_hF5`** (definition, PROVED content): the constant `C = C_gen/2` (`C_det = 0`, `C_per = 0`)
  and (F.5) at every index of the intrinsic odd filter, from (F.3) and (3.5) on the intrinsic
  filter (`F3At`, `Eq35At` at `intrinsicData W (avoidSet ℓ h)`);
* `f5_hF5_of_aux` (definition, PROVED content): the same with (F.3) supplied by lane RC13's rough
  companion (`f3_intrinsic`), from the partitionable auxiliary factor at `avoidSet ℓ h`, the even
  upper bound (3.3b) and Hoffstein–Luo, and (3.5) in the form `Eq35Target`;
* `w4oAppF_of_f5` (definition): `W4OAppF` from `f5_hF5` and the two remaining fields `hx`, `hdata`.

Everything else used (the native-index bound, the torsion clause, the odd sign, the multiplier
clause, (3.4), the prepared bridge, the normalization of `L_*`) is proved in the repository.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3OddAppF

open scoped WeierstrassCurve
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.ThetaBound
open ZInQ.Manuscript.RC.Stages
open ZInQ.Manuscript.RC.MsOddModel (OddFilterCoeff ConstituentPackage)
open ZInQ.Manuscript.RC.Ms2OddSide (ExtraDepthAbove UnitSieveAt)
open ZInQ.Contrib.OneProof.MsFinalGlue (ThetaSetup dataM pinLstar oddStagedWithChoices
  canonCoordInputsK)
open ZInQ.Contrib.OneProof.Ms2Final
open Filter

/-! ## The unit support -/

/-- **The primes of `2N` lie in `avoidSet ℓ h`** (PROVED). -/
theorem f5_hlevel {ℓ : ℕ} (h : ℤ) (hN : CST.newformLevel (Ecurve ℓ) ≠ 0) :
    ∀ p : ℕ, p.Prime → p ∣ 2 * CST.newformLevel (Ecurve ℓ) → p ∈ avoidSet ℓ h := by
  intro p hp hd
  unfold avoidSet
  rcases hp.dvd_mul.mp hd with h1 | h1
  · exact Finset.mem_union_left _ (Finset.mem_union_left _
      (AddressLeaf.mem_S0_of_dvd_six hp (dvd_trans h1 (by norm_num))))
  · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp, h1, hN⟩)

/-- **The primes of `h` lie in `avoidSet ℓ h`** (PROVED). -/
theorem f5_hstar (ℓ : ℕ) (h : ℤ) : h.natAbs.primeFactors ⊆ avoidSet ℓ h := by
  intro p hp
  unfold avoidSet
  exact Finset.mem_union_left _ (Finset.mem_union_right _ hp)

/-! ## The canonical final datum -/

section Canonical

variable {P : Prints} {hM : PrintsAnalytic.ModularNewform}
  {shim : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms}
  {car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors}
  {fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ}
  {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {C₀ : ∀ ℓ : ℕ, Even.CentralNormalization (Ecurve ℓ)}
  {T : ℕ → ℤ → Finset ℕ} {Θ : ∀ ℓ : ℕ, ∀ h : ℤ, ThetaSetup ((dataM D₀ C₀ T ℓ h).withHstar h)}

/-- **The fields `C` and `hF5` of `W4OAppF`** (definition; its content is PROVED): at the
canonical final datum `W` and the canonical label data, the constant `C = C_gen/2` with
`C_gen = 2A + C_R + C_E − v₂L_*(h_*) + 2` (tex 10175–10176 with `C_per = 0`; `C_det = 0` because
the native-index bound has constant `0` on `λ`), and (F.5) at every index of the intrinsic odd
filter (tex 10180–10188). Inputs: (F.3) and (3.5) on the intrinsic filter. -/
def f5_hF5 (hK : KSpec (kSelection C₀ T))
    (X : ∀ ℓ : ℕ, ∀ hadm : Adm ℓ, SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      Odd2Leaves P hM hadm.1 (Θ ℓ h))
    (hB : ∀ (ℓ : ℕ) (_ : Adm ℓ) (_ : SelmerCorankOne (Ecurve ℓ)) (h : ℤ) (_ : IsGenusPartner ℓ h),
      supportOfK (kSelection C₀ T) ℓ h ⊆ (Θ ℓ h).s.B)
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ}
    (hG : IsGenusPartner ℓ h) {δ : ℤ}
    (hodd : ¬ ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h
      δ).OddEmptyUnit) (hℓ : 0 < ℓ)
    (c : CompanionLeaf
      ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ))
    {A : ℕ} {CE CR : ℤ}
    (h33 : F3At (intrinsicData ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ
      h).withChoices h δ) (avoidSet ℓ h)) A CE)
    (h35 : Eq35At (intrinsicData ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ
      h).withChoices h δ) (avoidSet ℓ h)) A CR) :
    { C : ℚ // ∀ j (n : ℤ), (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h)
      (Θ ℓ h).rep) C₀) hK hℓ c hodd
        (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG))
        (odd2_odd_B P hM shim car fal D₀ C₀ T Θ X hB ℓ hadm hSel h hG)).labelData.oddAdmissible
      j n →
    ZInQ.Contrib.CloudB3RC53.AppGEndpoints.QLe
      (min (((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).Mθ j : ℚ)
        (ZInQ.Contrib.CloudB3RC53.AppGEndpoints.omega n - C))
      (ZInQ.Manuscript.RC.vZ (((dataM (fun ℓ h => withTheta (D₀ ℓ h)
          (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).aθ j n)) } :=
  have hRN : Nonvanishing.FromRC8.RootNumberExists := fun _ hA =>
    PrintsAnalytic.exists_rootNumber hM ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved hA
  ⟨f5Const ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ) A CR CE,
    f5_bound _ (MsFinalGlue.setupWithChoices
        (W := MsFinalGlue.dataMθ D₀ C₀ T Θ ℓ h) δ (rethetaSetup (Θ ℓ h).s (Θ ℓ h).rep))
      (StageKummer.level ℓ) P (ZInQ.Contrib.CloudB3RC53.Hasse.artinFactorization_unconditional hM)
      hRN (OddStagedLeaf.bfhTwistSign_of_fields P shim car fal) hℓ
      (rootNumberNode_proof P ℓ hadm hSel) (X ℓ hadm hSel h hG).hL (S0_subset_avoidSet ℓ h)
      (@f5_hlevel ℓ h (neZero_newformLevel P hadm.1).out) (f5_hstar ℓ h)
      (lstarTarget_of hℓ hRN (lstarNormalized_of_instance
        (MsFinalGlue.genusOddInstanceWithChoices (W := MsFinalGlue.dataMθ D₀ C₀ T Θ ℓ h) (h := h)
          δ (rethetaInstance (Θ ℓ h).I (Θ ℓ h).rep)))) h33 h35 _
      (fun _ _ hn => hn.1)⟩

/-- **The fields `C` and `hF5` with (F.3) from the rough companion** (definition; content PROVED):
as `f5_hF5`, with (F.3) on the intrinsic filter from lane RC13's rough companion
(`f3_intrinsic`): the partitionable auxiliary factor at `avoidSet ℓ h`, the even upper bound (3.3b)
and Hoffstein–Luo; (3.5) on the intrinsic filter in the form `Eq35Target`. -/
def f5_hF5_of_aux (hK : KSpec (kSelection C₀ T))
    (X : ∀ ℓ : ℕ, ∀ hadm : Adm ℓ, SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      Odd2Leaves P hM hadm.1 (Θ ℓ h))
    (hB : ∀ (ℓ : ℕ) (_ : Adm ℓ) (_ : SelmerCorankOne (Ecurve ℓ)) (h : ℤ) (_ : IsGenusPartner ℓ h),
      supportOfK (kSelection C₀ T) ℓ h ⊆ (Θ ℓ h).s.B)
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ}
    (hG : IsGenusPartner ℓ h) {δ : ℤ}
    (hodd : ¬ ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h
      δ).OddEmptyUnit) (hℓ : 0 < ℓ)
    (c : CompanionLeaf
      ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ))
    (hHL : Nonvanishing.HoffsteinLuo) {A₀ : ℕ} {C₁ : ℤ}
    (hAux : AuxFactor (intrinsicData ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ
      h).withChoices h δ) (avoidSet ℓ h)) A₀)
    (h33b : EvenUpper33b ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ
      h).withChoices h δ) C₁)
    (h35 : Eq35Target (intrinsicData ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ
      h).withChoices h δ) (avoidSet ℓ h))) :
    { C : ℚ // ∀ j (n : ℤ), (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h)
      (Θ ℓ h).rep) C₀) hK hℓ c hodd
        (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG))
        (odd2_odd_B P hM shim car fal D₀ C₀ T Θ X hB ℓ hadm hSel h hG)).labelData.oddAdmissible
      j n →
    ZInQ.Contrib.CloudB3RC53.AppGEndpoints.QLe
      (min (((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).Mθ j : ℚ)
        (ZInQ.Contrib.CloudB3RC53.AppGEndpoints.omega n - C))
      (ZInQ.Manuscript.RC.vZ (((dataM (fun ℓ h => withTheta (D₀ ℓ h)
          (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).aθ j n)) } :=
  have hRN : Nonvanishing.FromRC8.RootNumberExists := fun _ hA =>
    PrintsAnalytic.exists_rootNumber hM ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved hA
  have hF3 := f3_intrinsic P ZInQ.Contrib.CloudB3RC53.KummerCorankZero.kummerCorankZero_proof hHL
    (OddStagedLeaf.bfhTwistSign_of_fields P shim car fal) hRN hℓ
    (lstarTarget_of hℓ hRN (lstarNormalized_of_instance
      (MsFinalGlue.genusOddInstanceWithChoices (W := MsFinalGlue.dataMθ D₀ C₀ T Θ ℓ h) (h := h)
        δ (rethetaInstance (Θ ℓ h).I (Θ ℓ h).rep))))
    (fun p hp => avoidSet_prime p hp) (S0_subset_avoidSet ℓ h) hAux h33b
  f5_hF5 hK X hB hadm hSel hG hodd hℓ c (Classical.choose_spec (Classical.choose_spec hF3))
    (Classical.choose_spec (h35 (Classical.choose hF3)))

/-- **`W4OAppF` from `f5_hF5`** (definition): the fields `C` and `hF5` from (F.3) and (3.5) on the
intrinsic filter, and the remaining fields `hx` (the extra depths) and `hdata`. -/
def w4oAppF_of_f5 (hK : KSpec (kSelection C₀ T))
    (X : ∀ ℓ : ℕ, ∀ hadm : Adm ℓ, SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      Odd2Leaves P hM hadm.1 (Θ ℓ h))
    (hB : ∀ (ℓ : ℕ) (_ : Adm ℓ) (_ : SelmerCorankOne (Ecurve ℓ)) (h : ℤ) (_ : IsGenusPartner ℓ h),
      supportOfK (kSelection C₀ T) ℓ h ⊆ (Θ ℓ h).s.B)
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) {h : ℤ}
    (hG : IsGenusPartner ℓ h) {δ : ℤ}
    (hodd : ¬ ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h
      δ).OddEmptyUnit) (hℓ : 0 < ℓ)
    (c : CompanionLeaf
      ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ))
    {A : ℕ} {CE CR : ℤ}
    (h33 : F3At (intrinsicData ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ
      h).withChoices h δ) (avoidSet ℓ h)) A CE)
    (h35 : Eq35At (intrinsicData ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ
      h).withChoices h δ) (avoidSet ℓ h)) A CR)
    (hx : ExtraDepthAbove ((dataM (fun ℓ h => withTheta (D₀ ℓ h)
      (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).stages
    ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).Mθ
    (fun j n => ZInQ.Manuscript.RC.vZ (((dataM (fun ℓ h => withTheta (D₀ ℓ h)
        (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).aθ j n))
    ((dataM (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).admissible
    (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀) hK hℓ c hodd
        (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG))
        (odd2_odd_B P hM shim car fal D₀ C₀ T Θ X hB ℓ hadm hSel h hG)).labelData.oddAdmissible δ)
    (hdata : ∀ Wc : ℕ, ∀ᶠ θ in (((dataM (fun ℓ h => withTheta (D₀ ℓ h)
      (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).stages : Filter ℕ),
    @UnitSieveAt ℓ _ _ _ _ (neZero_newformLevel P hadm.1) (neZero_level P hadm.1)
        (isElliptic_EcurveZ hadm.1) (odd2_faithful (X ℓ hadm hSel h hG)) (avoidSet ℓ h) θ ∧
    OddFilterCoeff (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h)
        (Θ ℓ h).rep) C₀) hK hℓ c hodd
        (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG))
        (odd2_odd_B P hM shim car fal D₀ C₀ T Θ X hB ℓ hadm hSel h hG)).labelData
      (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG)).T θ ∧
    Nonempty (ConstituentPackage ((dataM (fun ℓ h => withTheta (D₀ ℓ h)
        (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ)
      (canonCoordInputsK (pinLstar (fun ℓ h => withTheta (D₀ ℓ h) (Θ ℓ h).rep) C₀) hK hℓ c hodd
        (oddStagedWithChoices δ (odd2_odd P hM shim car fal D₀ C₀ T Θ X ℓ hadm hSel h hG))
        (odd2_odd_B P hM shim car fal D₀ C₀ T Θ X hB ℓ hadm hSel h hG)).labelData Wc θ
      (odd2_stage (X ℓ hadm hSel h hG) θ))) :
    W4OAppF (shim := shim) (car := car) (fal := fal) hK X hB hadm hSel hG hodd hℓ c where
  C := (f5_hF5 (shim := shim) (car := car) (fal := fal) hK X hB hadm hSel hG hodd hℓ c h33 h35).1
  hF5 := (f5_hF5 (shim := shim) (car := car) (fal := fal) hK X hB hadm hSel hG hodd hℓ c h33
    h35).2
  hx := hx
  hdata := hdata

end Canonical

end ZInQ.Contrib.OneProof.Ms3OddAppF
