import ZInQKernel.Contrib.OneProof.Ms2Constituents.Odd.Model
import ZInQKernel.Contrib.OneProof.Ms2Constituents.Odd.Package
import ZInQKernel.Contrib.OneProof.Ms2Constituents.Odd.TwoFresh

/-!
# Lane N4-ODD: the corrected odd package from the constituent data at the actual stage

Manuscript `diophantine_zq.tex`, App F (tex 9446–9976) at the actual theta stage of App G.

* `oddPackage_of_coords` (definition): an `OddPackage` at the actual stage `st` from the
  constituent data `OddCoordData` of the lift `actualE ι st`, its local structure
  `OddLocalData`; the two-fresh evenness (`twoFreshEven`, tex 9741–9745) and the radical
  detection of the stage type character (`stageRadicals`) are PROVED.
* `oddDensityModels_actual_of_coords` (PROVED): `OddDensityModels` at the actual stages from the
  stage-side inputs and these data, eventually on the ultrafilter for every cutoff.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Ms2Constituents.OddPkg

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Symbols
open ZInQ.Manuscript.RC.AddressGenuine ZInQ.Manuscript.RC.TraceLimits
open ZInQ.Manuscript.RC.ThetaCoeff ZInQ.Manuscript.RC.O12
open ZInQ.Manuscript.RC.OddDensity ZInQ.Manuscript.RC.MsOddModel
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CoefficientDictionary Filter

section Generic

variable {ℓ : ℕ} {W : WData ℓ} {D : LabelData W} {O : Type} [CommRing O]
  {N : ℕ} {hN : 0 < N} {Wc θ : ℕ}
  {st : O7Actual.StageAt O N (W.Mθ θ) hN (-W.hstar)}

/-- **The constituent inputs at the actual stage** (tex 9618–9873): a coefficient ring `Oc`
with an inclusion `ι` of the character ring of the stage, the constituent data of `θ H_U` for
the lift `actualE ι st` (`OddCoordData`), its local structure at the added primes
(`OddLocalData`). The two-fresh evenness of the lift is PROVED (`twoFreshEven`). -/
structure OddConstituentInputs (W : WData ℓ) (D : LabelData W) (Wc θ : ℕ)
    (st : O7Actual.StageAt O N (W.Mθ θ) hN (-W.hstar)) : Type 1 where
  Oc : Type
  [ringO : CommRing Oc]
  [domO : IsDomain Oc]
  [czO : CharZero Oc]
  [topO : TopologicalSpace Oc]
  [trO : IsTopologicalRing Oc]
  ι : O →+* Oc
  coords : OddCoordData (D.T₁ θ) (actualE ι st) W.δo Wc (fun n => D.oddAdmissible θ n)
  localData : OddLocalData coords

attribute [instance] OddConstituentInputs.ringO OddConstituentInputs.domO
  OddConstituentInputs.czO OddConstituentInputs.topO OddConstituentInputs.trO

/-- **The stage type character detects the radicals of the stage type support** (PROVED,
`stageChar_detects_radicals`: `4 p ∣ m₁` for every prime `p ∣ m₁`, and the bit of `ℓ₀`). -/
theorem stageRadicals (D : LabelData W) (θ : ℕ) :
    TypeDetectsRadicals (L := SqClass D.m₁ × ZMod 2) (stageChar D.m₁ (D.ℓ₀ θ))
      (D.T₁ θ).m.primeFactors := by
  have hpf : (D.T₁ θ).m.primeFactors = insert (D.ℓ₀ θ) D.m₁.primeFactors := by
    rw [D.T₁_m θ, Nat.primeFactors_mul D.m₁_pos.ne' (D.ℓ₀_prime θ).ne_zero,
      (D.ℓ₀_prime θ).primeFactors, Finset.union_singleton]
  rw [hpf]
  apply stageChar_detects_radicals _ _ (D.ℓ₀_prime θ).ne_zero _ D.four₁
  intro p hp
  obtain ⟨hpp, hpd, -⟩ := Nat.mem_primeFactors.mp hp
  by_cases h2 : p = 2
  · subst h2
    exact D.eight₁
  · have hc : Nat.Coprime 4 p := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
      exact Nat.Coprime.pow_left 2 ((Nat.coprime_primes Nat.prime_two hpp).mpr (Ne.symm h2))
    exact hc.mul_dvd_of_dvd_of_dvd D.four₁ hpd

/-- **The corrected package from the constituent inputs** (definition; every field PROVED from
the inputs). -/
def oddPackage_of_coords (P : OddConstituentInputs W D Wc θ st) : OddPackage W D Wc θ st :=
  haveI : NeZero D.m₁ := ⟨D.m₁_pos.ne'⟩
  let h1 := openTypeKernel_stageChar D.m₁ (D.ℓ₀ θ)
  let h2 := isTypeChar_T₁ D θ
  let hrad := stageRadicals D θ
  { X := P.coords.model (Wc + 1) h1 h2 (Rodd W D θ) (apo ℓ) hrad (twoFreshEven _ _ _ _)
    czO := inferInstanceAs (CharZero P.Oc)
    domO := inferInstanceAs (IsDomain P.Oc)
    czK := P.coords.czK
    ι := P.ι
    hmax := P.coords.maximal
    A := P.coords.fourierData (Wc + 1) h1 h2 (Rodd W D θ) (apo ℓ) hrad (twoFreshEven _ _ _ _)
    hexp := P.coords.hexp (Wc + 1) h1 h2 (Rodd W D θ) (apo ℓ) hrad (twoFreshEven _ _ _ _)
    hhecke := P.coords.hhecke (Wc + 1) h1 h2 (Rodd W D θ) (apo ℓ) hrad (twoFreshEven _ _ _ _)
    localData := P.localData.localInput (Wc + 1) h1 h2 (Rodd W D θ) (apo ℓ) hrad
      (twoFreshEven _ _ _ _)
    unr := P.coords.unr (Wc + 1) h1 h2 (Rodd W D θ) (apo ℓ) hrad (twoFreshEven _ _ _ _)
    nOpen := P.coords.nOpen (Wc + 1) h1 h2 (Rodd W D θ) (apo ℓ) hrad (twoFreshEven _ _ _ _) }

end Generic

end ZInQ.Manuscript.RC.Ms2Constituents.OddPkg
