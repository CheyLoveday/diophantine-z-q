import ZInQKernel.Contrib.OneProof.Ms2Final.Final
import ZInQKernel.Contrib.OneProof.Ms3AddrEven.EvenData
import ZInQKernel.Contrib.OneProof.Ms3AddrEven.AddrObstruction

/-!
# Adapters to the inputs of the final theorem

The final theorem takes, at every final datum, one `PostLeavesMS2`. Its fields `even` and `addr`
are treated here.

* **`ms3_postEven`** (definition): the field `even` at the exact binders of `PostLeavesMS2`, from
  the two weight-`3/2` statements `BUForm`, `ThetaJForm` at the derived phase data (place, phase
  scalars, parity) of every genuine even source. `F`, `V`, `H`, `R`, `i` and `phase` are no longer
  inputs. Use: `{ p with even := ms3_postEven hK hℓ hodd companion J hJB A hkA hS hB hJ }`.
* **`ms3_postAddr_isEmpty`** (PROVED): at the exact binders of `PostLeavesMS2`, the type of the
  field `addr` is empty as soon as one address of one final family of the base data carries
  `uPrim = ∑ 2^{-n²} tⁿ`. So `addr` cannot be produced from the staged constructions for arbitrary
  base data; it is the manuscript's definition of the coordinates (tex 3877–3892, 4153) read as a
  condition on the base data.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3AddrEven

open NumberField IsDedekindDomain
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.CompanionUnit (Selection finalSupport)
open ZInQ.Manuscript.RC.Even (CentralNormalization)
open ZInQ.Manuscript.RC.EvenReading (GenuineEvenSource)

section Post

variable {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} (hK : KSpec kSel) {ℓ : ℕ} {h δ : ℤ}

/-- **The field `even` of `PostLeavesMS2` from the weight-`3/2` statements** (tex 9446–9554,
9606–9625, 9649–9654): at every genuine even source the place, the phase scalars, the coefficient
field, the parity and the order provenance are the derived ones (`w7cEvenInputs_of_forms`).
Kind: definition. -/
def ms3_postEven (hℓ : 0 < ℓ)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (J : OddStagedInstance ((canonDataK D kSel ℓ h).withChoices h δ))
    (hJB : supportOfK kSel ℓ h ⊆ J.B) {C₀ : CentralNormalization (Ecurve ℓ)}
    {Sold Tr : Finset ℕ} {hstar : ℤ} (A : Selection C₀ Sold Tr hstar)
    (hkA : ((canonDataK D kSel ℓ h).withChoices h δ).kfin = A.k)
    (hS : finalSupport ℓ Sold Tr hstar A.k ⊆ supportOfK kSel ℓ h)
    (hB : ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
      (G : GenuineEvenSource C₀ hk (canonCoordInputsK D hK hℓ companion hodd J hJB).T),
      Ms2Constituents.Even.BUForm (canonCoordInputsK D hK hℓ companion hodd J hJB).labelData G
        (sourcePlace G) (sourceScalars G)
        (even2_m₂_primeFactors (canonCoordInputsK D hK hℓ companion hodd J hJB))
        (even2_hlow (canonCoordInputsK D hK hℓ companion hodd J hJB) A hkA hS hk G))
    (hJ : ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
      (G : GenuineEvenSource C₀ hk (canonCoordInputsK D hK hℓ companion hodd J hJB).T),
      Ms2Constituents.Even.ThetaJForm (canonCoordInputsK D hK hℓ companion hodd J hJB).labelData
        G (sourcePlace G) (sourceScalars G) (sourceParity G)) :
    ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
      (G : GenuineEvenSource C₀ hk (canonCoordInputsK D hK hℓ companion hodd J hJB).T),
      W7cEvenInputs (canonCoordInputsK D hK hℓ companion hodd J hJB).labelData G
        (even2_m₂_primeFactors (canonCoordInputsK D hK hℓ companion hodd J hJB))
        (even2_hlow (canonCoordInputsK D hK hℓ companion hodd J hJB) A hkA hS hk G) :=
  fun hk G => w7cEvenInputs_of_forms _ G _ _ (hB hk G) (hJ hk G)

/-- **The field `addr` of `PostLeavesMS2` is empty for some base data** (tex 3877–3892, 4153): at
the exact binders of `PostLeavesMS2`, if one address of one final family carries
`uPrim = ∑ 2^{-n²} tⁿ`, no address data exist. PROVED. -/
theorem ms3_postAddr_isEmpty (hℓ : 0 < ℓ)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.S)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (serre : SerreThm3) (cmj : CMjInteger) (milne : MilneADT_I_2_8) (iwasawa : IwasawaGenerators)
    (frobTrace : FrobeniusTrace (Ecurve ℓ))
    (S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar
      ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin)))))
    (hS6 : ∀ v : HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar
      ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin))),
      ((6 * ℓ : ℕ) : 𝓞 ↥(quadField (sqrtQbar
        ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin))) ∈ v.asIdeal → v ∈ S)
    {Co Ce : ℤ} {F : Family}
    (hF : ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.FinalFamilyAt Co Ce F)
    (x : Addr F.b) (hx : (D ℓ h).uPrim F x = uWild) :
    letI := pkg2_elliptic hℓ
    letI := pkg2_full S hS6
    IsEmpty (W6hAddrData ((canonDataK D kSel ℓ h).withChoices h δ)
      (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ frobTrace milne
      iwasawa S) :=
  letI := pkg2_elliptic hℓ
  letI := pkg2_full S hS6
  isEmpty_w6hAddrData_of_uWild _ _ hS2N serre cmj hℓ frobTrace milne iwasawa S hF x hx

end Post

end ZInQ.Contrib.OneProof.Ms3AddrEven
