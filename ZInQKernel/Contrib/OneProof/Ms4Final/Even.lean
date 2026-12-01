import ZInQKernel.Contrib.OneProof.Ms3AddrEven.Adapters
import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Adapters

/-!
# The even inputs: derived phase data and the weight-`3/2` discharges

Manuscript `diophantine_zq.tex`, tex 9446–9554, 9606–9625, 9649–9660 (the even source, the forms
`B_U` and `Θ_J`), tex 10336–10366 (the half-integral blocks).

Two lanes treat the post-leaf fields `even` and `half`:

* the even-data lane (`Ms3AddrEven`): `ms3_postEven` gives `even` with the place, the phase
  scalars, the coefficient field, the parity `sourceParity` and the order provenance DERIVED, from
  `BUForm` and `ThetaJForm` at the derived data;
* the weight-`3/2` lane (`Ms3HalfWeight`): `buForm_of_thetaLaw` (`BUForm` at every place and phase
  scalars), `thetaJForm_of_leaves` (`ThetaJForm` at parity `0`), `eta_neg_one` (`η(−1) = −1`) and
  `w7cHalfBlocks_of_leaves` (`half`), from the two printed leaves `ThetaMultiplierLaw`,
  `ShimuraUnaryTheta`.

The parity of the even-data lane is `0` exactly when `η(−1) = −1` (tex 9606, "choose `i` with
`ηχ_{−4}^i` odd"), and `η(−1) = −1` is PROVED from the multiplier law (tex 10358: "`ψ/η = χ₋₁` and
`i = 0`"). So both statements are discharged at the derived data.

* `sourceParity_eq_zero` (PROVED);
* **`ms4_postEven`**, **`ms4_postHalf`** (definition, PROVED): the fields `even` and `half` at the
  binders of the post leaves, from the two printed leaves only.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms4Final

open NumberField IsDedekindDomain
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.CompanionUnit (Selection finalSupport)
open ZInQ.Manuscript.RC.Even (CentralNormalization)
open ZInQ.Manuscript.RC.EvenReading (GenuineEvenSource)
open ZInQ.Contrib.OneProof.Ms3HalfWeight (ThetaMultiplierLaw ShimuraUnaryTheta eta_neg_one
  buForm_of_thetaLaw thetaJForm_of_leaves w7cHalfBlocks_of_leaves)
open ZInQ.Contrib.OneProof.Ms3AddrEven (sourceParity sourcePlace sourceScalars ms3_postEven)

/-- **The derived parity of an even source is `0`** (tex 9606, 10358): `η(−1) = −1`
(`eta_neg_one`, from the multiplier law). PROVED. -/
theorem sourceParity_eq_zero (hθ : ThetaMultiplierLaw) {ℓ : ℕ}
    {C : CentralNormalization (Ecurve ℓ)} {k : ℤ} {hk : k < 0} {S : Finset ℕ}
    (G : GenuineEvenSource C hk S) : sourceParity G = 0 := by
  unfold sourceParity
  simp [eta_neg_one hθ G]

section Post

variable {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} (hK : KSpec kSel) {ℓ : ℕ} {h δ : ℤ}

/-- **The post-leaf field `even`** at its binders, from the two printed leaves: the even-data
lane's `ms3_postEven` with `BUForm` from `buForm_of_thetaLaw` and `ThetaJForm` at the derived
parity from `thetaJForm_of_leaves` (`sourceParity_eq_zero`). Kind: definition. -/
def ms4_postEven (hθ : ThetaMultiplierLaw) (hU : ShimuraUnaryTheta) (hℓ : 0 < ℓ)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (J : OddStagedInstance ((canonDataK D kSel ℓ h).withChoices h δ))
    (hJB : supportOfK kSel ℓ h ⊆ J.B) {C₀ : CentralNormalization (Ecurve ℓ)}
    {Sold Tr : Finset ℕ} {hstar : ℤ} (A : Selection C₀ Sold Tr hstar)
    (hkA : ((canonDataK D kSel ℓ h).withChoices h δ).kfin = A.k)
    (hS : finalSupport ℓ Sold Tr hstar A.k ⊆ supportOfK kSel ℓ h) :
    ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
      (G : GenuineEvenSource C₀ hk (canonCoordInputsK D hK hℓ companion hodd J hJB).T),
      W7cEvenInputs (canonCoordInputsK D hK hℓ companion hodd J hJB).labelData G
        (even2_m₂_primeFactors (canonCoordInputsK D hK hℓ companion hodd J hJB))
        (even2_hlow (canonCoordInputsK D hK hℓ companion hodd J hJB) A hkA hS hk G) :=
  ms3_postEven hK hℓ hodd companion J hJB A hkA hS
    (fun hk G => buForm_of_thetaLaw _ G _ _ _
      (even2_hlow (canonCoordInputsK D hK hℓ companion hodd J hJB) A hkA hS hk G) hθ)
    (fun _ G => by
      rw [sourceParity_eq_zero hθ G]
      exact thetaJForm_of_leaves _ G _ _
        (even2_m₂_primeFactors (canonCoordInputsK D hK hℓ companion hodd J hJB)) hθ hU)

/-- **The post-leaf field `half`** at its binders, from the two printed leaves
(`w7cHalfBlocks_of_leaves`). PROVED. -/
theorem ms4_postHalf (hθ : ThetaMultiplierLaw) (hU : ShimuraUnaryTheta) (hℓ : 0 < ℓ)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (J : OddStagedInstance ((canonDataK D kSel ℓ h).withChoices h δ))
    (hJB : supportOfK kSel ℓ h ⊆ J.B) {C₀ : CentralNormalization (Ecurve ℓ)} :
    ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
      (G : GenuineEvenSource C₀ hk (canonCoordInputsK D hK hℓ companion hodd J hJB).T),
      W7cHalfBlocks (canonCoordInputsK D hK hℓ companion hodd J hJB).labelData G :=
  fun _ G => w7cHalfBlocks_of_leaves hθ hU _ G
    (even2_m₂_primeFactors (canonCoordInputsK D hK hℓ companion hodd J hJB))

end Post

end ZInQ.Contrib.OneProof.Ms4Final
