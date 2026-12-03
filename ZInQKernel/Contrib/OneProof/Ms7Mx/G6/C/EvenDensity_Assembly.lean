import ZInQKernel.Contrib.OneProof.EvenDensity.Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.EvenDensity_Symbol
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_KSplitOldUnit_Comparison

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.EvenDensity.Assembly` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.EvenBudget.SourceAtPlaceNC.instField

noncomputable section
namespace ZInQ.Manuscript.RC.EvenDensity

open ZInQ.Manuscript AddressGenuine EvenReading EvenPlace KSplit KSplitSeed Wiring O12
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Odd TraceLimits KSplitOldUnit
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
open NumberField
variable {ℓ : ℕ} {W : WData ℓ} {L : CentralNormalizationNC (Ecurve ℓ)}
variable {hk : W.kfin < 0} {S : Finset ℕ}
variable {F : IntermediateField ℚ ℂ} [NumberField F]
section Package

variable (D : LabelData W) (G : GenuineEvenSourceNC L hk S) (V : Place F)
  (H : PhaseScalarsAtNC G.P V) (hS : D.m₂.primeFactors = S)
  (hlow : ∀ n, S0Filter S 1 n → G.r n ≠ 0 → (omegaN n : ℤ) ≤ padicValRat 2 (G.r n))
/-- The source hypotheses of the transported source in a coefficient ring receiving the
valuation ring (PROVED). -/
theorem mappedHypNC {O : Type*} [CommRing O] (ι : V.complexIntegers →+* O) (t : ℕ) :
    SourceHyp t 0 (fun n => ι (etaLiftNC G H n)) D.T₂.Good (S0Filter S 1) (apk W)
      (fun n => ι (transportedLiftNC D G H hS hlow n)) :=
  sourceHyp_map ι (transported_sourceHypNC D G H hS hlow t)

/-- **The package of the constituent model on `F_U = θ H_U` at one budget** (the inputs of
App F that the tree does not construct; kinds in the module docstring). -/
structure EvenModelPackageNC (B : ℕ) where
  /-- the constituent data with finite fields -/
  core : ConstituentCore D.T₂ B (typChar D.m₂)
  charZero : CharZero core.K
  /-- the residue field of the coefficient ring -/
  maximal : core.m.IsMaximal
  /-- the coefficient place on the phases and character values -/
  ι : V.complexIntegers →+* core.O
  /-- the positive Fourier coordinates and the coefficient-one reading -/
  A : FourierData (core.toModel (RevGen S G.r) (apk W) (evenRadicals D))
  /-- the good Hecke formula on the forms -/
  hecke : A.FormwiseHecke
  /-- the parity of the unary correction -/
  i : Fin 2
  /-- the forms are `θ H_U` for the divided transported source -/
  forms : ∀ U : Finset ℕ, (∀ p ∈ U, D.T₂.Good p) → U.card + 1 ≤ B → ∀ n, n ≠ 0 →
    A.coeff n ((core.toModel (RevGen S G.r) (apk W) (evenRadicals D)).F U) =
      ThetaCoeff.timesTheta
        (evenHOf (mappedHypNC D G V H hS hlow ι) i U) n
  /-- the local structure at the added primes -/
  localData : LocalInput A

variable {D G V H hS hlow}
namespace EvenModelPackageNC

variable {B : ℕ} (P : EvenModelPackageNC D G V H hS hlow B)
/-- The constituent model of the package. -/
abbrev model : GaloisConstituentModel D.T₂ (RevGen S G.r) (apk W) B (typChar D.m₂) :=
  P.core.toModel (RevGen S G.r) (apk W) (evenRadicals D)

/-- **Both ELLIOT inputs of the package's model** (PROVED: theta data of the transported source,
`inputs_of_exactSource`). -/
theorem inputs (hG : PhaseOriginNC G.P) : P.model.Inputs := by
  let _ : CharZero P.model.K := P.charZero
  refine inputs_of_exactSource P.A (mappedHypNC D G V H hS hlow P.ι) P.i P.maximal ?_ P.hecke
    P.forms ?_ P.localData (evenTypeChar D)
  · intro p hp
    obtain ⟨t, ht⟩ := transported_eta_phaseNC D G H hS hG hp
    have h := congrArg P.ι ht
    rw [map_pow, map_one] at h
    exact ⟨t, h⟩
  · intro U q hU hq hqU _ b hb
    exact transported_symbolNC D G H hS hlow P.A.integral_inclusion P.maximal P.core.two_mem P.ι
      hU hq hqU b hb

end EvenModelPackageNC

/-- **`EvenDensityModels` from a package at every budget** (PROVED). Inputs: the label support
`D.m₂.primeFactors = S`, the lower bound `hlow`, the order provenance of the App E witness
`hG`, a place `V` above two carrying the phases (`H`), and `EvenModelPackageNC` at every `B`. -/
theorem evenDensityModels_of_packagesNC (hG : PhaseOriginNC G.P)
    (P : ∀ B, EvenModelPackageNC D G V H hS hlow B) : EvenDensityModels W D (RevGen S G.r) :=
  evenDensityModels_of_constituent_fieldsNC D G fun B =>
    ⟨(P B).model, (P B).inputs hG,
      (P B).core.toModel_fields (RevGen S G.r) (apk W) (evenRadicals D)⟩

end Package

end ZInQ.Manuscript.RC.EvenDensity
