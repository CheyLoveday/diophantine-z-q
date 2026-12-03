import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_CMScope_Selector
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_RC_Gz34Instance_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_RC_Wiring_OddModels

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_CMScope_Selector` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stageEllipticNC
attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stagePrimeNC

attribute [local instance] ZInQ.Manuscript.RC.EvenAuxFaithful.ScopedSourceNC.nf
attribute [local instance] ZInQ.Manuscript.RC.EvenBudget.SourceAtPlaceNC.instField
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.algO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.czK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.instK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.instO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.smulO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.t2K
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.topK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.topO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.trK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.trO
attribute [local instance] ZInQ.Manuscript.RC.Ms2Constituents.KSplit.HalfIntegralBlocksNC.neN
attribute [local instance] ZInQ.Manuscript.RC.Ms2Constituents.KSplit.HalfIntegralBlocksNC.neN₁
attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.alg
attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.ring
attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
open scoped NumberField WeierstrassCurve Classical
open NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages ZInQ.Manuscript.RC.Visibility
namespace ZInQ.Manuscript.RC.CMScope

open Gz34Instance PreparedParam
/-- The existing inputs of the genus assembly that do not depend on either
index function, together with the inputs of the fixed-scale parametrization.
The CM field proof is shared with the Heegner anchor. -/
structure ParamInputsNBNC {ℓ : ℕ} (W₀ : WData ℓ) where
  P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB
  hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ
  f : CuspForm (CongruenceSubgroup.Gamma0 (newformLevel (Ecurve ℓ)) :
    Subgroup (GL (Fin 2) ℝ)) 2
  hf : ∀ n : ℕ, 0 < n → (UpperHalfPlane.qExpansion 1 f).coeff n = ((Ecurve ℓ).LFunction n : ℂ)
  Lat : PeriodPair
  hLat : IsLatticeOf (Ecurve ℓ) Lat
  hNC : IsNonCMLattice Lat
  κ : ℂ
  hκ : IsParamScale (newformLevel (Ecurve ℓ)) f Lat κ
  hr : ∃ c : ℚ, (c : ℂ) = κ
  hCMField : letI : NeZero (newformLevel (Ecurve ℓ)) := ⟨(curve_formNB P hℓ).1.ne'⟩
    CMFieldOfDefinitionScoped (X0Branch.model (newformLevel (Ecurve ℓ)))
  N : Even.CentralNormalizationNC (Ecurve ℓ)
  hN : N.Lstar = W₀.Lstar
  hElkikMD : ∃ q : ℚ, q ≠ 0 ∧ (q : ℂ) = Lstar (Ecurve ℓ) Lat W₀.hstar
  hpartner : IsGenusPartner ℓ W₀.hstar
  hlevel0 : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ S0 ℓ
  hS : SupportSpec W₀
  hprepared : PreparedSpec W₀
  hstarS : ∀ p ∈ W₀.hstar.natAbs.primeFactors, p ∈ W₀.S
  hpreparedLoc : ∀ h, W₀.prepared h →
    ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → SquareAt p h
  hk0 : W₀.kfin < 0
  hksq : Squarefree W₀.kfin
  hk4 : W₀.kfin % 4 = 1
  hk2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → UnitSquareAt p W₀.kfin
  hkcop : IsCoprime W₀.kfin W₀.hstar

abbrev genusValuesNBNC {ℓ : ℕ} {W₀ : WData ℓ} (a : ParamInputsNBNC W₀) :=
  genus_valuesNB (W := W₀) a.P a.hℓ a.hf a.hLat a.hκ a.hr a.hCMField a.hpartner a.hlevel0

abbrev ringValuesNBNC {ℓ : ℕ} {W₀ : WData ℓ} (a : ParamInputsNBNC W₀) :=
  ring_valuesNB (s := W₀.hstar) a.P a.hℓ a.hf a.hLat a.hκ a.hr a.hCMField

/-- Keep the interface data and define its two index functions from the
separate conductor-one and companion selectors. -/
def withParamIndicesNBNC {ℓ : ℕ} {W₀ : WData ℓ} (a : ParamInputsNBNC W₀) : WData ℓ :=
  { W₀ with
    jgen := jgenOf (Ecurve ℓ) a.f a.Lat a.κ W₀.hstar
      (selectGenus (curve_formNB a.P a.hℓ).1 (genusPartner_of_support a.hpartner a.hlevel0)
        (genusValuesNBNC a))
    jrc := jrcOf (Ecurve ℓ) a.f a.Lat a.κ (selectRing (curve_formNB a.P a.hℓ).1 (ringValuesNBNC a)) }

/-- Build the genus instance with its two algebraic value families supplied
by ParamJoin and both index equations by reflexivity. -/
def genusInstanceNBNC {ℓ : ℕ} {W₀ : WData ℓ} (a : ParamInputsNBNC W₀) :
    GenusOddInstanceNC (withParamIndicesNBNC a) :=
  instanceOfParamValuesNBNC a.P a.hℓ a.hf a.hLat a.hNC a.hκ a.N a.hN a.hElkikMD
    a.hpartner a.hlevel0 a.hS a.hprepared a.hstarS a.hpreparedLoc
    (genusValuesNBNC a) (ringValuesNBNC a) rfl rfl a.hk0 a.hksq a.hk4 a.hk2N a.hkcop

open O7Residual O7Assemble O7Actual O7Orbits PicardFibers Eichler Adelic ThetaJoin ThetaClose PMGeometry
end ZInQ.Manuscript.RC.CMScope
