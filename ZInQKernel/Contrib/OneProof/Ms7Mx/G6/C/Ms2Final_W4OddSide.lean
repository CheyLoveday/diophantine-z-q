import ZInQKernel.Contrib.OneProof.Ms2Final.W4OddSide
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.MsFinalGlue_ThetaBinding
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms2OddSide_Sieve
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.MsRetarget_Assembly

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms2Final.W4OddSide` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stageEllipticNC
attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stagePrimeNC

attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.alg
attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.ring
attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
namespace ZInQ.Contrib.OneProof.Ms2Final

open scoped WeierstrassCurve
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.ThetaBound
open ZInQ.Manuscript.RC.AddressGenuine (OddDensityModels LabelData)
open ZInQ.Manuscript.RC.MsOddModel (ConstituentPackage OffFilterVanish OddFilterCoeff
  SupportVanish)
open ZInQ.Manuscript.RC.Ms2OddSide (ExtraDepthAbove UnitSieveAt)
open ZInQ.Contrib.OneProof.MsFinalGlue (ThetaSetupNC dataM pinLstar oddStagedWithChoicesNC
  canonCoordInputsK)
open Filter
section Generic

variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstanceNC W} {L : ℕ} {s : StageKummer.SetupNC I L}
  [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
  [((EcurveZ ℓ)⁄ℚ).IsElliptic]
/-- **`hgood` at any label data whose unit modulus is divisible by the primes of `2 · m · N`
and whose moving prime is the stage prime** (PROVED). -/
theorem w4o_hgood_ofNC (Φ : ThetaSideFaithfulNC I s) {W' : WData ℓ} (D : LabelData W') (θ : ℕ)
    (hm₁ : ∀ q : ℕ, q.Prime → q ∣ 2 * Φ.m * StageKummer.level ℓ → q ∣ D.m₁)
    (hℓ₀ : D.ℓ₀ θ = (s.q.stage θ).p) :
    ∀ p, (D.T₁ θ).Good p → p.Prime ∧ p ∉ (Φ.stage θ).weights.support := by
  intro p ⟨hp, hcp⟩
  refine ⟨hp, fun hs => ?_⟩
  have hnd : ¬ p ∣ (D.T₁ θ).m := (Nat.Prime.coprime_iff_not_dvd hp).mp hcp
  have hs' : p ∣ 2 * Φ.m * StageKummer.level ℓ * (s.q.stage θ).p :=
    (MsOddModel.actualStages_mem_supportNC I s Φ.F Φ.hr (scaleπNC I Φ.hr) (scaleQNC I Φ.hr)
      (scale_anNC I Φ.hr) Φ.hN Φ.hcop Φ.H Φ.hm Φ.J Φ.O Φ.G Φ.relations θ p hp).mp hs
  rw [AddressGenuine.LabelData.T₁_m] at hnd
  rcases hp.dvd_mul.mp hs' with h1 | h1
  · exact hnd (dvd_mul_of_dvd_left (hm₁ p hp h1) _)
  · exact hnd (dvd_mul_of_dvd_right (hℓ₀ ▸ h1) _)

/-- **`supp` at the stage of a faithful theta side** (PROVED,
`MsOddModel.actualStages_supportVanishNC`). -/
theorem w4o_supp_ofNC (Φ : ThetaSideFaithfulNC I s) (θ : ℕ) : SupportVanish (Φ.stage θ) :=
  MsOddModel.actualStages_supportVanishNC I s Φ.F Φ.hr (scaleπNC I Φ.hr) (scaleQNC I Φ.hr)
    (scale_anNC I Φ.hr) Φ.hN Φ.hcop Φ.H Φ.hm Φ.J Φ.O Φ.G Φ.relations θ

/-- The modulus `m` of a faithful theta side is positive (PROVED, `m ≡ 3 mod 4`). -/
theorem w4o_m_posNC (Φ : ThetaSideFaithfulNC I s) : 0 < Φ.m := by
  have := (Φ.H 0).odd
  omega

/-- **The primes of `2 · m · N` divide the unit modulus** of any label data whose unit modulus is
that of `avoidSet ℓ h_*` (PROVED). -/
theorem w4o_unit_dvd_ofNC (Φ : ThetaSideFaithfulNC I s) {W' : WData ℓ} (D : LabelData W')
    (hD : D.m₁ = AddressLeaf.modOf (avoidSet ℓ W.hstar)) :
    ∀ q : ℕ, q.Prime → q ∣ 2 * Φ.m * StageKummer.level ℓ → q ∣ D.m₁ := fun q hq hd =>
  hD ▸ AddressLeaf.dvd_modOf_of_mem (w4o_mem_avoidSet Φ.hm (w4o_m_posNC Φ) Φ.hN q hq hd)

end Generic

end ZInQ.Contrib.OneProof.Ms2Final
