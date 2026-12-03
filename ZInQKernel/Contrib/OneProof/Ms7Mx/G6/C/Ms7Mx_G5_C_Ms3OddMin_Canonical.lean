import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms3OddMin_Canonical
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_MsThetaCM_RowCore
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms3Interface_FinalAll
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_Ms2Final_W7Constituents
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_MsSourceTable_Joint
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_Ms3OddAppF_ExtraRowsSel
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_Ms3OddMin_Generic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.ThetaSide_Rebind

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms3OddMin_Canonical` (generated): its declarations over the central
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
namespace ZInQ.Contrib.OneProof.Ms3OddMin

open scoped WeierstrassCurve
open Filter
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.ThetaBound
open ZInQ.Manuscript.RC.AddressGenuine (OddDensityModels EvenDensityModels LabelData KSplitSeed)
open ZInQ.Manuscript.RC.AddressLeaf (CoordInputs)
open ZInQ.Manuscript.RC.MsOddModel (OddFilterCoeff)
open ZInQ.Manuscript.RC.Even (CentralNormalizationNC)
open ZInQ.Manuscript.RC.EvenReading (GenuineEvenSourceNC RevGen)
open ZInQ.Contrib.OneProof.MsFinalGlue (ThetaSetupNC dataM pinLstar oddStagedWithChoicesNC
  canonCoordInputsKNBNC)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms3OddAppF (intrinsicData f5_bound f5Const vis_lamNB f5_hlevel f5_hstar
  prepared_of_positivePrepared SievedOddPackage SievedConstituentInputs sieved_oddDensityModels
  ms3_hleg_ofNC extraRows_oddFilterCoeff sievedOddPackage_of_coords RefsOddNC extraRows_hSunit)
section Bound

variable {ℓ : ℕ} {W₀ : WData ℓ} (I : GenusOddInstanceNC W₀) {L : ℕ} (s : StageKummer.SetupNC I L)
  (N : ℕ)
/-- **(O.8) in its visibility form on every odd filter inside `positivePrepared Su`** (PROVED;
tex 9407–9445): at the bound data `boundDataNC s N` (theta coefficient `c₀ · 2^{ω(N)} · λ_θ`), a
visible coefficient at an index of the filter is a simple zero with `j_gen ≤ v₂ a_θ` (constant
`C_det = 0`), from `vis_lamNB` (the native-index bound and the torsion clause), the odd sign from
the twist sign and `w(E_ℓ) = −1`. -/
theorem vis_boundNBNC (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (hArtin : GenusOdd.ArtinFactorization)
    (hTS : Nonvanishing.BFHTwistSign) (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (hw : RootNumber (Ecurve ℓ) (-1))
    (hL : Visibility.MultiplierKillsNativeTorsion (Ecurve ℓ) I.f I.Lat I.κ W₀.hstar L)
    {Su : Finset ℕ} (hbase : S0 ℓ ⊆ Su)
    (hlevel : ∀ p : ℕ, p.Prime → p ∣ 2 * CST.newformLevel (Ecurve ℓ) → p ∈ Su)
    (hh : W₀.hstar.natAbs.primeFactors ⊆ Su)
    (odd : ℕ → ℤ → Prop) (hodd : ∀ j n, odd j n → Stages.positivePrepared Su n) :
    ∀ j (n : ℤ), odd j n → vZ ((boundDataNC s N).aθ j n) < (W₀.Mθ j : WithTop ℤ) →
      AnalyticRank (Etw ℓ n) 1 ∧
        (W₀.jgen n : WithTop ℤ) ≤ vZ ((boundDataNC s N).aθ j n) + ((0 : ℤ) : WithTop ℤ) := by
  have := I.hE
  intro j d hd hlt
  have hpp := hodd j d hd
  have hP : GenusOdd.Prepared (Ecurve ℓ) W₀.hstar d :=
    prepared_of_positivePrepared I.hgp.1.ne hlevel hh hpp
  have hsign : RootNumber (qtwist (Ecurve ℓ) d) (-1) :=
    OddStagedLeaf.rootNumber_Etw_of_positivePreparedNB hTS P.oddModular hℓ hw hbase hpp
  have hv := vis_lamNB P hArtin I.hf I.hLat I.hNC I.hκ I.hgp W₀.Mθ I.selG s.ev hL hP hsign j
    ((Odd.c0 : ℤ) * 2 ^ N.primeFactors.card) (by simpa [boundData_aθNC, mul_assoc] using hlt)
  refine ⟨hv.1, ?_⟩
  rw [I.hjg]
  simpa [boundData_aθNC, mul_assoc] using hv.2

end Bound

end ZInQ.Contrib.OneProof.Ms3OddMin
