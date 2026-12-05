import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Gz34Instance_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_RC_Wiring_GenusOdd34

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Gz34Instance_Assembly` (generated): its declarations over the central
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
open ZInQ.Manuscript ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.SelmerTwoPower
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
namespace ZInQ.Manuscript.RC.Gz34Instance

section Assembly

variable {ℓ : ℕ} {W : WData ℓ} (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ)
  {f : CuspForm (CongruenceSubgroup.Gamma0 (newformLevel (Ecurve ℓ)) :
    Subgroup (GL (Fin 2) ℝ)) 2}
  (hf : ∀ n : ℕ, 0 < n → (UpperHalfPlane.qExpansion 1 f).coeff n = ((Ecurve ℓ).LFunction n : ℂ))
  {Lat : PeriodPair} (hLat : IsLatticeOf (Ecurve ℓ) Lat) (hNC : IsNonCMLattice Lat)
  {κ : ℂ} (hκ : IsParamScale (newformLevel (Ecurve ℓ)) f Lat κ)
  (N : Even.CentralNormalizationNC (Ecurve ℓ)) (hN : N.Lstar = W.Lstar)
  (hElkikMD : ∃ q : ℚ, q ≠ 0 ∧ (q : ℂ) = Lstar (Ecurve ℓ) Lat W.hstar)
  (hpartner : IsGenusPartner ℓ W.hstar)
  (hlevel0 : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ S0 ℓ)
  (hS : SupportSpec W)
  (hprepared : PreparedSpec W)
  (hstarS : ∀ p ∈ W.hstar.natAbs.primeFactors, p ∈ W.S)
  (hpreparedLoc : ∀ h, W.prepared h →
    ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → SquareAt p h)
variable
  (halgG : ∀ h (hp : Prepared (Ecurve ℓ) W.hstar h),
    StageSelector.PreparedParamValue (Ecurve ℓ) f Lat κ (curve_formNB P hℓ).1
      (genusPartner_of_support hpartner hlevel0) hp)
  (halgR : ∀ h k (hp : Prepared (Ecurve ℓ) W.hstar h) (hk : Companion (Ecurve ℓ) Lat W.hstar h k),
    RingParamValue (Ecurve ℓ) f Lat κ (curve_formNB P hℓ).1 hp hk)
  (hjg : W.jgen = jgenOf (Ecurve ℓ) f Lat κ W.hstar
    (selectGenus (curve_formNB P hℓ).1 (genusPartner_of_support hpartner hlevel0) halgG))
  (hjr : W.jrc = jrcOf (Ecurve ℓ) f Lat κ (selectRing (curve_formNB P hℓ).1 halgR))
include hlevel0 hS in
private theorem level_mem_supportNB :
    ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.S := by
  intro p hp hd
  have hm := hlevel0 p hp hd
  simp only [S0, Finset.mem_insert] at hm
  rcases hm with rfl | rfl | hmem
  · exact hS.2.1
  · exact hS.2.2.1
  · exact hS.2.2.2 p hp (Nat.dvd_of_mem_primeFactors hmem)

include hElkikMD in
private theorem omegaMinus_ne_zero_of_partnerNB : omegaMinus Lat ≠ 0 := by
  obtain ⟨q, hq0, hq⟩ := hElkikMD
  apply omegaMinus_ne_zero_of (E := Ecurve ℓ) (a := W.hstar)
  rw [← hq]
  exact_mod_cast hq0

variable (hk0 : W.kfin < 0) (hksq : Squarefree W.kfin) (hk4 : W.kfin % 4 = 1)
  (hk2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → UnitSquareAt p W.kfin)
  (hkcop : IsCoprime W.kfin W.hstar)
/-- Assemble the actual GenusOdd instance from the two algebraic value
inputs and the named curve, filter, normalization and index inputs. -/
def instanceOfParamValuesNBNC : GenusOddInstanceNC W where
  hE := curve_elliptic hℓ.1
  f := f
  hf := hf
  Lat := Lat
  hLat := hLat
  hNC := hNC
  κ := κ
  hκ := hκ
  N := N
  hN := hN
  hElkikMD := hElkikMD
  hgp := genusPartner_of_support hpartner hlevel0
  selG := selectGenus (curve_formNB P hℓ).1 (genusPartner_of_support hpartner hlevel0) halgG
  selR := selectRing (curve_formNB P hℓ).1 halgR
  hselG := fun _ hp _ => selectGenus_isSome _ _ _ hp
  hselR := fun _ _ hp _ hk => selectRing_isSome _ _ hp hk
  hprep := prepared_of_support hprepared hpartner.1.ne hstarS hpreparedLoc
  hjg := hjg
  hjr := hjr
  hcomp := fun h _ hp hk => companion_of_rough (level_mem_supportNB hlevel0 hS)
    hpartner.1.ne (omegaMinus_ne_zero_of_partnerNB hElkikMD)
    (prepared_of_support hprepared hpartner.1.ne hstarS hpreparedLoc h hp) hk
  hk0 := hk0
  hksq := hksq
  hk4 := hk4
  hk2N := hk2N
  hkcop := hkcop

end Assembly

end ZInQ.Manuscript.RC.Gz34Instance
