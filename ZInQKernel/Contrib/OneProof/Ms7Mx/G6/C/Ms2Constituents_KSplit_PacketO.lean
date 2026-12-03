import ZInQKernel.Contrib.OneProof.Ms2Constituents.KSplit.PacketO
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms2Constituents_KSplit_Integral

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms2Constituents.KSplit.PacketO` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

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
attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
namespace ZInQ.Manuscript.RC.Ms2Constituents.KSplit

open ZInQ.Manuscript ZInQ.Contrib.CloudB3RC53
open Finset AppE EvenReading AddressGenuine Wiring PrintsAnalytic PrintsArith O12Local
open O12Eisenstein ZInQ.Manuscript.RC.Even _root_.ZInQ.Manuscript.RC.KSplit KSplitSeed
open KsplitHpacket
open ZInQ.Manuscript.RC.CompanionUnit ZInQ.Manuscript.RC.AddressLeaf
open ZInQ.Manuscript.RC.KSplitSeedDischarge
open ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
open ZInQ.Manuscript.RC.MsKSplit
open ZInQ.Manuscript.RC.Ms2Constituents ZInQ.Manuscript.RC.Ms2Constituents.Global
section Packet

variable {ℓ : ℕ} {W : WData ℓ} {D : LabelData W}
variable {C : CentralNormalizationNC (Ecurve ℓ)} {hk : W.kfin < 0} {S : Finset ℕ}
variable {G : GenuineEvenSourceNC C hk S}
variable {h : ModularGaloisLeaves} {hI : CoefRingCompletions} {p : ℕ}
variable {Hd : HalfIntegralBlocksNC G D.m₂ p}
/-- **The determinant field** (PROVED from `det_rho_eqNC` and `dirichletGalois_kappaNC`). -/
theorem ksplit_detNC [Fact p.Prime] (hInt : TraceOrbitIntegralNC D G h hI Hd) (P : O12.LocalPair p) :
    DeterminantAt P (jZ hI) (dirichletGalois (Hd.ψ₁.ringHomComp ofC))
      (ksplitBlocksNC hInt).blockB (ksplitBlocksNC hInt).blockOne (ksplitBlocksNC hInt).blockP := by
  have hmul : (dirichletGalois ((chiBNC D G Hd).ringHomComp ofC) P.φ : CoefC) =
      (dirichletGalois (Hd.ψ₁.ringHomComp ofC) P.φ : CoefC) *
        positivePrimeSign CoefC p P.φ := by
    rw [← dirichletGalois_kappaNC D G Hd P.φ, dirichletGalois_apply, dirichletGalois_apply,
      dirichletGalois_apply, MulChar.ringHomComp_apply, MulChar.ringHomComp_apply,
      MulChar.ringHomComp_apply, chiBNC, MulChar.coeToFun_mul, Pi.mul_apply, map_mul]
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨x, -, hx⟩ := hi
    change (↑(rhoMNC D G h hI Hd i P.φ) : Matrix (Fin 2) (Fin 2) CoefC).det = _
    rw [det_rho_eqNC D G h hI Hd dvd_rfl x i hx, hmul, mul_assoc]
  · obtain ⟨x, -, hx⟩ := hi
    change (↑(rhoMNC D G h hI Hd i P.φ) : Matrix (Fin 2) (Fin 2) CoefC).det = _
    rw [det_rho_eqNC D G h hI Hd Hd.hN₁ x i hx, dirichletGalois_psi1NC]
  · obtain ⟨x, -, hx⟩ := hi
    change (↑(rhoMNC D G h hI Hd i P.φ) : Matrix (Fin 2) (Fin 2) CoefC).det = _
    rw [det_rho_eqNC D G h hI Hd dvd_rfl x i hx, hmul, mul_assoc]

/-- The finite matching extension at the local Frobenius `φ`. -/
theorem ksplit_matchNC (hInt : TraceOrbitIntegralNC D G h hI Hd) (φ : GalQ) :
    ∃ E : IntermediateField ℚ PrintsArith.Qbar, FiniteDimensional ℚ E ∧ ∀ g : GalQ,
      (∀ x ∈ E, g x = φ x) →
        InTwoO coefO.toSubring
          (traceFourier (p := p) (ksplitFourierNC hInt) (0 : ℕ) toC φ (p ^ 2) -
            traceFourier (p := p) (ksplitFourierNC hInt) (0 : ℕ) toC g (p ^ 2)) := by
  obtain ⟨E, hE, hm⟩ := exists_finite_matchNC D G h hI Hd (vecFNC D G h Hd) (p ^ 2) φ
  refine ⟨E, hE, fun g hg => ?_⟩
  unfold traceFourier
  rw [coeffIndex_eqNC]
  exact hm g hg

end Packet

section Core

variable {ℓ : ℕ}
  {W : WData ℓ}
variable {C : CentralNormalizationNC (Ecurve ℓ)} {hk : W.kfin < 0} {S : Finset ℕ}
variable (G : GenuineEvenSourceNC C hk S)
/-- `b₁ = B[1] = a(p)/2` is integral (PROVED from the ordinary lower bound `hlow`). -/
theorem b1_mem_of_lowerNC
    (hlow : ∀ n, S0Filter S 1 n → G.r n ≠ 0 → (omegaN n : ℤ) ≤ padicValRat 2 (G.r n))
    {p : ℕ} (hp : p.Prime) : Bp (evenCoeffNC G) ((fun n : ℕ => G.P.η n) p) p 1 ∈ coefO := by
  obtain ⟨y, hy, hyeq⟩ := evenCoeff_squarefreeONC G hlow hp.squarefree hp.pos
  rw [omegaN_prime hp, pow_one] at hyeq
  have hp1 : ¬ p ∣ 1 := fun hd => hp.one_lt.ne' (Nat.dvd_one.1 hd)
  have e : Bp (evenCoeffNC G) ((fun n : ℕ => G.P.η n) p) p 1 = y := by
    unfold Bp
    simp only [hp1, ite_false, mul_zero, sub_zero, mul_one, hyeq]
    field_simp
  rw [e]
  exact hy

end Core

end ZInQ.Manuscript.RC.Ms2Constituents.KSplit
