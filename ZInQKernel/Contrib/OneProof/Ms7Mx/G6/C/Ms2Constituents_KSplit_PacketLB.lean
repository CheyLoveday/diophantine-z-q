import ZInQKernel.Contrib.OneProof.Ms2Constituents.KSplit.PacketLB
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms2Constituents_KSplit_LB
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms2Constituents_KSplit_PacketO
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms2Constituents_KSplit_Local3

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms2Constituents.KSplit.PacketLB` (generated): its declarations over the central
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
section Core

variable {ℓ : ℕ} {W : WData ℓ} (D : LabelData W)
variable {C : CentralNormalizationNC (Ecurve ℓ)} {hk : W.kfin < 0} {S : Finset ℕ}
variable (G : GenuineEvenSourceNC C hk S)
/-- **The packet core over `coefO` with local blocks at a fresh prime, from the leaves** (PROVED
from the stated inputs). -/
def packetCoreLBAt_of_leavesNC (h : ModularGaloisLeaves) {p : ℕ} [Fact p.Prime]
    (hpM : p.Coprime D.m₂) (Hd : HalfIntegralBlocksNC G D.m₂ p)
    (hInt : TraceOrbitIntegralNC D G h coefRingCompletions Hd) :
    PacketCoreLBAtNC D G coefO.toSubring 0 p :=
  let hI := coefRingCompletions
  let P : O12.LocalPair p :=
    Classical.choice (O12.localPair_exists (T := D.T₂) ⟨Fact.out, hpM⟩)
  { X := ksplitModelNC hInt
    A := ksplitFourierNC hInt
    P := P
    ι := toC
    LB := ksplitLBNC D G h hI Hd hInt P
    upAtOne := ksplitLB_upAtOneNC D G h hI Hd hInt P
    activeStable := fun _ _ i hi => absurd (Set.mem_univ i) hi
    old := ksplitLB_oldNC hInt P
    shift := ksplitLB_shiftNC D G h hI Hd hInt P
    zeroIndex := (0 : ℕ)
    blocks := ksplitBlocksNC hInt
    j := jZ hI
    modulus := 4 * Hd.N
    modulus_ne := inferInstance
    χ := Hd.ψ₁.ringHomComp ofC
    det := ksplit_detNC hInt P
    χ_mem := dirichletGalois_mem_coefO toC _ P.φ
    avoid := avoidMNC D G h hI Hd
    E := (ksplit_matchNC hInt P.φ).choose
    finite := (ksplit_matchNC hInt P.φ).choose_spec.1
    htr := (ksplit_matchNC hInt P.φ).choose_spec.2
    hhecke := by
      intro q hq hqM hqa hqp g hg
      have hp : p.Prime := Fact.out
      have hqn : ¬ q ∣ p ^ 2 := fun hd =>
        hqp ((Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow hd))
      have e := fourierM_tV_frobNC D G h hI Hd (vecFNC D G h Hd) (q := q) ⟨hq, hqM⟩ hqa hg
        (pow_ne_zero 2 hp.ne_zero) hqn
      have hF := fourier_F_of_blocks (ksplitBlocksNC hInt) (q * p ^ 2)
      rw [coeffIndex_eqNC] at hF
      unfold traceFourier
      rw [coeffIndex_eqNC, mul_comm (p ^ 2) q]
      change toC (fourierMNC D G h hI Hd (tV (rhoMNC D G h hI Hd) g (vecFNC D G h Hd)) (p ^ 2)) = _
      rw [e]
      exact hF }

/-- **The packet cores over `coefO` from the leaves** (PROVED from the leaves, the ordinary lower
bound, the support conditions and `HalfIntegralBlocksNC` at every fresh `K`-split prime). -/
theorem packetCoresLBAt_of_leavesNC (h : ModularGaloisLeaves)
    (hlow : ∀ n, S0Filter S 1 n → G.r n ≠ 0 → (omegaN n : ℤ) ≤ padicValRat 2 (G.r n))
    (hSp : ∀ q ∈ S, q.Prime) (hM : ∀ q, q.Prime → (q ∣ D.m₂ ↔ q ∈ S))
    (hgap : ∀ p : ℕ, p.Prime → p ∉ S → p.Coprime D.m₂ → jacobiSym W.kfin p = 1 →
      Nonempty (HalfIntegralBlocksNC G D.m₂ p)) :
    PacketCoresLBAtNC D G coefO.toSubring 0 := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  intro hpS hpM hkp
  obtain ⟨Hd⟩ := hgap p hp hpS hpM hkp
  have hInt := traceOrbitIntegral_ofNC D G h coefRingCompletions Hd
    (Hp_mem_of_sourceONC G hlow hSp hM (hap_of_labels D hM) p hp hpS) (b1_mem_of_lowerNC G hlow hp)
  exact ⟨packetCoreLBAt_of_leavesNC D G h hpM Hd hInt⟩

/-- **The `K`-split seed from the leaves** (PROVED from the selection, the shared printed leaves
and the manuscript input `HalfIntegralBlocksNC` at every fresh `K`-split prime; no interface
hypothesis). -/
theorem kSplitSeed_of_leavesLBAtNC {C₀ : CentralNormalizationNC (Ecurve ℓ)} {Sold Tr : Finset ℕ}
    {hstar : ℤ} (A : SelectionNC C₀ Sold Tr hstar) (hkA : W.kfin = A.k)
    (hC : C.Lstar = C₀.Lstar) (hS : finalSupport ℓ Sold Tr hstar A.k ⊆ S)
    (hSp : ∀ q ∈ S, q.Prime) (hM : ∀ q, q.Prime → (q ∣ D.m₂ ↔ q ∈ S))
    (h : ModularGaloisLeaves)
    (hgap : ∀ p : ℕ, p.Prime → p ∉ S → p.Coprime D.m₂ → jacobiSym W.kfin p = 1 →
      Nonempty (HalfIntegralBlocksNC G D.m₂ p)) :
    KSplitSeed W D (RevGen S G.r) := by
  have hlow := hlow_of_selection_finalNC A hk hkA G hC hS
  exact kSplitSeed_of_packetCoresLBAtNC D G A hkA hC hS coefO.toSubring coefO_odd_inv
    (hz_of_sourceONC G) coefO_half_not_mem (hηO_of_sourceONC G)
    (fun p hp hpS _ _ n => Hp_mem_of_sourceONC G hlow hSp hM (hap_of_labels D hM) p hp hpS n)
    (packetCoresLBAt_of_leavesNC D G h hlow hSp hM hgap)

end Core

end ZInQ.Manuscript.RC.Ms2Constituents.KSplit
