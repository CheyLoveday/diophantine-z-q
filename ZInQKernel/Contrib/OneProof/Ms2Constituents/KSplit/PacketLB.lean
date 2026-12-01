import ZInQKernel.Contrib.OneProof.Ms2Constituents.KSplit.LB
import ZInQKernel.Contrib.OneProof.Ms2Constituents.KSplit.Local3
import ZInQKernel.Contrib.OneProof.Ms2Constituents.KSplit.PacketO

/-!
# Lane N4-KSPLIT: the packet cores over `coefO` and the `K`-split seed from the leaves

Manuscript `diophantine_zq.tex`, App G (tex 10288–10441) with App F (tex 9638–9892) for
`U = {p}`. `packetCoreLBAt_of_leaves` (PROVED) builds `PacketCoreLBAt D G coefO 0 p` at a fresh
prime `p` from

* `h : ModularGaloisLeaves` (the shared printed leaves; UNREAD),
* `Hd : HalfIntegralBlocks G D.m₂ p` (MANUSCRIPT, tex 9500–9548, 9618–9625, 9757–9760,
  10336–10366),

with the coefficient valuation ring `coefO` of the transported `2`-adic place
(`KSplit.Interface`; its completions `coefRingCompletions` are PROVED) and `TraceOrbitIntegral`
PROVED from the integrality of the singleton divisions over `coefO` (`Hp_mem_of_sourceO`) and of
`b₁`. Every field is PROVED.

`kSplitSeed_of_leavesLBAt` (PROVED): the `K`-split seed, through `kSplitSeed_of_packetCoresLBAt`
with `O = coefO`, from the selection, the leaves and `HalfIntegralBlocks` at every fresh `K`-split
prime. No interface hypothesis remains.
-/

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

/-- The values of the Galois character of a Dirichlet character lie in `coefO` under any
embedding (PROVED: roots of unity). -/
theorem dirichletGalois_mem_coefO {K : Type*} [Field K] (ι : K →+* ℂ) {m : ℕ} [NeZero m]
    (χ : DirichletCharacter K m) (g : GalQ) : ι (dirichletGalois χ g : K) ∈ coefO := by
  refine coefO_of_pow_eq_one (n := Fintype.card (ZMod m)ˣ) Fintype.card_ne_zero ?_
  rw [← map_pow, ← Units.val_pow_eq_pow_val, dirichletGalois, MonoidHom.comp_apply, ← map_pow,
    pow_card_eq_one, map_one, Units.val_one, map_one]

section Core

variable {ℓ : ℕ} {W : WData ℓ} (D : LabelData W)
variable {C : CentralNormalization (Ecurve ℓ)} {hk : W.kfin < 0} {S : Finset ℕ}
variable (G : GenuineEvenSource C hk S)

/-- **The packet core over `coefO` with local blocks at a fresh prime, from the leaves** (PROVED
from the stated inputs). -/
def packetCoreLBAt_of_leaves (h : ModularGaloisLeaves) {p : ℕ} [Fact p.Prime]
    (hpM : p.Coprime D.m₂) (Hd : HalfIntegralBlocks G D.m₂ p)
    (hInt : TraceOrbitIntegral D G h coefRingCompletions Hd) :
    PacketCoreLBAt D G coefO.toSubring 0 p :=
  let hI := coefRingCompletions
  let P : O12.LocalPair p :=
    Classical.choice (O12.localPair_exists (T := D.T₂) ⟨Fact.out, hpM⟩)
  { X := ksplitModel hInt
    A := ksplitFourier hInt
    P := P
    ι := toC
    LB := ksplitLB D G h hI Hd hInt P
    upAtOne := ksplitLB_upAtOne D G h hI Hd hInt P
    activeStable := fun _ _ i hi => absurd (Set.mem_univ i) hi
    old := ksplitLB_old hInt P
    shift := ksplitLB_shift D G h hI Hd hInt P
    zeroIndex := (0 : ℕ)
    blocks := ksplitBlocks hInt
    j := jZ hI
    modulus := 4 * Hd.N
    modulus_ne := inferInstance
    χ := Hd.ψ₁.ringHomComp ofC
    det := ksplit_det hInt P
    χ_mem := dirichletGalois_mem_coefO toC _ P.φ
    avoid := avoidM D G h hI Hd
    E := (ksplit_match hInt P.φ).choose
    finite := (ksplit_match hInt P.φ).choose_spec.1
    htr := (ksplit_match hInt P.φ).choose_spec.2
    hhecke := by
      intro q hq hqM hqa hqp g hg
      have hp : p.Prime := Fact.out
      have hqn : ¬ q ∣ p ^ 2 := fun hd =>
        hqp ((Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow hd))
      have e := fourierM_tV_frob D G h hI Hd (vecF D G h Hd) (q := q) ⟨hq, hqM⟩ hqa hg
        (pow_ne_zero 2 hp.ne_zero) hqn
      have hF := fourier_F_of_blocks (ksplitBlocks hInt) (q * p ^ 2)
      rw [coeffIndex_eq] at hF
      unfold traceFourier
      rw [coeffIndex_eq, mul_comm (p ^ 2) q]
      change toC (fourierM D G h hI Hd (tV (rhoM D G h hI Hd) g (vecF D G h Hd)) (p ^ 2)) = _
      rw [e]
      exact hF }

/-- `a_q ≡ q + 1 (mod 4)` at the primes outside the support (PROVED, as in `MsKSplit.Seed`). -/
theorem hap_of_labels (hM : ∀ q, q.Prime → (q ∣ D.m₂ ↔ q ∈ S)) :
    ∀ q, q.Prime → q ∉ S → srcAp ℓ W.kfin q ≡ q + 1 [ZMOD 4] := by
  intro q hq hqS
  refine srcAp_modFour ℓ W.kfin D.m₂ (fun q' hq' hd => D.bad₂ q' hq' hd) q hq ?_
  exact (Nat.Prime.coprime_iff_not_dvd hq).mpr fun h' => hqS ((hM q hq).mp h')

/-- **The packet cores over `coefO` from the leaves** (PROVED from the leaves, the ordinary lower
bound, the support conditions and `HalfIntegralBlocks` at every fresh `K`-split prime). -/
theorem packetCoresLBAt_of_leaves (h : ModularGaloisLeaves)
    (hlow : ∀ n, S0Filter S 1 n → G.r n ≠ 0 → (omegaN n : ℤ) ≤ padicValRat 2 (G.r n))
    (hSp : ∀ q ∈ S, q.Prime) (hM : ∀ q, q.Prime → (q ∣ D.m₂ ↔ q ∈ S))
    (hgap : ∀ p : ℕ, p.Prime → p ∉ S → p.Coprime D.m₂ → jacobiSym W.kfin p = 1 →
      Nonempty (HalfIntegralBlocks G D.m₂ p)) :
    PacketCoresLBAt D G coefO.toSubring 0 := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  intro hpS hpM hkp
  obtain ⟨Hd⟩ := hgap p hp hpS hpM hkp
  have hInt := traceOrbitIntegral_of D G h coefRingCompletions Hd
    (Hp_mem_of_sourceO G hlow hSp hM (hap_of_labels D hM) p hp hpS) (b1_mem_of_lower G hlow hp)
  exact ⟨packetCoreLBAt_of_leaves D G h hpM Hd hInt⟩

/-- **The `K`-split seed from the leaves** (PROVED from the selection, the shared printed leaves
and the manuscript input `HalfIntegralBlocks` at every fresh `K`-split prime; no interface
hypothesis). -/
theorem kSplitSeed_of_leavesLBAt {C₀ : CentralNormalization (Ecurve ℓ)} {Sold Tr : Finset ℕ}
    {hstar : ℤ} (A : Selection C₀ Sold Tr hstar) (hkA : W.kfin = A.k)
    (hC : C.Lstar = C₀.Lstar) (hS : finalSupport ℓ Sold Tr hstar A.k ⊆ S)
    (hSp : ∀ q ∈ S, q.Prime) (hM : ∀ q, q.Prime → (q ∣ D.m₂ ↔ q ∈ S))
    (h : ModularGaloisLeaves)
    (hgap : ∀ p : ℕ, p.Prime → p ∉ S → p.Coprime D.m₂ → jacobiSym W.kfin p = 1 →
      Nonempty (HalfIntegralBlocks G D.m₂ p)) :
    KSplitSeed W D (RevGen S G.r) := by
  have hlow := hlow_of_selection_final A hk hkA G hC hS
  exact kSplitSeed_of_packetCoresLBAt D G A hkA hC hS coefO.toSubring coefO_odd_inv
    (hz_of_sourceO G) coefO_half_not_mem (hηO_of_sourceO G)
    (fun p hp hpS _ _ n => Hp_mem_of_sourceO G hlow hSp hM (hap_of_labels D hM) p hp hpS n)
    (packetCoresLBAt_of_leaves D G h hlow hSp hM hgap)

end Core

end ZInQ.Manuscript.RC.Ms2Constituents.KSplit
