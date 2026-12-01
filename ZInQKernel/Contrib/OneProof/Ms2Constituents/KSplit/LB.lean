import ZInQKernel.Contrib.OneProof.MsKSplit.Packet

/-!
# Lane N4-KSPLIT: the packet cores with local blocks (interface correction)

The packet interface `MsKSplit.PacketCore` asks for an `O12Local.Stage` at `p`. A stage carries,
for every ramified cuspidal factor, a `RamifiedFactor`: a local representation `π` of `GL₂(ℚ_p)`
with its central character, conductor, Casselman's cases and old space, the reciprocity map and the
principal-series comparison of Carayol; and a `WhittakerComparison` for the cuspidal operator. These
are statements on the automorphic side. The consumer of the packet,
`KsplitHpacket.hpacketTrace_of_packet` (through `KSplitSeedDischarge.oldBlockCubic_stage`), reads
from the stage only

* the local blocks `stageBlocks stage : O12.LocalBlocks X {p} P` (active and ramified
  coordinates, the operator `U_p^{(2)}`, triviality of inertia on the old coordinates, the ramified
  eigenlines of Galois inertia and Frobenius with the `U_p` eigenvalue),
* the coefficient-one shift `A.UpAtOne (stageBlocks stage)` (derived from the Whittaker comparison
  and the Eisenstein shift),
* stability of the active coordinates under the operator (`combine_active_stable`),
* the old cubic `OldBlockCubic (stageBlocks stage)` (derived from `faithful` and `oldSpan` by
  `oldBlockCubic_stage`); besides, `shift` is read directly.

`PacketCoreLBAt O` is `PacketCore` over an arbitrary comparison subring `O ⊆ ℂ` (in place of the
unspecified `MsKSplit.coefRing`), with `stage` replaced by exactly these data and with the field
`χ_mem` of `PacketInputs` restored. Results (PROVED):

* `PacketCoreLBAt.hpacket`: the five characteristic-zero conjuncts of the seed packet and the fresh
  trace match (the argument of `hpacketTrace_of_packet` and `hpacket_of_packets`, with
  `oldBlockCubic_of_goodPairs`);
* `kSplitSeed_of_packetCoresLBAt`: the `K`-split seed from the selection, the ring conditions of
  `O` and a `PacketCoreLBAt O` at every fresh `K`-split prime, with the same conclusion as
  `MsKSplit.kSplitSeed_of_packetCores` (the consumer `kSplitSeed_of_singleton_trace` is generic in
  `O`).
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

section Source

variable {ℓ : ℕ} {W : WData ℓ} (D : LabelData W)
variable {C : CentralNormalization (Ecurve ℓ)} {hk : W.kfin < 0} {S : Finset ℕ}
variable (G : GenuineEvenSource C hk S)

/-- **The packet inputs over a comparison subring `O` with local blocks in place of a stage.** -/
structure PacketCoreLBAt (O : Subring ℂ) (B p : ℕ) [Fact p.Prime] where
  X : GaloisConstituentModel D.T₂ (RevGen S G.r) (apk W) B (typChar D.m₂)
  A : O12.FourierData X
  P : O12.LocalPair p
  ι : X.K →+* ℂ
  /-- the local blocks at `p` (tex 9754–9873) -/
  LB : O12.LocalBlocks X ({p} : Finset ℕ) P
  /-- the coefficient-one normalization of `U_p^{(2)}` (tex 9841–9856) -/
  upAtOne : A.UpAtOne LB (Fact.out : p.Prime).ne_zero
  /-- the operator preserves the active coordinates -/
  activeStable : ∀ v : X.I → X.K, SupportedOn LB.active v → SupportedOn LB.active (LB.Up v)
  /-- the old cubic on the old coordinates (tex 9754–9797, 9866–9892) -/
  old : OldBlockCubic LB
  shift : UpShift A LB (Fact.out : p.Prime).ne_zero
  zeroIndex : X.C
  blocks : BlockRealization A zeroIndex ι (evenCoeff G) (fun n => G.P.η n) D.m₂ p
  j : ℤ_[2] →+* X.K
  modulus : ℕ
  modulus_ne : NeZero modulus
  χ : DirichletCharacter X.K modulus
  det : letI : NeZero modulus := modulus_ne
    DeterminantAt P j (dirichletGalois χ) blocks.blockB blocks.blockOne blocks.blockP
  χ_mem : letI : NeZero modulus := modulus_ne
    ι (dirichletGalois χ P.φ : X.K) ∈ O
  avoid : Finset ℕ
  E : IntermediateField ℚ PrintsArith.Qbar
  finite : FiniteDimensional ℚ E
  htr : ∀ g : GalQ, (∀ x ∈ E, g x = P.φ x) →
    InTwoO O (traceFourier (p := p) A zeroIndex ι P.φ (p ^ 2) -
      traceFourier (p := p) A zeroIndex ι g (p ^ 2))
  hhecke : ∀ q : ℕ, q.Prime → q.Coprime D.m₂ → q ∉ avoid → q ≠ p →
    ∀ g : GalQ, IsFrobAt g q →
      traceFourier (p := p) A zeroIndex ι g (p ^ 2) =
        thetaMul (Hp (evenCoeff G) (fun n => G.P.η n) D.m₂ p) (p ^ 2 * q)

variable {D G}

/-- **The characteristic-zero conjuncts and the fresh match from a `PacketCoreLBAt`** (PROVED: the
argument of `hpacketTrace_of_packet` and `hpacket_of_packets`, on the local blocks). -/
theorem PacketCoreLBAt.hpacket {O : Subring ℂ} {B p : ℕ} [Fact p.Prime] (Q : PacketCoreLBAt D G O B p)
    (hpM : p.Coprime D.m₂) (hkp : jacobiSym W.kfin p = 1) :
    ∃ (p' : ℕ) (tf df : ℕ → ℂ) (δB δ1 δp : ℂ),
      p'.Prime ∧ p' ≠ p ∧ p'.Coprime D.m₂ ∧ jacobiSym W.kfin p' = 1 ∧
      δB = δp ∧ δp ∈ O ∧ InTwoO O (δp - δ1) ∧
      DphiBlocks df (evenCoeff G) (fun n => G.P.η n) D.m₂ p δB δ1 δp ∧
      tf (p ^ 2) = thetaMul (Hp (evenCoeff G) (fun n => G.P.η n) D.m₂ p) (p ^ 3) + df p ∧
      InTwoO O (tf (p ^ 2) -
        thetaMul (Hp (evenCoeff G) (fun n => G.P.η n) D.m₂ p) (p ^ 2 * p')) := by
  have hp : p.Prime := Fact.out
  have hp₂ : p ≠ 2 := by
    rintro rfl
    exact (Nat.prime_two.coprime_iff_not_dvd.mp hpM) (dvd_trans (by decide : 2 ∣ 8) D.eight₂)
  let _ : CharZero Q.X.K := ⟨fun m n e => Nat.cast_injective (R := ℂ) (by
    simpa only [map_natCast] using congrArg Q.ι e)⟩
  let _ : NeZero Q.modulus := Q.modulus_ne
  have hχ : Q.ι (dirichletGalois Q.χ Q.P.φ : Q.X.K) ∈ O := Q.χ_mem
  obtain ⟨δB, δ1, δp, he, hO, hdiff, hdet⟩ :=
    dphiBlocks_of_characters Q.blocks O hp hp₂ Q.det hχ
  have hold : OldBlockCubic Q.LB := Q.old
  have ht := congrArg Q.ι (trace_coeff_p_sq Q.A Q.LB hp.ne_zero Q.upAtOne Q.shift
    (fun v hv => Q.activeStable v hv) hold)
  rw [map_add] at ht
  have htr : traceFourier (p := p) Q.A Q.zeroIndex Q.ι Q.P.φ (p ^ 2) =
      thetaMul (Hp (evenCoeff G) (fun n => G.P.η n) D.m₂ p) (p ^ 3) +
        detFourier (p := p) Q.A Q.zeroIndex Q.ι Q.P.φ p := by
    unfold traceFourier detFourier
    rw [← fourier_F_of_blocks Q.blocks, coeffIndex_pos _ _ (pow_ne_zero 2 hp.ne_zero),
      coeffIndex_pos _ _ (pow_ne_zero 3 hp.ne_zero), coeffIndex_pos _ _ hp.ne_zero]
    exact ht
  have hφ : IsFrobAt Q.P.φ p := ⟨Q.P.Q, Q.P.maximal, Q.P.above, Q.P.frob⟩
  obtain ⟨q, hq, hqM, -, hqp, -, hkq, hm⟩ :=
    exists_fresh_trace_match D O hp hpM hkp hφ Q.avoid Q.E Q.finite
      (fun g => traceFourier (p := p) Q.A Q.zeroIndex Q.ι g (p ^ 2))
      (thetaMul (Hp (evenCoeff G) (fun n => G.P.η n) D.m₂ p)) Q.htr Q.hhecke
  exact ⟨q, _, _, δB, δ1, δp, hq, hqp, hqM, hkq, he, hO, hdiff, hdet, htr, hm⟩

variable (D G)

/-- The packet cores with local blocks at every fresh `K`-split prime. -/
def PacketCoresLBAt (O : Subring ℂ) (B : ℕ) : Prop :=
  ∀ p : ℕ, ∀ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩
    p ∉ S → p.Coprime D.m₂ → jacobiSym W.kfin p = 1 → Nonempty (PacketCoreLBAt D G O B p)

/-- **The `K`-split seed from the selection, the ring conditions of `O` and the packet cores with
local blocks** (PROVED; the same conclusion as `MsKSplit.kSplitSeed_of_packetCores`). -/
theorem kSplitSeed_of_packetCoresLBAt {C₀ : CentralNormalization (Ecurve ℓ)} {Sold Tr : Finset ℕ}
    {hstar : ℤ} (A : Selection C₀ Sold Tr hstar) (hkA : W.kfin = A.k)
    (hC : C.Lstar = C₀.Lstar) (hS : finalSupport ℓ Sold Tr hstar A.k ⊆ S) (O : Subring ℂ)
    (hodd : ∀ d : ℕ, ¬ 2 ∣ d → (d : ℂ)⁻¹ ∈ O)
    (hz : ∀ n, S0Filter S 1 n → G.P.z n ∈ O)
    (hhalf : (2 : ℂ)⁻¹ ∉ O)
    (hηO : ∀ n : ℕ, G.P.η n ∈ O)
    (hint : ∀ p : ℕ, p.Prime → p ∉ S → p.Coprime D.m₂ → jacobiSym W.kfin p = 1 →
      ∀ n, Hp (evenCoeff G) (fun n => G.P.η n) D.m₂ p n ∈ O) {B : ℕ}
    (hc : PacketCoresLBAt D G O B) : KSplitSeed W D (RevGen S G.r) := by
  have hlow := hlow_of_selection_final A hk hkA G hC hS
  refine kSplitSeed_of_singleton_trace D G O hodd hz hhalf hηO hlow
    fun p hp hpS hpM hkp => ⟨hint p hp hpS hpM hkp, ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨Q⟩ := hc p hp hpS hpM hkp
  exact Q.hpacket hpM hkp

end Source

end ZInQ.Manuscript.RC.Ms2Constituents.KSplit
