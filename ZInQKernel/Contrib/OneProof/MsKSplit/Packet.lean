import ZInQKernel.Contrib.OneProof.MsKSplit.Seed

/-!
# The packet inputs over the coefficient ring

Over `coefRing` the field `χ_mem` of `PacketInputs` holds for every Dirichlet character
(`dirichletGalois_mem_coefRing`, PROVED: its values are roots of unity). `PacketCore` is
`PacketInputs` without that field; `PacketCore.toPacketInputs` (PROVED) restores it.

`kSplitSeed_of_packetCores` (PROVED): the `K`-split seed from the selection and a `PacketCore`
at every fresh `K`-split prime. The packet cores are the remaining manuscript content.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.MsKSplit

open ZInQ.Manuscript ZInQ.Contrib.CloudB3RC53
open Finset AppE EvenReading AddressGenuine Wiring PrintsAnalytic PrintsArith O12Local
open O12Eisenstein ZInQ.Manuscript.RC.Even KSplit KSplitSeed KsplitHpacket
open ZInQ.Manuscript.RC.CompanionUnit ZInQ.Manuscript.RC.AddressLeaf
open ZInQ.Manuscript.RC.KSplitSeedDischarge
open ZInQ.Contrib.CloudB3RC53.CoefficientDictionary

/-- The values of the Galois character of a Dirichlet character lie in the coefficient ring
under any embedding (PROVED). -/
theorem dirichletGalois_mem_coefRing {K : Type*} [Field K] (ι : K →+* ℂ) {m : ℕ} [NeZero m]
    (χ : DirichletCharacter K m) (g : GalQ) : ι (dirichletGalois χ g : K) ∈ coefRing := by
  refine coefRing_of_pow_eq_one (n := Fintype.card (ZMod m)ˣ) Fintype.card_ne_zero ?_
  rw [← map_pow, ← Units.val_pow_eq_pow_val, dirichletGalois, MonoidHom.comp_apply, ← map_pow,
    pow_card_eq_one, map_one, Units.val_one, map_one]

section Source

variable {ℓ : ℕ} {W : WData ℓ} (D : LabelData W)
variable {C : CentralNormalization (Ecurve ℓ)} {hk : W.kfin < 0} {S : Finset ℕ}
variable (G : GenuineEvenSource C hk S)

/-- `PacketInputs` over `coefRing` without the field `χ_mem`. -/
structure PacketCore (B p : ℕ) [Fact p.Prime] where
  X : GaloisConstituentModel D.T₂ (RevGen S G.r) (apk W) B (typChar D.m₂)
  A : O12.FourierData X
  P : O12.LocalPair p
  ι : X.K →+* ℂ
  stage : Stage A ({p} : Finset ℕ) P (Fact.out : p.Prime).ne_zero
  faithful : ∀ v w : X.I → X.K, SupportedOn (stageBlocks stage).active v →
    SupportedOn (stageBlocks stage).active w →
    (∀ n : O12.PosIndex, X.coefK v (A.index n) = X.coefK w (A.index n)) → v = w
  oldSpan : ∀ v : X.I → X.K, SupportedOn (OldCoordinates (stageBlocks stage)) v →
    v ∈ Submodule.span X.K
      {w | ∃ Q : GoodOldPair (stageBlocks stage) A (Fact.out : p.Prime).ne_zero,
        w = Q.g ∨ w = Q.vg}
  shift : UpShift A (stageBlocks stage) (Fact.out : p.Prime).ne_zero
  zeroIndex : X.C
  blocks : BlockRealization A zeroIndex ι (evenCoeff G) (fun n => G.P.η n) D.m₂ p
  j : ℤ_[2] →+* X.K
  modulus : ℕ
  modulus_ne : NeZero modulus
  χ : DirichletCharacter X.K modulus
  det : letI : NeZero modulus := modulus_ne
    DeterminantAt P j (dirichletGalois χ) blocks.blockB blocks.blockOne blocks.blockP
  avoid : Finset ℕ
  E : IntermediateField ℚ PrintsArith.Qbar
  finite : FiniteDimensional ℚ E
  htr : ∀ g : GalQ, (∀ x ∈ E, g x = P.φ x) →
    InTwoO coefRing.toSubring (traceFourier (p := p) A zeroIndex ι P.φ (p ^ 2) -
      traceFourier (p := p) A zeroIndex ι g (p ^ 2))
  hhecke : ∀ q : ℕ, q.Prime → q.Coprime D.m₂ → q ∉ avoid → q ≠ p →
    ∀ g : GalQ, IsFrobAt g q →
      traceFourier (p := p) A zeroIndex ι g (p ^ 2) =
        thetaMul (Hp (evenCoeff G) (fun n => G.P.η n) D.m₂ p) (p ^ 2 * q)

variable {D G}

/-- **The packet inputs of a core** (PROVED; `χ_mem` by `dirichletGalois_mem_coefRing`). -/
def PacketCore.toPacketInputs {B p : ℕ} [Fact p.Prime] (Q : PacketCore D G B p) :
    PacketInputs D G coefRing.toSubring B p where
  X := Q.X
  A := Q.A
  P := Q.P
  ι := Q.ι
  stage := Q.stage
  faithful := Q.faithful
  oldSpan := Q.oldSpan
  shift := Q.shift
  zeroIndex := Q.zeroIndex
  blocks := Q.blocks
  j := Q.j
  modulus := Q.modulus
  modulus_ne := Q.modulus_ne
  χ := Q.χ
  det := Q.det
  χ_mem := by
    let : NeZero Q.modulus := Q.modulus_ne
    exact dirichletGalois_mem_coefRing Q.ι Q.χ Q.P.φ
  avoid := Q.avoid
  E := Q.E
  finite := Q.finite
  htr := Q.htr
  hhecke := Q.hhecke

variable (D G)

/-- **The remaining manuscript content, reduced**: a packet core at every fresh `K`-split
prime. -/
def PacketCores (B : ℕ) : Prop :=
  ∀ p : ℕ, ∀ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩
    p ∉ S → p.Coprime D.m₂ → jacobiSym W.kfin p = 1 → Nonempty (PacketCore D G B p)

theorem packetModels_of_cores {B : ℕ} (h : PacketCores D G B) : PacketModels D G B := by
  intro p hp
  let : Fact p.Prime := ⟨hp⟩
  intro hpS hpM hkp
  exact (h p hp hpS hpM hkp).map PacketCore.toPacketInputs

/-- **The `K`-split seed from the selection and the packet cores** (PROVED). -/
theorem kSplitSeed_of_packetCores {C₀ : CentralNormalization (Ecurve ℓ)} {Sold Tr : Finset ℕ}
    {hstar : ℤ} (A : Selection C₀ Sold Tr hstar) (hkA : W.kfin = A.k)
    (hC : C.Lstar = C₀.Lstar) (hS : finalSupport ℓ Sold Tr hstar A.k ⊆ S)
    (hSp : ∀ q ∈ S, q.Prime) (hM : ∀ q, q.Prime → (q ∣ D.m₂ ↔ q ∈ S)) {B : ℕ}
    (h : PacketCores D G B) : KSplitSeed W D (RevGen S G.r) :=
  kSplitSeed_of_packetModels D G A hkA hC hS hSp hM (packetModels_of_cores D G h)

end Source

end ZInQ.Manuscript.RC.MsKSplit
