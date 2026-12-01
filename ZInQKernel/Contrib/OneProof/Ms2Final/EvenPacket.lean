import ZInQKernel.Contrib.OneProof.Ms2Final.Even

/-!
# Lane N11, group B: the packet cores with the determinant from good Frobenius elements

The field `det : DeterminantAt …` of `MsKSplit.PacketCore` (the determinant characters at the
lift `P.φ`, tex 10355–10379) is obtained by `determinantAt_of_frobenius` (PROVED) from the
determinant formula at arithmetic Frobenius elements outside a finite set (PRINT: Carayol 1986,
Théorème A, determinant at a good prime) and continuity in a Hausdorff topology of the
coefficient field (GLUE).

* `Even2PacketCoreF`: `PacketCore` with `det` replaced by those inputs;
* `Even2PacketCoreF.toPacketCore` (PROVED, definition);
* `Even2PacketCoresF`, `even2_packetCores_of_F` (PROVED);
* `even2_seeds_F` (PROVED): the field `seeds` of `PostLeavesMSGS` from them.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Final

open NumberField
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.AddressGenuine
open ZInQ.Manuscript.RC.KSplitSeedDischarge
open ZInQ.Manuscript.RC.CompanionUnit (Selection finalSupport)
open ZInQ.Manuscript.RC.Even (CentralNormalization)
open ZInQ.Manuscript.RC.EvenReading (GenuineEvenSource RevGen)
open ZInQ.Manuscript.RC.KSplit ZInQ.Manuscript.RC.KSplitSeed ZInQ.Manuscript.RC.KsplitHpacket
open ZInQ.Manuscript.RC.O12Local ZInQ.Manuscript.RC.O12Eisenstein
open ZInQ.Manuscript.RC.PrintsArith
open ZInQ.Manuscript.RC.MsKSplit
open ZInQ.Contrib.CloudB3RC53.CoefficientDictionary

section Source

variable {ℓ : ℕ} {W : WData ℓ} (D : LabelData W)
variable {C : CentralNormalization (Ecurve ℓ)} {hk : W.kfin < 0} {S : Finset ℕ}
variable (G : GenuineEvenSource C hk S)

/-- **`PacketCore` with the determinant at the lift replaced by the determinant at good
Frobenius elements and continuity** (the fields before `j` as in `PacketCore`; `topK`, `t2K`,
`hdet`, `hc₁`, `hcₚ`: a Hausdorff topology of the coefficient field in which the determinants
and the three character formulas are continuous, GLUE; `detAvoid`, `hB`, `hOne`, `hP`: the
determinant formulas at arithmetic Frobenius elements outside a finite set, PRINT Carayol 1986,
Théorème A, on the actual model). Kind: definition (data). -/
structure Even2PacketCoreF (B p : ℕ) [Fact p.Prime] where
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
  /-- a Hausdorff topology of the coefficient field -/
  topK : TopologicalSpace X.K
  t2K : @T2Space X.K topK
  /-- the finite set of excluded primes of the determinant formula -/
  detAvoid : Finset ℕ
  hdet : ∀ i, @Continuous _ _ _ topK fun g => (↑(X.ρ i g) : Matrix (Fin 2) (Fin 2) X.K).det
  hc₁ : letI : NeZero modulus := modulus_ne
    @Continuous _ _ _ topK fun g => (weightTwist j g : X.K) * (dirichletGalois χ g : X.K)
  hcₚ : letI : NeZero modulus := modulus_ne
    @Continuous _ _ _ topK fun g =>
      (weightTwist j g : X.K) * (dirichletGalois χ g : X.K) * positivePrimeSign X.K p g
  hB : letI : NeZero modulus := modulus_ne
    ∀ i ∈ blocks.blockB.support, ∀ g q, q.Prime → q ∉ detAvoid → IsFrobAt g q →
      (↑(X.ρ i g) : Matrix (Fin 2) (Fin 2) X.K).det =
        (weightTwist j g : X.K) * (dirichletGalois χ g : X.K) * positivePrimeSign X.K p g
  hOne : letI : NeZero modulus := modulus_ne
    ∀ i ∈ blocks.blockOne.support, ∀ g q, q.Prime → q ∉ detAvoid → IsFrobAt g q →
      (↑(X.ρ i g) : Matrix (Fin 2) (Fin 2) X.K).det =
        (weightTwist j g : X.K) * (dirichletGalois χ g : X.K)
  hP : letI : NeZero modulus := modulus_ne
    ∀ i ∈ blocks.blockP.support, ∀ g q, q.Prime → q ∉ detAvoid → IsFrobAt g q →
      (↑(X.ρ i g) : Matrix (Fin 2) (Fin 2) X.K).det =
        (weightTwist j g : X.K) * (dirichletGalois χ g : X.K) * positivePrimeSign X.K p g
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

/-- **The packet core** (PROVED, definition; `det` by `determinantAt_of_frobenius`). -/
def Even2PacketCoreF.toPacketCore {B p : ℕ} [Fact p.Prime] (Q : Even2PacketCoreF D G B p) :
    PacketCore D G B p where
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
  det := by
    let : NeZero Q.modulus := Q.modulus_ne
    let := Q.topK
    have := Q.t2K
    exact determinantAt_of_frobenius Q.detAvoid Q.hdet Q.hc₁ Q.hcₚ Q.hB Q.hOne Q.hP
  avoid := Q.avoid
  E := Q.E
  finite := Q.finite
  htr := Q.htr
  hhecke := Q.hhecke

variable (D G)

/-- The reduced packet content at every fresh `K`-split prime. -/
def Even2PacketCoresF (B : ℕ) : Prop :=
  ∀ p : ℕ, ∀ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩
    p ∉ S → p.Coprime D.m₂ → jacobiSym W.kfin p = 1 → Nonempty (Even2PacketCoreF D G B p)

/-- **The packet cores from the reduced packets** (PROVED). -/
theorem even2_packetCores_of_F {B : ℕ} (h : Even2PacketCoresF D G B) : PacketCores D G B := by
  intro p hp
  let : Fact p.Prime := ⟨hp⟩
  intro hpS hpM hkp
  exact (h p hp hpS hpM hkp).map Even2PacketCoreF.toPacketCore

end Source

section Post

variable {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} (hK : KSpec kSel) {ℓ : ℕ} {h δ : ℤ}

/-- **The field `seeds` of `PostLeavesMSGS` from the reduced packets** (PROVED). -/
theorem even2_seeds_F (hℓ : 0 < ℓ)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (J : OddStagedInstance ((canonDataK D kSel ℓ h).withChoices h δ))
    (hJB : supportOfK kSel ℓ h ⊆ J.B) {C₀ : CentralNormalization (Ecurve ℓ)}
    {Sold Tr : Finset ℕ} {hstar : ℤ} (A : Selection C₀ Sold Tr hstar)
    (hkA : ((canonDataK D kSel ℓ h).withChoices h δ).kfin = A.k)
    (hS : finalSupport ℓ Sold Tr hstar A.k ⊆ supportOfK kSel ℓ h) (Bp : ℕ)
    (hpf : ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
      (G : GenuineEvenSource C₀ hk (canonCoordInputsK D hK hℓ companion hodd J hJB).T),
      Even2PacketCoresF (canonCoordInputsK D hK hℓ companion hodd J hJB).labelData G Bp) :
    ∀ (hk : ((canonDataK D kSel ℓ h).withChoices h δ).kfin < 0)
      (G : GenuineEvenSource C₀ hk (canonCoordInputsK D hK hℓ companion hodd J hJB).T),
        Nonempty (SeedInputs (canonCoordInputsK D hK hℓ companion hodd J hJB).labelData G Bp) :=
  even2_seeds hK hℓ hodd companion J hJB A hkA hS Bp fun hk G =>
    even2_packetCores_of_F _ G (hpf hk G)

end Post

end ZInQ.Contrib.OneProof.Ms2Final
