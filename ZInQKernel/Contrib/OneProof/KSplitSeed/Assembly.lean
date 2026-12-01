import ZInQKernel.Contrib.OneProof.KSplitSeed.OldUnit
import ZInQKernel.Contrib.OneProof.KSplitSeed.OldPairs
import ZInQKernel.Contrib.OneProof.AddressLeaf.Reduction

/-!
# The `K`-split seed from the selected companion and explicit packet inputs

`kSplitSeed_of_packets` gives `KSplitSeed W D (RevGen S G.r)` from a coefficient ring `O`, four
ring conditions, the transported lower bound `hlow`, the integrality `hint` of the singleton
divisions and a `MatchedPacket` at every tested prime. Here:

* `hlow` is PROVED from a `CompanionUnit.Selection` whose companion IS the data's companion
  (`W.kfin = A.k`) and a support containing its `finalSupport` (`hlow_of_selection_final`).
* the field `old` of each packet is PROVED from good old pairs spanning the old coordinates and
  a faithful active Fourier expansion (`oldBlockCubic_stage`).

The remaining inputs are collected in `PacketInputs` (one tested prime) and `SeedInputs` (one
transported source), each field classified as

* (K) kernel: a statement about the given objects with no external content, not supplied by
  the present API;
* (P) printed: content of Carayol 1986, Théorème A, pp. 409–411, or Casselman 1973, Theorem 1,
  pp. 302–306 (see `KSplitSeed.Leaves`; both UNREAD), read on the actual model;
* (M) manuscript-only: an identification made only in the manuscript, App F/G (the realization
  of the transported source in weight two, tex 9541–9654, 10288–10481).

Results:
* `PacketInputs.toMatchedPacket` (PROVED);
* `kSplitSeed_of_selection` (PROVED): the seed from the selection and `SeedInputs`;
* `evenSeed_of_selection`, `evenInputs_of_selection` (PROVED): the even inputs of the address
  leaf for every transported source normalized like `W`;
* `postAddress_of_selection` (PROVED): `post.address` from the inputs of `postAddress_of_models`
  with the seed replaced by the selection and `SeedInputs`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.KSplitSeedDischarge

open ZInQ.Manuscript ZInQ.Contrib.CloudB3RC53
open Finset AppE EvenReading AddressGenuine Wiring PrintsAnalytic PrintsArith O12Local
open O12Eisenstein ZInQ.Manuscript.RC.Even KSplit KSplitSeed KsplitHpacket
open ZInQ.Manuscript.RC.CompanionUnit ZInQ.Manuscript.RC.AddressLeaf
open ZInQ.Contrib.CloudB3RC53.CoefficientDictionary

section Source

variable {ℓ : ℕ} {W : WData ℓ} (D : LabelData W)
variable {C : CentralNormalization (Ecurve ℓ)} {hk : W.kfin < 0} {S : Finset ℕ}
variable (G : GenuineEvenSource C hk S)

/-- **The inputs of one matched packet**, with the old field replaced by good old pairs.
Classification of the fields:

* `X`, `A`, `P`, `ι`, `stage` (M; `P` exists by `O12.localPair_exists`): the weight-two
  constituent model of the transported source with its Fourier data and the singleton stage,
  tex 9541–9654, 9799–9864. The ramified eigenlines inside `stage` are (P), Carayol 1986
  Théorème A with Casselman 1973 Theorem 1.
* `faithful` (M): the active space is determined by its Fourier coefficients.
* `oldSpan` (P, M): the old coordinates are spanned by the two degeneracy copies of lower-level
  factors (Casselman 1973 Theorem 1 at level exponent one), each with trivial inertia, trace
  `a_p` and determinant `p χ_p` at a Frobenius lift (Carayol 1986 Théorème A); the transfer to
  the model is (M), tex 9754–9797.
* `shift` (M): the operator shifts the Fourier coefficients at `p` and `p²`, tex 9844–9854.
* `zeroIndex`, `blocks` (M): the three-block realization of the singleton form, tex
  10338–10344.
* `j`, `modulus`, `χ`, `det`, `χ_mem` (P, M): the determinant characters at the lift; by
  `determinantAt_of_frobenius` the good-prime formula (P, Carayol) and continuity (K) suffice;
  `χ_mem` is a ring condition (K), tex 10355–10379.
* `avoid`, `E`, `finite`, `htr` (M): the modulo-two trace at `p²` descends to a finite
  extension, tex 10437–10441.
* `hhecke` (P, M): at good Frobenius elements the trace reads the singleton coefficient at
  `p² q` (Carayol at the good prime `q` with the Hecke reading), tex 10326–10333. -/
structure PacketInputs (O : Subring ℂ) (B p : ℕ) [Fact p.Prime] where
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

/-- **The matched packet of the inputs** (PROVED; the old field by `oldBlockCubic_stage`). -/
def PacketInputs.toMatchedPacket {O : Subring ℂ} {B p : ℕ} [Fact p.Prime]
    (Q : PacketInputs D G O B p) : MatchedPacket D G O B p where
  X := Q.X
  A := Q.A
  P := Q.P
  ι := Q.ι
  packet :=
    { stage := Q.stage
      old := oldBlockCubic_stage Q.stage Q.faithful Q.oldSpan
      shift := Q.shift
      zeroIndex := Q.zeroIndex
      blocks := Q.blocks
      j := Q.j
      modulus := Q.modulus
      modulus_ne := Q.modulus_ne
      χ := Q.χ
      det := Q.det
      χ_mem := Q.χ_mem }
  avoid := Q.avoid
  E := Q.E
  finite := Q.finite
  htr := Q.htr
  hhecke := Q.hhecke

variable (D G)

/-- **The remaining inputs of the seed for one transported source.** The coefficient ring `O`
and its conditions `hodd`, `hz`, `hhalf`, `hηO` (M with (K) checks: the place above two and
the phase and character values of the source, tex 10319–10325), the integrality `hint` of the
singleton divisions (M, tex 10338–10344) and the packet inputs at every tested prime. -/
structure SeedInputs (B : ℕ) where
  O : Subring ℂ
  hodd : ∀ d : ℕ, ¬ 2 ∣ d → (d : ℂ)⁻¹ ∈ O
  hz : ∀ n, S0Filter S 1 n → G.P.z n ∈ O
  hhalf : (2 : ℂ)⁻¹ ∉ O
  hηO : ∀ n : ℕ, G.P.η n ∈ O
  hint : ∀ p : ℕ, ∀ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩
    p ∉ S → p.Coprime D.m₂ → jacobiSym W.kfin p = 1 →
    ∀ n, Hp (evenCoeff G) (fun n => G.P.η n) D.m₂ p n ∈ O
  packets : ∀ p : ℕ, ∀ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩
    p ∉ S → p.Coprime D.m₂ → jacobiSym W.kfin p = 1 →
    Nonempty (PacketInputs D G O B p)

/-- **The `K`-split seed from the selected companion** (PROVED). The companion of the data is
the one chosen by the selection `A` (`W.kfin = A.k`); the normalizations of `A` and of `G`
share `L_*`; the support of `G` contains `finalSupport`. With the seed inputs, `hlow` comes from
`CompanionOldUnit A.old A.k` (`hlow_of_selection_final`) and the old packet fields from the
good old pairs. -/
theorem kSplitSeed_of_selection {C₀ : CentralNormalization (Ecurve ℓ)} {Sold Tr : Finset ℕ}
    {hstar : ℤ} (A : Selection C₀ Sold Tr hstar) (hkA : W.kfin = A.k)
    (hC : C.Lstar = C₀.Lstar) (hS : finalSupport ℓ Sold Tr hstar A.k ⊆ S) {B : ℕ}
    (Q : SeedInputs D G B) : AddressGenuine.KSplitSeed W D (RevGen S G.r) := by
  refine kSplitSeed_of_packets (B := B) D G Q.O Q.hodd Q.hz Q.hhalf Q.hηO
    (hlow_of_selection_final A hk hkA G hC hS) Q.hint ?_
  intro p hp
  let : Fact p.Prime := ⟨hp⟩
  intro hpS hpM hkp
  exact (Q.packets p hp hpS hpM hkp).map PacketInputs.toMatchedPacket

end Source

/-! ## The even inputs of the address leaf -/

section Address

variable {ℓ : ℕ} {W : WData ℓ}

/-- **The seed for every transported source on `T` normalized like `W`** (PROVED). -/
theorem evenSeed_of_selection (I : CoordInputs W) {C₀ : CentralNormalization (Ecurve ℓ)}
    {Sold Tr : Finset ℕ} {hstar : ℤ} (A : Selection C₀ Sold Tr hstar) (hkA : W.kfin = A.k)
    (hC₀ : C₀.Lstar = W.Lstar) (hS : finalSupport ℓ Sold Tr hstar A.k ⊆ I.T) {B : ℕ}
    (hQ : ∀ (C : CentralNormalization (Ecurve ℓ)) (hk : W.kfin < 0)
      (G : GenuineEvenSource C hk I.T), C.Lstar = W.Lstar →
        Nonempty (SeedInputs I.labelData G B)) :
    ∀ (C : CentralNormalization (Ecurve ℓ)) (hk : W.kfin < 0)
      (G : GenuineEvenSource C hk I.T), C.Lstar = W.Lstar →
        AddressGenuine.KSplitSeed W I.labelData (RevGen I.T G.r) := by
  intro C hk G hC
  obtain ⟨Q⟩ := hQ C hk G hC
  exact kSplitSeed_of_selection I.labelData G A hkA (hC.trans hC₀.symm) hS Q

/-- For data whose support is the even label support and equals `finalSupport`, the support
condition of the selection holds (PROVED). -/
theorem finalSupport_subset_T (I : CoordInputs W) {Sold Tr : Finset ℕ} {hstar k : ℤ}
    (hT : I.T = W.S) (hS : W.S = finalSupport ℓ Sold Tr hstar k) :
    finalSupport ℓ Sold Tr hstar k ⊆ I.T := by
  rw [hT, hS]

/-- **`EvenInputs` from the even density models, the selection and the seed inputs**
(PROVED). -/
theorem evenInputs_of_selection (I : CoordInputs W) {C₀ : CentralNormalization (Ecurve ℓ)}
    {Sold Tr : Finset ℕ} {hstar : ℤ} (A : Selection C₀ Sold Tr hstar) (hkA : W.kfin = A.k)
    (hC₀ : C₀.Lstar = W.Lstar) (hS : finalSupport ℓ Sold Tr hstar A.k ⊆ I.T) {B : ℕ}
    (hmodels : ∀ (C : CentralNormalization (Ecurve ℓ)) (hk : W.kfin < 0)
      (G : GenuineEvenSource C hk I.T), C.Lstar = W.Lstar →
        EvenDensityModels W I.labelData (RevGen I.T G.r))
    (hQ : ∀ (C : CentralNormalization (Ecurve ℓ)) (hk : W.kfin < 0)
      (G : GenuineEvenSource C hk I.T), C.Lstar = W.Lstar →
        Nonempty (SeedInputs I.labelData G B)) :
    EvenInputs I := fun C hk G hC =>
  ⟨hmodels C hk G hC, evenSeed_of_selection I A hkA hC₀ hS hQ C hk G hC⟩

/-- **`post.address` from the selected companion** (PROVED): `postAddress_of_models` with its
even inputs given by the even density models and, through `evenInputs_of_selection`, by the
selection `A` (whose companion is `W.kfin`) and the seed inputs. -/
theorem postAddress_of_selection (hWN : WaldspurgerNonvanishing)
    (hW : WaldspurgerCor2) (hR : RamseyAlgebraicModel) (hB : PoleS12.BCDTThmA)
    (hH : HasseConvergence) (hLS : Nonvanishing.FromRC8.LevelSupport)
    (hℓ : 0 < ℓ) (hSt : StageSupport W) (hcomp : CompanionLeaf W) (J : OddStagedInstance W)
    (hJB : W.S ⊆ J.B) (hN : LstarNormalized W.toRCData)
    (hodd : ∀ hU : ¬ W.OddEmptyUnit,
      OddDensityModels W (CoordInputs.ofStaged hℓ hSt hcomp hU J hJB).labelData)
    {C₀ : CentralNormalization (Ecurve ℓ)} {Sold Tr : Finset ℕ} {hstar : ℤ}
    (A : Selection C₀ Sold Tr hstar) (hkA : W.kfin = A.k) (hC₀ : C₀.Lstar = W.Lstar)
    (hS : ∀ hU : ¬ W.OddEmptyUnit,
      finalSupport ℓ Sold Tr hstar A.k ⊆ (CoordInputs.ofStaged hℓ hSt hcomp hU J hJB).T)
    (hmodels : ∀ hU : ¬ W.OddEmptyUnit, ∀ (C : CentralNormalization (Ecurve ℓ))
      (hk : W.kfin < 0) (G : GenuineEvenSource C hk (CoordInputs.ofStaged hℓ hSt hcomp hU J hJB).T),
      C.Lstar = W.Lstar → EvenDensityModels W (CoordInputs.ofStaged hℓ hSt hcomp hU J hJB).labelData
        (RevGen (CoordInputs.ofStaged hℓ hSt hcomp hU J hJB).T G.r))
    {Bp : ℕ}
    (hQ : ∀ hU : ¬ W.OddEmptyUnit, ∀ (C : CentralNormalization (Ecurve ℓ))
      (hk : W.kfin < 0) (G : GenuineEvenSource C hk (CoordInputs.ofStaged hℓ hSt hcomp hU J hJB).T),
      C.Lstar = W.Lstar →
        Nonempty (SeedInputs (CoordInputs.ofStaged hℓ hSt hcomp hU J hJB).labelData G Bp)) :
    ¬ W.OddEmptyUnit → AddressDensityLeaf W :=
  postAddress_of_models hWN hW hR hB hH hLS hℓ hSt hcomp J hJB hN hodd fun hU =>
    evenInputs_of_selection _ A hkA hC₀ (hS hU) (hmodels hU) (hQ hU)

end Address

end ZInQ.Manuscript.RC.KSplitSeedDischarge
