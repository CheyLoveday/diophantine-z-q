import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.Adapter
import ZInQKernel.Contrib.OneProof.Ms7E3.ConstructionG

/-!
# Clearing construction: the narrowing adapter with the widened source guard

Copies of `ClrSourceE3` (with `ofRanks` and the declarations of its namespace), `ClrBudgetE3`,
`ClrBudgetSrcE3`, `clrBudgetE3_iff`, `ClrTransportE3`, `ClrSourceE3.seed`, `ClearingInputsE3` and
`clearingConstructionLeafE3_of_inputs` from `Ms7Mx.E3.Adapter`, with the names suffixed `G` and the
source guard `hX` widened to `Ms7E3.GuardG.stageSource`. The re-basings keep the complexes, so the
widened guard transfers along them (`GuardG.stageSource_rebaseR`, `GuardG.stageSource_rebase`, from
the genuine-guard lemmas on the first disjunct).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3

open Filter
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Determinant (Lam SignGroup)
open ZInQ.Contrib.CloudB3RC53.ClearingComplex
open ZInQ.Contrib.OneProof.ClearingLeaf
open ZInQ.Contrib.OneProof.MsFamilySelmer
open ZInQ.Contrib.OneProof.Ms7E3
open ZInQ.Contrib.OneProof.Ms3Clearing
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (Ms6N ms6BlocksAt ms6Ssup)
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain (GenuineSelmerPackageE)

attribute [local instance] ms3Fintype ms3DecEq

section GuardRebase

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] {W : WData ℓ}
  {pkg : GenuineSelmerPackageE W} {Co Ce : ℤ} {F : Family} {hF : W.toRCData.FinalFamilyAt Co Ce F}
  {N : Type} [Fintype N] [DecidableEq N]

/-- The widened guard depends only on the complexes, which the group-ring re-basing keeps
(`genuineStageSource_rebaseR` on the first disjunct). PROVED. -/
theorem GuardG.stageSource_rebaseR {S : HomotopyFamilySource F.b N}
    (Wb : FullBases (MonoidAlgebra Lam (SignGroup F.b)) S.m0 S.m1 S.m2 N)
    (h : Ms7E3.GuardG.stageSource pkg hF S) :
    Ms7E3.GuardG.stageSource pkg hF (rebaseSourceR S Wb) :=
  h.imp (genuineStageSource_rebaseR Wb) id

/-- The widened guard is kept by the constant re-basing (`genuineStageSource_rebase` on the first
disjunct). PROVED. -/
theorem GuardG.stageSource_rebase {S : HomotopyFamilySource F.b N} (P : ConstBases S.m0 S.m1 S.m2)
    (h : Ms7E3.GuardG.stageSource pkg hF S) :
    Ms7E3.GuardG.stageSource pkg hF (rebaseSource S P) :=
  h.imp (genuineStageSource_rebase P) id

end GuardRebase

section Adapter

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] {W : WData ℓ}


/-- **Source data, (S1′) and Smith data** for one final family. -/
structure ClrSourceE3G (pkg : GenuineSelmerPackageE W) {Co Ce : ℤ} {F : Family}
    (hF : W.FinalFamilyAt Co Ce F) where
  /-- The auxiliary places (source data). -/
  S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers pkg.C.K))
  hdisj : Disjoint S (ZInQ.Contrib.OneProof.GenuineSelmer.graphPlaces (pkg.fam Co Ce F hF).Ψ)
  /-- The address (source data). -/
  x : Addr F.b
  /-- Places containing those dividing `6ℓ` (source data). -/
  S₆ : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers pkg.C.K))
  h6s : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers pkg.C.K),
    ((6 * ℓ : ℕ) : NumberField.RingOfIntegers pkg.C.K) ∈ v.asIdeal → v ∈ S₆
  /-- The homotopy family source (source data). -/
  src : HomotopyFamilySource F.b (Fin 2 × Ms6N pkg hF S)
  hX : Ms7E3.GuardG.stageSource pkg hF src
  hG : ∀ᶠ i in ((pkg.fam Co Ce F hF).U : Filter ℕ), i ∈ src.G
  /-- **(S1′)** Group-ring bases: the lifted graded isomorphism of Lemma 9.7. -/
  bases : FullBases (MonoidAlgebra Lam (SignGroup F.b)) src.m0 src.m1 src.m2
    (Fin 2 × Ms6N pkg hF S)
  /-- **(S1′)** The conjugate of the limit by these bases has the support form of Lemma 9.7. -/
  shape : SupportShape (conjLimR src bases (pkg.fam Co Ce F hF).U (pkg.fam Co Ce F hF).hU)
    (Equiv.refl _)
    (ms6BlocksAt pkg hF S x (ms6Ssup pkg hF S₆) fun i =>
      ms3_fullSup ((pkg.fam Co Ce F hF).Ψ.C.Sr ((pkg.fam Co Ce F hF).Ψ.r i)) S₆ h6s)
  /-- **Smith data** for the limit of the conjugated source: constant `ℤ₂` bases putting its
  central old complex in Smith form, with free cohomology generators one in degree one and one in
  degree two (tex L5377–5381, L5522–5530). Supplier-chosen; see `ClrSourceE3G.ofRanks`. -/
  smithData : ClrSmithData (familyLimit (rebaseSourceR src bases).models (pkg.fam Co Ce F hF).U
    (pkg.fam Co Ce F hF).hU) (supportBlocks_rebaseR bases shape).hY0
    (supportBlocks_rebaseR bases shape).hT0

namespace ClrSourceE3G

variable {pkg : GenuineSelmerPackageE W} {Co Ce : ℤ} {F : Family} {hF : W.FinalFamilyAt Co Ce F}

/-- **Smith data from the rank pattern**: the central old differentials of the limit of the
conjugated source have full ranks `m0, m1, m2` (tex L5377–5381: the only free cohomology
generators are one in degree one and one in degree two; tex L5522–5530: `Dⁱ = Bᵢ ⊕ Hᵢ ⊕ Eᵢ` with
`H₁, H₂` of rank one and `mᵢ = rank Eᵢ`), and the tree's `exists_central_full` then gives Smith
data. -/
def ofRanks
    (S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers pkg.C.K)))
    (hdisj : Disjoint S (ZInQ.Contrib.OneProof.GenuineSelmer.graphPlaces (pkg.fam Co Ce F hF).Ψ))
    (x : Addr F.b)
    (S₆ : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers pkg.C.K)))
    (h6s : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers pkg.C.K),
      ((6 * ℓ : ℕ) : NumberField.RingOfIntegers pkg.C.K) ∈ v.asIdeal → v ∈ S₆)
    (src : HomotopyFamilySource F.b (Fin 2 × Ms6N pkg hF S))
    (hX : Ms7E3.GuardG.stageSource pkg hF src)
    (hG : ∀ᶠ i in ((pkg.fam Co Ce F hF).U : Filter ℕ), i ∈ src.G)
    (bases : FullBases (MonoidAlgebra Lam (SignGroup F.b)) src.m0 src.m1 src.m2
      (Fin 2 × Ms6N pkg hF S))
    (shape : SupportShape (conjLimR src bases (pkg.fam Co Ce F hF).U (pkg.fam Co Ce F hF).hU)
      (Equiv.refl _)
      (ms6BlocksAt pkg hF S x (ms6Ssup pkg hF S₆) fun i =>
        ms3_fullSup ((pkg.fam Co Ce F hF).Ψ.C.Sr ((pkg.fam Co Ce F hF).Ψ.r i)) S₆ h6s))
    (ranks : RankPattern (familyLimit (rebaseSourceR src bases).models (pkg.fam Co Ce F hF).U
      (pkg.fam Co Ce F hF).hU) (supportBlocks_rebaseR bases shape).hY0
      (supportBlocks_rebaseR bases shape).hT0) : ClrSourceE3G pkg hF :=
  ⟨S, hdisj, x, S₆, h6s, src, hX, hG, bases, shape,
    Classical.choice (nonempty_clrSmithData _ _ _ ranks)⟩

variable (Z : ClrSourceE3G pkg hF)

/-- **The conjugated source**: the source re-based by the group-ring bases of (S1′). -/
def src₁ : HomotopyFamilySource F.b (Fin 2 × Ms6N pkg hF Z.S) :=
  rebaseSourceR Z.src Z.bases

/-- The support blocks of the conjugated source. -/
theorem support₁ : E3Gap_supportBlocks Z.src₁.models (pkg.fam Co Ce F hF).U
    (pkg.fam Co Ce F hF).hU (Equiv.refl _)
    (ms6BlocksAt pkg hF Z.S Z.x (ms6Ssup pkg hF Z.S₆) fun i =>
      ms3_fullSup ((pkg.fam Co Ce F hF).Ψ.C.Sr ((pkg.fam Co Ce F hF).Ψ.r i)) Z.S₆ Z.h6s) :=
  supportBlocks_rebaseR Z.bases Z.shape

/-- **The re-based source** defined by the Smith data of the conjugated source. -/
def src' : HomotopyFamilySource F.b (Fin 2 × Ms6N pkg hF Z.S) :=
  rebaseSource Z.src₁ Z.smithData.bases

/-- The support blocks of the re-based source. -/
theorem support' : E3Gap_supportBlocks Z.src'.models (pkg.fam Co Ce F hF).U
    (pkg.fam Co Ce F hF).hU (Equiv.refl _)
    (ms6BlocksAt pkg hF Z.S Z.x (ms6Ssup pkg hF Z.S₆) fun i =>
      ms3_fullSup ((pkg.fam Co Ce F hF).Ψ.C.Sr ((pkg.fam Co Ce F hF).Ψ.r i)) Z.S₆ Z.h6s) :=
  supportBlocks_rebase Z.support₁ Z.smithData.bases

/-- The Smith model of the re-based source. -/
def smith' : CentralSmithModel Z.support' := smithRebase Z.support₁ Z.smithData

end ClrSourceE3G

variable {pkg : GenuineSelmerPackageE W} {Co Ce : ℤ} {F : Family} {hF : W.FinalFamilyAt Co Ce F}

/-- The budget of the re-based model (the composite of B1, B2 and B3); it follows from (B) on the
source by `clrBudgetE3G_iff`. -/
def ClrBudgetE3G (Z : ClrSourceE3G pkg hF) (dK hK cE tK : ℕ) : Prop :=
  E3Gap_fixedFieldBudget Z.support' Z.smith' dK hK cE tK

/-- **(B)** The budget on the conjugated source: (5.7) on the cohomology of the central old
complex of the limit of `src₁`. No Smith data enters. -/
def ClrBudgetSrcE3G (Z : ClrSourceE3G pkg hF) (dK hK cE tK : ℕ) : Prop :=
  BudgetSrc (familyLimit Z.src₁.models (pkg.fam Co Ce F hF).U (pkg.fam Co Ce F hF).hU) dK hK cE tK

/-- **(B) transfers to the re-based model**, for any Smith data. -/
theorem clrBudgetE3G_iff (Z : ClrSourceE3G pkg hF) {dK hK cE tK : ℕ} :
    ClrBudgetE3G Z dK hK cE tK ↔ ClrBudgetSrcE3G Z dK hK cE tK :=
  fixedFieldBudget_rebase_iff Z.support₁ Z.smithData

/-- **(T)** The coordinate transport of the re-based source. -/
def ClrTransportE3G (Z : ClrSourceE3G pkg hF) (dK hK cE tK : ℕ) : Prop :=
  ∀ hb : ClrBudgetE3G Z dK hK cE tK,
    E3Gap_coordinateSourceG pkg hF Z.src'
      (coreOfFamilyLimit Z.support' Z.smith' hb).toIdentification.B.Δ

/-- The stage seed built from the source data and a budget proof. -/
def ClrSourceE3G.seed (Z : ClrSourceE3G pkg hF) {dK hK cE tK : ℕ}
    (hb : ClrBudgetE3G Z dK hK cE tK) : StageSeedE3G pkg hF dK hK cE tK where
  S := Z.S
  hdisj := Z.hdisj
  x := Z.x
  S₆ := Z.S₆
  h6s := Z.h6s
  src := Z.src'
  hX := GuardG.stageSource_rebase _ (GuardG.stageSource_rebaseR _ Z.hX)
  hG := Z.hG
  support := Z.support'
  smith := Z.smith'
  budget := hb

variable (pkg) in
/-- **The clearing inputs** for the budget constants `dK hK tK` and conductor `cE`. -/
def ClearingInputsE3G (cE dK hK tK : ℕ) : Prop :=
  ∀ (Co Ce : ℤ) (F : Family) (hF : W.FinalFamilyAt Co Ce F),
    ∃ Z : ClrSourceE3G pkg hF, ClrBudgetSrcE3G Z dK hK cE tK ∧ ClrTransportE3G Z dK hK cE tK

/-- **Narrowing adapter**: the clearing inputs give the clearing construction leaf. -/
theorem clearingConstructionLeafE3G_of_inputs {cE dK hK tK : ℕ}
    (H : ClearingInputsE3G pkg cE dK hK tK) : ClearingConstructionLeafE3G pkg cE :=
  ⟨dK, hK, tK, fun Co Ce F hF => by
    obtain ⟨Z, hb, hT⟩ := H Co Ce F hF
    exact ⟨Z.seed ((clrBudgetE3G_iff Z).mpr hb), hT _⟩⟩

end Adapter

end ZInQ.Contrib.OneProof.Ms7Mx.E3
