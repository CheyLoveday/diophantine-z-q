import ZInQKernel.Contrib.OneProof.GenuineSelmerW.Pin
import ZInQKernel.Contrib.OneProof.GenuineSelmerB.CoreFeed

/-!
# The base-zero leaf over the pinned package, on the package's address-0 limit chain

Manuscript `diophantine_zq.tex`, Lemma 8.11 (`ex:arith-base-zero`, tex 4330–4376) on the
inner-limit data of Lemma `ex:arith-common-coordinate` at the address `x = 0` (tex 4142–4194,
4385–4451).

`BaseZeroLeafG` uses the faithful core `BaseZeroCoreFaithful`, whose two-term model, window and
duality block are free. Here the leaf uses the restated core `BaseZeroCoreChain`, built by
`coreChainOfGenuineSR` from the package's own genuine witness `(pkg.at_ hF 0).Q` at the address
`x = 0`:

* `BaseZeroModelGW pkg hF` (definition, data): over the package's field `C.K`, the Heegner point
  and its data, the support `S` of the compact Kummer complex with its hypotheses, the central
  comparison with `K₀ = C_K ⊗ ℚ₂` for the central fibre of the package's step-0 model, the injective
  degree-one map `ι`, the retained boundary (4.5) for the package's central cycle, and
  `κ = ι ∘ ratKummer`;
* `BaseZeroModelGW.core` (definition): `coreChainOfGenuineSR` on the package's witness; its chain
  is the package's stage matrices (`core_c`), its ultrafilter the family's (`core_U`), and its limit
  coordinate at step `0` is the package's primitive coordinate `uPrimG` at `x = 0` (`core_uprim`);
* `BaseZeroModelGW.exists_regular`, `BaseZeroModelGW.uPrim_zero_of_torsion` (PROVED): Lemma 8.11
  from the package's core;
* `BaseZeroLeafGW pkg` (definition) and **`BaseZeroLeafGW.toChain`**, **`BaseZeroLeafGW.toText`**
  (PROVED): the leaf gives `BaseZeroLeafInputsChain` and the current leaf `BaseZeroLeafInputsText`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.GenuineSelmerW

open Filter NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Central ZInQ.Contrib.CloudB3RC53
  ZInQ.Contrib.CloudB3RC53.CommonCoordinate ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Uniform ZInQ.Manuscript.SelmerTwoPower
  ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.BaseZeroLimit ZInQ.Manuscript.RC.BaseZeroLeaf
  ZInQ.Manuscript.RC.CalPoint ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Manuscript.RC.CoefModules (FullTorsion)
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerB
open Classical

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **The base-zero model over the pinned package** (tex 4330–4376): at the conductor-one Heegner
point over the package's field, the remaining leaves of the restated core for the package's own
witness at `x = 0`. Kind: definition (data). -/
structure BaseZeroModelGW (pkg : GenuineSelmerPackageK W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) : Type 1 where
  /-- the conductor-one Heegner point over the package's field -/
  P : (curveOver ℓ pkg.C.K).toAffine.Point
  /-- its Heegner data -/
  heegner : HeegnerDataSqrt (Ecurve ℓ) ‹_› (W.toRCData.kfin : ℚ) pkg.C.K P
  /-- the support of the Kummer complex (tex 4005–4018) -/
  S : Set (HeightOneSpectrum (𝓞 pkg.C.K))
  /-- full `2`-power torsion over `K_S` -/
  hFull : ∀ n : ℕ, FullTorsion pkg.C.K S (curveOver ℓ pkg.C.K) (2 ^ n)
  /-- global division towers in `E(K_S)` -/
  hdiv : GlobalDivisionTowers S (curveOver ℓ pkg.C.K)
  /-- the central comparison of the package's step-0 central fibre with `K₀ = C_K ⊗ ℚ₂`
  (Lemma 8.8; tex 3952–3974, 4350–4352) -/
  central : CentralKummerDims (centralFibreOf (pkg.toGenuineSelmerPackage.at_ hF 0).Q)
    (kummerK0 ‹_› pkg.C.K S hFull)
  /-- the degree-one central comparison `ι : H¹(K₀) → ℚ₂^N` (tex 3952–3966) -/
  iota : kummerH1Q ‹_› pkg.C.K S hFull →ₗ[ℚ_[2]]
    (Fin (baseRank (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre.m0
      (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre.m1) → ℚ_[2])
  /-- it is injective -/
  hiota : Function.Injective iota
  /-- the retained boundary (4.5) at the base for the package's central cycle (tex 3912–3921) -/
  limit : InnerLimit45Base P (baseRank (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre.m0
      (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre.m1)
    (centralCycle (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre.mats (pkg.fam Co Ce F hF).U)
  /-- its Kummer comparison is `ι ∘ ratKummer` (tex 3952–3968) -/
  hkappa : ∀ R, limit.kappa R = iota (ratKummer ‹_› pkg.C.K S hFull hdiv R)

namespace BaseZeroModelGW

variable {pkg : GenuineSelmerPackageK W} {Co Ce : ℤ} {F : Family}
  {hF : W.toRCData.FinalFamilyAt Co Ce F} (M : BaseZeroModelGW pkg hF)

/-- **The restated core fed by the package's address-0 witness** (tex 4330–4376,
`coreChainOfGenuineSR`). Definition. -/
def core : BaseZeroCoreChain W.toRCData F ‹_› pkg.C.K M.P :=
  coreChainOfGenuineSR (pkg.toGenuineSelmerPackage.at_ hF 0).Q ‹_› pkg.C.K M.P M.S M.hFull
    M.hdiv M.central M.iota M.hiota M.limit M.hkappa

/-- The core's chain is the package's stage matrices at `x = 0`. PROVED (`rfl`). -/
theorem core_c : M.core.c = (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre.mats := rfl

/-- The core's ultrafilter is the family's. PROVED (`rfl`). -/
theorem core_U : M.core.U = (pkg.fam Co Ce F hF).U := rfl

/-- **The core's limit coordinate at step `0` is the package's primitive coordinate at `x = 0`**
(tex 4153, 4185–4193). PROVED (`rfl`). -/
theorem core_uprim :
    (fracChain M.core.c M.core.U).chainV
        (fracChain_holds M.core.c M.core.hU M.core.f M.core.n M.core.hs) 0 =
      (pkg.toGenuineSelmerPackage.at_ hF 0).uPrimG := rfl

/-- **Regularity at `(t)` from the package's core** (Lemma 8.11, tex 4353–4369). PROVED. -/
theorem exists_regular :
    ∃ a : LambdaT, IsTExpansion (ιF a) (W.toRCData.uPrim F 0) ∧
      ∃ (μ : (curveOver ℓ pkg.C.K).toAffine.Point →+ ℚ_[2]) (L : ℤ), L ≠ 0 ∧
        rhoT a = (L : ℚ_[2]) * μ M.P :=
  M.core.exists_regular

/-- **Lemma 8.11 at a torsion Heegner point, from the package's core** (tex 4345–4369). PROVED. -/
theorem uPrim_zero_of_torsion (hP : IsOfFinAddOrder M.P) :
    ∃ a : LambdaT, IsTExpansion (ιF a) (W.toRCData.uPrim F 0) ∧ rhoT a = 0 :=
  M.core.uPrim_zero_of_torsion hP

/-- **The restated leaf model** (definition): field `C.K`, the Heegner data, the package's core. -/
def toChain : BaseZeroLeafModelChain W.toRCData F where
  hE := ‹_›
  K := pkg.C.K
  P := M.P
  heegner := M.heegner
  core := M.core

end BaseZeroModelGW

/-- **The base-zero leaf over the pinned package** (tex 4330–4376), quantified as
`BaseZeroLeafInputsText`. Kind: definition. -/
def BaseZeroLeafGW (pkg : GenuineSelmerPackageK W) : Prop :=
  SelmerCorankOneOverK ℓ W.toRCData.kfin → AnalyticRank (Etw ℓ W.toRCData.kfin) 0 →
    ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
      Nonempty (BaseZeroModelGW pkg hF)

/-- **The leaf gives the restated leaf** `BaseZeroLeafInputsChain` (tex 4330–4376).
Kind: PROVED. -/
theorem BaseZeroLeafGW.toChain {pkg : GenuineSelmerPackageK W} (h : BaseZeroLeafGW pkg) :
    BaseZeroLeafInputsChain W.toRCData :=
  fun hSel hk Co Ce F hF => (h hSel hk Co Ce F hF).map BaseZeroModelGW.toChain

/-- **The leaf gives the current leaf** `BaseZeroLeafInputsText` (tex 4330–4376). Kind: PROVED. -/
theorem BaseZeroLeafGW.toText {pkg : GenuineSelmerPackageK W} (h : BaseZeroLeafGW pkg) :
    BaseZeroLeafInputsText W.toRCData :=
  baseZeroLeafInputsText_of_chain h.toChain

end ZInQ.Contrib.OneProof.GenuineSelmerW
