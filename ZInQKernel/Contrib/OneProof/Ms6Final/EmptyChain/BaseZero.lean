import ZInQKernel.Contrib.OneProof.Ms6Final.EmptyChain.Package
import ZInQKernel.Contrib.OneProof.MsHeegnerStages.BaseZeroStaged

/-!
# Base zero over the slot: the address `0` with or without a chain

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-base-zero` (tex 4330–4376) with the retained
boundary (4.5) of Lemma `ex:arith-central-specialization` (tex 3895–3968) on the stage models of
the address `x = 0` (Lemma `ex:limits-inner-limit`, tex 4391–4451); tex 4150 (no chain when
`U_x = ∅`).

The base address `0` of a final family has every prime unused, so it has a chain exactly when the
family has a prime; at the final family with no primes it is a no-chain address. The proof of
base zero in the text uses "the actual finite free primitive complex and its retained class and
functional" at the base, i.e. the limit model of the start, and the boundary (4.5) on its stage
models. The tree's restated core `MsHeegnerStages.BaseZeroCoreStaged` asks exactly that: a matrix
chain with its identities, `hprim`, the Kummer comparison and the stages of (4.5) on that chain;
it mentions no presentation. Here it is fed by the inner-limit datum of the slot at `0`:

* `BaseZeroSlotModel C L` (data): the fields of `MsHeegnerStages.BaseZeroModelGS` with the chain of
  the inner-limit datum `L` of the address `0` (in the no-chain case the model of `C_∅` over the
  text's support, no pad) in place of the package's address-0 chain;
* `BaseZeroSlotModel.toCore`, `.toStaged` (definitions); `BaseZeroSlotModel.uPrim_zero_of_torsion`
  (PROVED: Lemma 8.11 at a torsion point);
* **`BaseZeroLeafE pkg`** (definition, Prop) and **`BaseZeroLeafE.toText`** (PROVED): the leaf
  `base_zero` of the assembly;
* `baseZeroSlotModel_of_GS` (definition): the original model over a pinned package gives the slot
  model at the chain slot of its address `0` (so the original leaf `BaseZeroInputs4`, through its
  PROVED adapter `toO.toModel`, gives the new one wherever a package exists).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms6Final.EmptyChain

open Matrix Filter NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Uniform
  ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.BaseZeroLimit ZInQ.Manuscript.RC.BaseZeroAssembly
  ZInQ.Manuscript.RC.BaseZeroLeaf ZInQ.Manuscript.RC.CalPoint ZInQ.Contrib.CloudB3RC53.Torsion
  ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.OneProof.GenuineSelmerB
open ZInQ.Manuscript.RC.Limits (stageIdeal MilneADT_I_2_8 ulimVec ulimMat)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.CoefModules (FullTorsion)
open ZInQ.Contrib.OneProof.MsHeegnerStages
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain
open Classical

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic]

/-- **The base-zero model on the inner-limit datum of the address `0`** (tex 4330–4376,
3895–3968, 4391–4451): the conductor-one Heegner point over the coefficient field, its Heegner
data, the Kummer complex, the central comparison of the step-0 central fibre of the datum's chain,
`ι`, the stages of (4.5) on the datum's own stage models and the class-level Kummer comparison.
In the no-chain case the chain is the limit model of `C_∅` over the text's support (no pad).
Kind: definition (data). -/
structure BaseZeroSlotModel {D : RCData ℓ} {F : Family} (C : TateCoef (Ecurve ℓ))
    {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite}
    (L : CommonCoordinateLimitSTE C D F 0 U hU) : Type 1 where
  /-- the conductor-one Heegner point over the coefficient field -/
  P : (curveOver ℓ C.K).toAffine.Point
  /-- its Heegner data -/
  heegner : HeegnerDataSqrt (Ecurve ℓ) ‹_› (D.kfin : ℚ) C.K P
  /-- the support of the Kummer complex (tex 4005–4018) -/
  S : Set (HeightOneSpectrum (𝓞 C.K))
  /-- full `2`-power torsion over `K_S` -/
  hFull : ∀ n : ℕ, FullTorsion C.K S (curveOver ℓ C.K) (2 ^ n)
  /-- global division towers in `E(K_S)` -/
  hdiv : GlobalDivisionTowers S (curveOver ℓ C.K)
  /-- the central comparison of the step-0 central fibre with `K₀` (Lemma 8.8) -/
  central : CentralKummerDims (fourMap rhoT (baseCx L.c hU L.f L.ps.length L.hs))
    (kummerK0 ‹_› C.K S hFull)
  /-- the degree-one central comparison `ι : H¹(K₀) → ℚ₂^{cD1}` (tex 3952–3966) -/
  iota : kummerH1Q ‹_› C.K S hFull →ₗ[ℚ_[2]] (cD1 L.m0 L.m1 0 → ℚ_[2])
  /-- its values are central cycles -/
  hcyc : ∀ x, (fourMap rhoT (baseCx L.c hU L.f L.ps.length L.hs)).d1 *ᵥ iota x = 0
  /-- it is injective into the central cohomology -/
  hiota : ∀ x, (∃ w, iota x = (fourMap rhoT (baseCx L.c hU L.f L.ps.length L.hs)).d0 *ᵥ w) →
    x = 0
  /-- the retained boundaries (4.5) on the datum's own stage models -/
  stages : PackageStages45 L.c U P
  /-- the limit Kummer coordinates of `P` represent `ι(c_K(P))` up to a central boundary -/
  hkappa : ∃ w : Fin L.m0 → ℚ_[2], toQ (ulimVec U stages.jay) =
    iota (ratKummer ‹_› C.K S hFull hdiv P) +
      (fourMap rhoT (baseCx L.c hU L.f L.ps.length L.hs)).d0 *ᵥ w

namespace BaseZeroSlotModel

variable {D : RCData ℓ} {F : Family} {C : TateCoef (Ecurve ℓ)} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ cofinite} {L : CommonCoordinateLimitSTE C D F 0 U hU}
  (M : BaseZeroSlotModel C L)

/-- **The restated core of the tree fed by the inner-limit datum** (tex 4330–4376). Definition. -/
def toCore : BaseZeroCoreStaged D F ‹_› C.K M.P where
  m0 := L.m0
  m1 := L.m1
  m2 := L.m2
  c := L.c
  U := U
  hU := hU
  f := L.f
  n := L.ps.length
  hs := L.hs
  hprim := L.hprim
  S := M.S
  hFull := M.hFull
  hdiv := M.hdiv
  central := M.central
  iota := M.iota
  hcyc := M.hcyc
  hiota := M.hiota
  stages := M.stages
  hkappa := M.hkappa

/-- **Lemma 8.11 at a torsion Heegner point on the datum's own stages** (tex 4345–4369). PROVED. -/
theorem uPrim_zero_of_torsion (hP : IsOfFinAddOrder M.P) :
    ∃ a : LambdaT, IsTExpansion (ιF a) (D.uPrim F 0) ∧ rhoT a = 0 :=
  M.toCore.uPrim_zero_of_torsion hP

/-- The restated leaf model of the tree (definition). -/
def toStaged : BaseZeroLeafModelStaged D F where
  hE := ‹_›
  K := C.K
  P := M.P
  heegner := M.heegner
  core := M.toCore

end BaseZeroSlotModel

section Package

variable {W : WData ℓ}

/-- **The base-zero leaf over the package with the slot** (tex 4330–4376): under the rank
hypotheses, at every final family, the base-zero model on the inner-limit datum of the slot at the
address `0`. Kind: definition. -/
def BaseZeroLeafE (pkg : GenuineSelmerPackageE W) : Prop :=
  SelmerCorankOneOverK ℓ W.toRCData.kfin → AnalyticRank (Etw ℓ W.toRCData.kfin) 0 →
    ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
      Nonempty (BaseZeroSlotModel pkg.C ((pkg.fam Co Ce F hF).addr 0).toLimitSTE)

/-- **The leaf gives the current leaf** `BaseZeroLeafInputsText` (tex 4330–4376), through the tree's
restated core (`baseZeroLeafInputsText_of_staged`). PROVED. -/
theorem BaseZeroLeafE.toText {pkg : GenuineSelmerPackageE W} (h : BaseZeroLeafE pkg) :
    BaseZeroLeafInputsText W.toRCData :=
  baseZeroLeafInputsText_of_staged fun hSel hk Co Ce F hF =>
    (h hSel hk Co Ce F hF).map BaseZeroSlotModel.toStaged

/-- **The original model over a pinned package gives the slot model at the chain slot of its
address `0`** (the fields copied; the inner-limit datum of a chain slot is that of the package's
staged chains). Definition. -/
def baseZeroSlotModel_of_GS {pkg : GenuineSelmerPackageK W} {Co Ce : ℤ} {F : Family}
    {hF : W.toRCData.FinalFamilyAt Co Ce F} (M : BaseZeroModelGS pkg hF)
    (hne : (unusedAt F 0).Nonempty) :
    BaseZeroSlotModel pkg.C (AddrSlot.chain (pkg.toGenuineSelmerPackage.at_ hF 0) hne).toLimitSTE
    where
  P := M.P
  heegner := M.heegner
  S := M.S
  hFull := M.hFull
  hdiv := M.hdiv
  central := M.central
  iota := M.iota
  hcyc := M.hcyc
  hiota := M.hiota
  stages := M.stages
  hkappa := M.hkappa

end Package

end ZInQ.Contrib.OneProof.Ms6Final.EmptyChain
