import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.BaseZeroS8
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.PackageV

/-!
# The companion package over the S8 package: address data

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-common-coordinate` (tex 4142–4194; no chain when
`U_x = ∅`, tex 4150–4153), Lemma `ex:limits-inner-limit` (tex 4385–4451), base zero (tex 4330–4376).

As SV1's `SlotView.W6hAddrDataVNB` / `w6hPkgVNB` (edition B's companion package), over the phase-2
slots: at every address of every final family a phase-2 slot over `companionCoef`, `famU` and the
family character `w6hFamΨNB`, and the anchor data `anc` of the base-zero text (edition 3, adb 18:12Z;
at the headline `anc` is the Cai–Chen–Liu data `(cp, emb, κ)` of `cclAt` at the core inputs). (Edition
2, ruling (h) of 12:18Z: the address packages at the address `0` of edition 1 are dropped.)

* **`W6hAddrDataS8`** (data), **`w6hPkgS8`** (definition): the address data and the companion
  package over the S8 package; `w6hPkgS8_anc` (PROVED, `rfl`).

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.S8

open NumberField IsDedekindDomain
open Filter ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Central
  ZInQ.Manuscript.RC.Uniform ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CommonCoordinate
  ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.TateWiring
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Manuscript.RC.PrintsArith (CMjInteger)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.GenuineSelmerW ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic]

/-- **The address data over the S8 package** (as `SlotView.W6hAddrDataVNB`): the phase-2 slots, and
the anchor data of the base-zero text at the address `0`. (Edition 2, ruling (h)
of 12:18Z: the address packages at the address `0` are dropped.) Definition (data). -/
structure W6hAddrDataS8 (W : WData ℓ) (hcomp : CompanionFactSeven W.toRCData)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S)
    (hS : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At) (hcm : CMjInteger)
    (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (hT : FrobeniusTrace (Ecurve ℓ))
    (h28 : MilneADT_I_2_8) (hI : IwasawaGenerators)
    (S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar W.toRCData.kfin)))))
    [HasFullTwoTorsion ↥(quadField (sqrtQbar W.toRCData.kfin)) S
      ((Ecurve ℓ).baseChange ↥(quadField (sqrtQbar W.toRCData.kfin)))] : Type where
  /-- the phase-2 slots -/
  slot : ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F, ∀ x : Addr F.b,
    AddrSlotS8 (companionCoef ℓ W.toRCData.kfin S) W.toRCData F x
      (w6hFamΨNB hcomp hS2N hF.1 hS hcm hℓ hT).toGenuineFamilyMovingCharacter famU famU_le h28 hI
  /-- the anchor data of the base-zero text at the address `0` -/
  anc : AncS8 (companionCoef ℓ W.toRCData.kfin S)

/-- **The companion package over the S8 package** (as `SlotView.w6hPkgVNB`). Definition. -/
def w6hPkgS8 {W : WData ℓ} (hcomp : CompanionFactSeven W.toRCData)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S)
    (hS : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At) (hcm : CMjInteger)
    (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (hT : FrobeniusTrace (Ecurve ℓ))
    (h28 : MilneADT_I_2_8) (hI : IwasawaGenerators)
    (S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar W.toRCData.kfin)))))
    [HasFullTwoTorsion ↥(quadField (sqrtQbar W.toRCData.kfin)) S
      ((Ecurve ℓ).baseChange ↥(quadField (sqrtQbar W.toRCData.kfin)))]
    (addr : W6hAddrDataS8 W hcomp hS2N hS hcm hℓ hT h28 hI S) : PackageS8 W where
  milne := h28
  iwasawa := hI
  C := companionCoef ℓ W.toRCData.kfin S
  fam := fun Co Ce F hF =>
    { U := famU
      hU := famU_le
      Ψ := (w6hFamΨNB hcomp hS2N hF.1 hS hcm hℓ hT).toGenuineFamilyMovingCharacter
      hex := w6hFamΨ_hexNB hcomp hS2N hF.1 hS hcm hℓ hT
      addr := addr.slot Co Ce F hF }
  anc := addr.anc

/-- **The anchor data of the companion package is the address data's.** PROVED (`rfl`). -/
theorem w6hPkgS8_anc {W : WData ℓ} (hcomp : CompanionFactSeven W.toRCData)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S)
    (hS : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At) (hcm : CMjInteger)
    (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (hT : FrobeniusTrace (Ecurve ℓ))
    (h28 : MilneADT_I_2_8) (hI : IwasawaGenerators)
    (S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar W.toRCData.kfin)))))
    [HasFullTwoTorsion ↥(quadField (sqrtQbar W.toRCData.kfin)) S
      ((Ecurve ℓ).baseChange ↥(quadField (sqrtQbar W.toRCData.kfin)))]
    (addr : W6hAddrDataS8 W hcomp hS2N hS hcm hℓ hT h28 hI S) :
    (w6hPkgS8 hcomp hS2N hS hcm hℓ hT h28 hI S addr).anc = addr.anc :=
  rfl

end ZInQ.Contrib.OneProof.Ms7Mx.S8
