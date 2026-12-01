import ZInQKernel.Contrib.OneProof.RC.Even.AppEExpStarLocalCompare
import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarKernelBK

/-! # Local data at `2` with the kernel of `exp*` derived from Bloch–Kato

`EllLocalTwoBK E hE` is `EllLocalTwo E hE` without the field `hB` (the kernel remark of Berger,
p. 116), and with the dual side of Bloch–Kato's local data (`BlochKatoLocalData.DualData`) and the
three printed leaves `BergerDef101` (Berger, p. 101), `BlochKatoDef310` (Bloch–Kato Def. 3.10,
p. 359) and `BlochKatoProp38` (Bloch–Kato Prop. 3.8, p. 354, the half used), all for
`V = V₂(E)` over `ℚ₂` (verbatim quotations in `ExpStarKernelBK`). The field `hB` is then PROVED
(`bergerKernelRemark_of_BK`); the Bloch–Kato (3.11.1), (3.11.2) fields are unchanged. The
conversion to `EllLocalTwo` (field `hB := T.hB`, all other fields copied) is defined next to
`EllLocalTwo`, so that this file does not import the constituent structure (edition 2; edition 1
imported it and defined the conversion here).

The fields `BKd` (`H¹(ℚ₂, V*(1))`, `H¹_e(ℚ₂, V*(1))`, the local pairing, `exp_{V*(1)}`, `ι`) are to be
read as Bloch–Kato's objects for `V = V₂(E)`; that identification is the remaining TRANSCRIPTION
(with existential dual data the three leaves together are no weaker than the kernel remark itself,
so faithfulness rests on this reading).
-/

universe u

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.TopDegreeDescent ZInQ.Contrib.GaloisPT WeierstrassCurve

attribute [local instance] hasExt_gp2 omegaDecEq FinSys.md

/-- **The local data at `2` of one elliptic curve, with Bloch–Kato's dual side** (module
docstring). -/
structure EllLocalTwoBK (E : WeierstrassCurve ℚ) (hE : E.IsElliptic) where
  /-- the levels are finite (cited, as the six-term lane's local finiteness) -/
  hfin : ∀ n, Finite (Ext.{0} (trivialZDisc (Gp 2))
    (torsMod E (MonoidHom.id (Gp 2)) isOpenStab2 n) 1)
  /-- the dual exponential in a fixed basis of `D⁰_dR` -/
  dexpΩ : (sysΩ2 E hfin).L →ₗ[ℤ_[2]] ℚ_[2]
  /-- Bloch–Kato's local data -/
  BK : BlochKatoLocalData.{0, 0} (sysΩ2 E hfin).L
  /-- `dexpΩ = expStarV ∘ rat` -/
  hdexp : ∀ y, dexpΩ y = BK.expStarV (BK.rat y)
  /-- the dual side: `H¹(ℚ₂, V*(1))`, `H¹_e(ℚ₂, V*(1))`, the local pairing, `exp_{V*(1)}`, `ι` -/
  BKd : BlochKatoLocalData.DualData.{0, 0, 0, 0} BK
  /-- Berger, p. 101: `exp*` is the dual of `exp_{V*(1)}` (PRINTED definition) -/
  h101 : BKd.BergerDef101
  /-- Bloch–Kato, Definition 3.10, p. 359, for `V*(1)` (PRINTED; `V*(1)` is de Rham by Bloch–Kato,
  p. 356, "V de Rham implies V*(1) de Rham") -/
  h310 : BKd.BlochKatoDef310
  /-- Bloch–Kato, Proposition 3.8, p. 354, the half used (PRINTED) -/
  h38 : BKd.BlochKatoProp38
  /-- Bloch–Kato, Example 3.11, (3.11.2), p. 361 (PRINTED) -/
  hBK2 : BK.BlochKatoEx3112
  /-- Bloch–Kato, Example 3.11, (3.11.1), p. 361 (PRINTED; the Kummer image reading is TRANSCRIPTION) -/
  hBK1 : BK.BlochKatoEx3111 (KΩ2 E hfin)

namespace EllLocalTwoBK

variable {E : WeierstrassCurve ℚ} {hE : E.IsElliptic} (T : EllLocalTwoBK E hE)

/-- **The kernel of `exp*` is `H¹_g`** (PROVED from the printed leaves). -/
theorem hB : T.BK.BergerKernelRemark := T.BKd.bergerKernelRemark_of_BK T.h101 T.h310 T.h38

/-- `exp*` kills the Kummer image (`DexpKillsKummer`), from the Bloch–Kato leaves. -/
theorem dexpKillsKummer_of_BK : DexpKillsKummer T.dexpΩ (KΩ2 E T.hfin) :=
  T.BKd.dexpKillsKummer_of_BK _ T.dexpΩ T.hdexp T.h101 T.h310 T.h38 T.hBK2 T.hBK1

/-- The kernel of `exp*` lies in the Kummer image (`DexpKerLeKummer`), from the Bloch–Kato
leaves. -/
theorem dexpKerLeKummer_of_BK [Module.IsTorsionFree ℤ_[2] ((sysΩ2 E T.hfin).L ⧸ KΩ2 E T.hfin)] :
    DexpKerLeKummer T.dexpΩ (KΩ2 E T.hfin) :=
  T.BKd.dexpKerLeKummer_of_BK _ T.dexpΩ T.hdexp T.h101 T.h310 T.h38 T.hBK2 T.hBK1

end EllLocalTwoBK

end ZInQ.Manuscript.RC.Even.ExpStar
