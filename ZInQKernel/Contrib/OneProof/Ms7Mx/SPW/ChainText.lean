import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Phase2.TextPres

/-!
# The text-support inputs at the headline's chain slots (S2-chain, lane a3-iii)

Manuscript `diophantine_zq.tex`, Section `sec:arithmetic` (tex 2595–2603, 2720–2741, 2778–2788),
Lemma `ex:arith-common-coordinate` (tex 4142–4166).

At a chain slot the headline's staged presentation is `Ms4Address.stagedPresentationOf J` for the
slot's presentation inputs `J : Ms4Address.PresentationInputs G` (built by the core producer with
`hex := w6hFamΨ_hexNB …` and `hN := cal2_hNNB …`). Those inputs carry every field of SV2's
`ChainTextInputs`, and main proves the three presentation facts (`stagedPresentationOf_S₀`,
`_hpidx`, `_hpl`):

* **`chainTextInputsOf J`** (definition): the re-based chain frame's inputs at the slot, no extra
  hypothesis;
* `chainTextInputsOf_P` (PROVED, `rfl`): its staged presentation is the slot's;
* `chainTextInputs_nonempty` (PROVED): `ChainTextInputs` is inhabited at every chain slot (rule 7
  for the inputs type).

No binder is strengthened. Kinds: definition and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.OneProof.Ms4Address
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView (ChainTextInputs)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}

/-- **The text-support inputs at a chain slot** (tex 2595–2603, 2720–2741, 4142–4166): the slot's
staged presentation and the fields of its presentation inputs. Definition. -/
def chainTextInputsOf (J : PresentationInputs (C := C) (D := D) (x := x) G) :
    ChainTextInputs C D F x G where
  P := stagedPresentationOf J
  hne := J.hU
  hpl := stagedPresentationOf_hpl J
  hS₀ := stagedPresentationOf_S₀ J
  noPads := stagedPresentationOf_hpidx J
  h2 := J.h2
  htc := J.htc
  hF := J.hF
  hkS := J.hkS
  hS2N := J.hS2N
  hℓ := J.hℓ
  hN := J.hN
  hex := J.hex
  hconj := J.hconj

/-- Its staged presentation is the slot's. PROVED (`rfl`). -/
theorem chainTextInputsOf_P (J : PresentationInputs (C := C) (D := D) (x := x) G) :
    (chainTextInputsOf J).P = stagedPresentationOf J :=
  rfl

/-- **The inputs type is inhabited at every chain slot** (rule 7). PROVED. -/
theorem chainTextInputs_nonempty (J : PresentationInputs (C := C) (D := D) (x := x) G) :
    Nonempty (ChainTextInputs C D F x G) :=
  ⟨chainTextInputsOf J⟩

end ZInQ.Contrib.OneProof.Ms7Mx.SPW
