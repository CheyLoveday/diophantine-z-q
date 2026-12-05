import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.CoreV
import ZInQKernel.Contrib.OneProof.GenuineSelmerW.FamilyFields

/-!
# The faithful start pin at the family ultrafilter (`StartPin0F`), without C3

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-paired-functional` (tex 3705–3722,
3837–3872; the conjugate classes `c(z)` of the τ-conjugate Heegner points, tex 3843–3848,
3941–3943, 3966), Lemma `ex:limits-inner-limit` (tex 4385–4451; one nonprincipal ultrafilter for
the whole family).

The pin at a no-chain address is the start pin at the retained limit (`SPF.StartPinLim`) at the
family's ultrafilter `GenuineSelmerW.famU` (definitionally), over the generic point `KHat` with
its integral elements `OAt2`, for conjugate stage classes `c`. Its retained models of `C_∅` are
the view's (`NoChainCoreF.toCoreVOf`), so the pin and the view share one model; the start's class
`zLim` is derived (the ultralimit of the model coordinates of the actual stage classes), not
stored.

**C3 is not part of this file.** That the conjugate classes are the τ-conjugates of the actual
stage classes is the statement `StartPin0F.C3Tie τ z` below, for a conjugation transport `τ`
(a map of complexes `C_∅ → τ^*C_∅` at every stage) that is not in the tree; it is built elsewhere
and plugged in at the fold.

* **`StartPin0F I`** (data): conjugate classes `c` and a `StartPinLim` at `famU` for them;
* `StartPin0F.zLimOf`, `zLim` (definitions): the start's class (from any stage cycles / from the
  actual classes `E9.ncZ`); `zLim_cycle` (PROVED);
* **`StartPin0F.toCoreV`** (definition): the no-chain core over the pin (one model);
  `toCoreV_model`, `toCoreV_start_z` (PROVED, `rfl`);
* `StartPin0F.lim_d0`, `lim_d1`, `lim_d2` (PROVED): one model, the pin's limit model `X`;
* **`StartPin0F.C3Tie`** (definition, a `Prop`): the interface C3 fills.

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView

open Filter Matrix
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Uniform
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.OneProof.Ms7E9 ZInQ.Contrib.OneProof.Ms7Mx.E9
open ZInQ.Contrib.OneProof.Ms7Mx.SPF
open ZInQ.Contrib.OneProof.Ms7Mx.LimFun
open ZInQ.Contrib.OneProof.GenuineSelmerW (famU famU_le)
open scoped ZInQ.Contrib.OneProof.Ms7Mx.LimFun

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}

/-- **The faithful start pin at a no-chain address** (tex 3705–3722, 3837–3872, 4385–4451): the
conjugate stage classes `c` (tex 3843–3848) and the start pin at the retained limit for them, at
the family ultrafilter `famU`, over `KHat` with the integral elements `OAt2`. Definition (data).
-/
structure StartPin0F (I : @NoChainInputs ℓ C D F x G) : Type 1 where
  /-- the conjugate stage classes `c(z)` (of `τ^*C_∅`) -/
  c : ∀ s, ↑((selCx (selT (noChainPresOf I) s)).X 1)
  /-- the start pin at the retained limit, at the family ultrafilter -/
  pin : StartPinLim (noChainPresOf I) famU KHat OAt2 c

namespace StartPin0F

variable {I : @NoChainInputs ℓ C D F x G} (P : StartPin0F I)

/-- **The start's class from stage cycles `z` of `C_∅`** (tex 4404–4406): the ultralimit of the
model coordinates of `z` on the pin's models (derived, not stored). Definition. -/
def zLimOf (z : ∀ s, ↑((cx0 (noChainPresOf I) s).X 1)) :
    cD1 P.pin.mX.1 P.pin.mX.2.1 0 → Lambda :=
  (limitChain (pinModelOf I P.pin z) famU).zP0

/-- **The start's class**, from the tree's actual stage classes `E9.ncZ`. Definition. -/
abbrev zLim (cd : ZInQ.Contrib.OneProof.Ms4Repair.CCLData C)
    (hcomp : ZInQ.Contrib.OneProof.CommonCoordinateLeaf.CompanionFact D)
    (hrk : ∀ t : ℕ, ¬ ((G.r (t + 1) : ℕ) : ℤ) ∣ D.kfin) :
    cD1 P.pin.mX.1 P.pin.mX.2.1 0 → Lambda :=
  P.zLimOf (ncZ I cd hcomp hrk)

/-- **The start's class is a cycle of the pin's limit model.** PROVED. -/
theorem zLimOf_cycle (z : ∀ s, ↑((cx0 (noChainPresOf I) s).X 1))
    (hzc : ∀ s, ((cx0 (noChainPresOf I) s).d 1 2 rfl) (z s) = 0) (f : FrobSeq LamI) :
    P.pin.X.d1 *ᵥ P.zLimOf z = 0 := by
  rw [← pinModelOf_lim_d1 I P.pin z]
  exact limZ_cycle (pinModelOf I P.pin z) famU_le f 0 (pinModelOf_holds I P.pin z hzc f)

/-- **The no-chain core over the pin**, for stage cycles `z` of `C_∅`: the view's retained
models are the pin's (one model). Definition. -/
abbrev toCoreVOf (z : ∀ s, ↑((cx0 (noChainPresOf I) s).X 1))
    (hzc : ∀ s, ((cx0 (noChainPresOf I) s).d 1 2 rfl) (z s) = 0)
    (N : NoChainCoreF (ℓ := ℓ) C F x) : NoChainCoreV C F x famU famU_le :=
  N.toCoreVOf P.pin z hzc famU_le

/-- **The no-chain core over the pin**, at the tree's actual stage classes `E9.ncZ`.
Definition. -/
abbrev toCoreV (cd : ZInQ.Contrib.OneProof.Ms4Repair.CCLData C)
    (hcomp : ZInQ.Contrib.OneProof.CommonCoordinateLeaf.CompanionFact D)
    (hrk : ∀ t : ℕ, ¬ ((G.r (t + 1) : ℕ) : ℤ) ∣ D.kfin) (N : NoChainCoreF (ℓ := ℓ) C F x) :
    NoChainCoreV C F x famU famU_le :=
  P.toCoreVOf (ncZ I cd hcomp hrk) (ncZ_closed I cd hcomp hrk) N

/-- The core's stage matrices are the pin's models. PROVED (`rfl`). -/
theorem toCoreVOf_model (z : ∀ s, ↑((cx0 (noChainPresOf I) s).X 1))
    (hzc : ∀ s, ((cx0 (noChainPresOf I) s).d 1 2 rfl) (z s) = 0)
    (N : NoChainCoreF (ℓ := ℓ) C F x) : (P.toCoreVOf z hzc N).model = pinModelOf I P.pin z :=
  rfl

/-- The core's start class is the pin's derived class. PROVED (`rfl`). -/
theorem toCoreVOf_start_z (z : ∀ s, ↑((cx0 (noChainPresOf I) s).X 1))
    (hzc : ∀ s, ((cx0 (noChainPresOf I) s).d 1 2 rfl) (z s) = 0)
    (N : NoChainCoreF (ℓ := ℓ) C F x) : (P.toCoreVOf z hzc N).start.z = P.zLimOf z :=
  rfl

/-- The core's start functional is the pin's. PROVED (`rfl`). -/
theorem toCoreVOf_start_lam (z : ∀ s, ↑((cx0 (noChainPresOf I) s).X 1))
    (hzc : ∀ s, ((cx0 (noChainPresOf I) s).d 1 2 rfl) (z s) = 0)
    (N : NoChainCoreF (ℓ := ℓ) C F x) : (P.toCoreVOf z hzc N).start.lam.lam = P.pin.lam.lam :=
  rfl

/-- **One model**: the limit of the core's stage matrices is the pin's limit model (degree 0).
PROVED. -/
theorem lim_d0 (z : ∀ s, ↑((cx0 (noChainPresOf I) s).X 1)) :
    (limitChain (pinModelOf I P.pin z) famU).d0 = P.pin.X.d0 :=
  pinModelOf_lim_d0 I P.pin z

/-- (degree 1). PROVED. -/
theorem lim_d1 (z : ∀ s, ↑((cx0 (noChainPresOf I) s).X 1)) :
    (limitChain (pinModelOf I P.pin z) famU).d1 = P.pin.X.d1 :=
  pinModelOf_lim_d1 I P.pin z

/-- (degree 2). PROVED. -/
theorem lim_d2 (z : ∀ s, ↑((cx0 (noChainPresOf I) s).X 1)) :
    (limitChain (pinModelOf I P.pin z) famU).d2 = P.pin.X.d2 :=
  pinModelOf_lim_d2 I P.pin z

/-- **C3, the interface** (tex 3843–3848, 3941–3943): for a conjugation transport
`τ s : C_∅ → τ^*C_∅` at every stage, the pin's conjugate classes are the τ-conjugates of the
stage classes `z` of `C_∅`. Definition (a `Prop`). -/
def C3Tie (τ : ∀ s, GHom (selCx (selE (noChainPresOf I) s)) (selCx (selT (noChainPresOf I) s)))
    (z : ∀ s, ↑((cx0 (noChainPresOf I) s).X 1)) : Prop :=
  ∀ s, P.c s = (τ s).f 1 1 rfl (z s)

end StartPin0F

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView
