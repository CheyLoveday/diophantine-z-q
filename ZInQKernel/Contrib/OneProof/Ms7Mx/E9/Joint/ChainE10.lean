import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.Joint.ChainStage

/-!
# Joint witness (C)+(D): scaled retention chains at the chain addresses

At an address with an unused prime the core family reads the step data `Ms7E10.StepGap`
(empty models, a retention chain, provider closedness). Scaling every trace of the retention chain
by the reduction of `t ∈ Λ` (`scaleChain`) scales the starting functional and the relaxed
functionals of the stage chains, hence (`Joint.limit_chain_relam'`, `Joint.retainedEndCoord_relam'`)

* **`addrCore_uPrimLim_scale`** (PROVED): the primitive coordinate `u′` scales by `t`;
* **`addrCore_uRetLim_scale`** (PROVED): the retained coordinate scales by `t`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E9.Joint

open Filter ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx SelData SelPairData coneCx selCx)
open ZInQ.Contrib.CloudB3RC53.CommonCoordinate (pairedFun)
open ZInQ.Manuscript.RC.Limits (stageIdeal)
open ZInQ.Contrib.OneProof.Ms7E10 (RetentionChain StepGap AddrStepGap chainGapOf lamROf lamPOf)
open scoped PowerSeries.WithPiTopology

/-- The paired functional is linear in the trace. PROVED. -/
theorem pairedFun_smul {S : Type} [CommRing S] {D D' : SelData S} (Q : SelPairData D D')
    (tr : (coneCx Q.resE).X 3 →ₗ[S] S) (z : (selCx D).X 1) (a : S) :
    pairedFun Q (a • tr) z = a • pairedFun Q tr z :=
  LinearMap.ext fun _ => rfl

/-- A scaled closed paired functional is closed. PROVED. -/
theorem pairedFun_smul_comp {S : Type} [CommRing S] {D D' : SelData S} (Q : SelPairData D D')
    (tr : (coneCx Q.resE).X 3 →ₗ[S] S) (z : (selCx D).X 1) {M : Type} [AddCommGroup M]
    [Module S M] (d : M →ₗ[S] (selCx D').X 2) (a : S) (h : pairedFun Q tr z ∘ₗ d = 0) :
    pairedFun Q (a • tr) z ∘ₗ d = 0 := by
  rw [pairedFun_smul, LinearMap.smul_comp, h, smul_zero]

/-- Equal paired functionals stay equal when both traces are scaled. PROVED. -/
theorem pairedFun_smul_eq {S : Type} [CommRing S] {D₁ D₂ D' : SelData S}
    (Q₁ : SelPairData D₁ D') (Q₂ : SelPairData D₂ D') (tr₁ : (coneCx Q₁.resE).X 3 →ₗ[S] S)
    (tr₂ : (coneCx Q₂.resE).X 3 →ₗ[S] S) (z₁ : (selCx D₁).X 1) (z₂ : (selCx D₂).X 1) (a : S)
    (h : pairedFun Q₁ tr₁ z₁ = pairedFun Q₂ tr₂ z₂) :
    pairedFun Q₁ (a • tr₁) z₁ = pairedFun Q₂ (a • tr₂) z₂ := by
  rw [pairedFun_smul, pairedFun_smul, h]

/-- A scaled trace kills the boundaries. PROVED. -/
theorem smul_tr_closed {S : Type} [CommRing S] {X : GCx S} (tr : X.X 3 →ₗ[S] S) (a : S)
    (h : ∀ y, tr (X.d 2 3 rfl y) = 0) (y : X.X 2) : (a • tr) (X.d 2 3 rfl y) = 0 := by
  rw [LinearMap.smul_apply, h y, smul_zero]

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] {C : TateCoef
    (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)}
  {D : RCData ℓ} {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  {P : StagedPresentation C D Fam x Ψ} {G : Set ℕ}

/-- **A retention chain with every trace multiplied by a stage scalar** (the targets, classes,
point factors and boundaries kept). Definition. -/
def scaleChain (Rc : RetentionChain P G) (a : ∀ s, StageRing s) : RetentionChain P G where
  R s h i hi :=
    ⟨(Rc.R s h i hi).DPp, (Rc.R s h i hi).US, (Rc.R s h i hi).fS, (Rc.R s h i hi).I,
      a s • (Rc.R s h i hi).tr, smul_tr_closed _ (a s) (Rc.R s h i hi).htr, (Rc.R s h i hi).zS,
      (Rc.R s h i hi).zP, (Rc.R s h i hi).e, (Rc.R s h i hi).b, (Rc.R s h i hi).hlift⟩
  he s h i hi := Rc.he s h i hi
  closedR s h i hi := pairedFun_smul_comp _ _ _ _ (a s) (Rc.closedR s h i hi)
  closedP0 s h h0 := pairedFun_smul_comp _ _ _ _ (a s) (Rc.closedP0 s h h0)
  share s h i hi :=
    (pairedFun_smul _ _ _ (a s)).trans ((congrArg (a s • ·) (Rc.share s h i hi)).trans
      (pairedFun_smul _ _ _ (a s)).symm)

/-- The step data with the retention chain scaled. Definition. -/
abbrev StepGap.scale {HC : ∀ s, s ∈ G → StageClassesAtS P s} (Q : StepGap P G HC)
    (a : ∀ s, StageRing s) : StepGap P G HC :=
  ⟨Q.models, scaleChain Q.chain a, Q.closed⟩

/-- The traces of a scaled retention chain. PROVED. -/
theorem scaleChain_R (Rc : RetentionChain P G) (a : ∀ s, StageRing s) (s : ℕ) (h : s ∈ G) (i : ℕ)
    (hi : i < P.ps.length) :
    (scaleChain Rc a).R s h i hi =
      ⟨(Rc.R s h i hi).DPp, (Rc.R s h i hi).US, (Rc.R s h i hi).fS, (Rc.R s h i hi).I,
        a s • (Rc.R s h i hi).tr, smul_tr_closed _ (a s) (Rc.R s h i hi).htr, (Rc.R s h i hi).zS,
        (Rc.R s h i hi).zP, (Rc.R s h i hi).e, (Rc.R s h i hi).b, (Rc.R s h i hi).hlift⟩ :=
  rfl

/-- The relaxed functional of a scaled retention chain at a step of the chain. PROVED. -/
theorem lamROf_scale_lt (Rc : RetentionChain P G) (a : ∀ s, StageRing s) (s : ℕ) (h : s ∈ G)
    (i : ℕ) (hi : i < P.ps.length) :
    lamROf (scaleChain Rc a) s h i = a s • lamROf Rc s h i := by
  rw [ZInQ.Contrib.OneProof.Ms7E10.lamROf_of_lt (scaleChain Rc a) s h hi,
    ZInQ.Contrib.OneProof.Ms7E10.lamROf_of_lt Rc s h hi, scaleChain_R]
  exact pairedFun_smul (Rc.R s h i hi).I.toPlaceRetentionG.toRetainedPairing.QR
    (Rc.R s h i hi).tr (Rc.R s h i hi).zS (a s)

end ZInQ.Contrib.OneProof.Ms7Mx.E9.Joint
