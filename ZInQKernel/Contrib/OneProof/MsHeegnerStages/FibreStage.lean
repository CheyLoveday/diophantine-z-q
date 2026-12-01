import ZInQKernel.Contrib.OneProof.MsHeegnerStages.Stages
import ZInQKernel.Contrib.OneProof.MsHeegnerStages.SelConeStage

/-!
# The retained stage of (4.5) on the fibre `t = 0` of the package's own stage complex

Manuscript `diophantine_zq.tex`: the retained boundary (4.5) at one finite stage "in the fibre
`t = 0`" (tex 3912–3919), for the actual Selmer cone of the stage (a cone
`Cone(G ⊕ U → L)[−1]`, tex 3917–3918) and its retained finite free model with actual projection
(Lemma `ex:limits-inner-limit`, tex 4391–4437); the retained data transport to the fibre because
their identities are compositions of maps (tex 4447–4450).

* `SelData.bc B D` (definition): the base change of the three pieces of a Selmer cone and
  of its two maps;
* `selBcEquiv`, **`selBcEquiv_comm`** (PROVED): base change commutes with the cone,
  `B ⊗ (G × U × L₋₁) ≅ (B ⊗ G) × (B ⊗ U) × (B ⊗ L₋₁)`, compatibly with the differentials;
* **`RetainedStage45.ofCone`** (PROVED, a constructor): one `RetainedStage45` from a complex `X`
  identified degreewise with a Selmer cone in degrees `0, 1` (compatibly with `d⁰`), a retract of
  `X` onto a block model, and the arithmetic inputs (stage, class map, Kummer map, cycles and their
  classes, the two local facts, the lifted model coordinates);
* **`RetainedStage45.ofStageFibre`** (PROVED, a constructor): the same for the fibre `t = 0` of the
  package's own stage complex `stagedCx P s ∅` (`X = (stagedCx P s ∅) ⊗ ℤ₂/2^s`), with the
  retract `CMState.fibre0` of the package's own retained model, the cone pieces of the
  package's own Selmer data, the model differential and the class coordinates **pinned** to the
  package's stage matrices (`stageD0`, `stageZeta`): the class cycle is required to be the fibre
  image of the package's retained primitive class (`hzpin`);
* **`PackageStages45.ofStageFibres`** (PROVED, a constructor): the stage data of (4.5) on the
  package's stage models from such fibre stages at the retained stages.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.MsHeegnerStages

open TensorProduct Matrix Filter
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Manuscript.RC.BaseZeroLimit ZInQ.Manuscript.RC.BaseZeroAssembly
  ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53.ClearingComplex (BlockComplex)
open ZInQ.Manuscript.RC.Limits (GRetract stageIdeal)
open scoped PowerSeries.WithPiTopology

/-! ### Base change of a Selmer cone -/

section Cone

variable {A : Type} [CommRing A] (B : Type) [CommRing B] [Algebra A B]

/-- **The base change of a Selmer cone's data**: the three pieces and the two maps, each
base-changed. Definition. -/
def SelData.bc (D : SelData A) : SelData B where
  G := bcCx B D.G
  U := bcCx B D.U
  L := bcCx B D.L
  res := bcHom B D.res
  ι := bcHom B D.ι

/-- **Base change commutes with the cone** in each degree:
`B ⊗ (G × U × L₋₁) ≅ (B ⊗ G) × (B ⊗ U) × (B ⊗ L₋₁)`. Definition. -/
def selBcEquiv (D : SelData A) (n : ℤ) :
    (bcCx B (selCx D)).X n ≃ₗ[B] (selCx (SelData.bc B D)).X n :=
  (TensorProduct.prodRight A B B (D.G.X n) (↥(D.U.X n) × ↥(D.L.X (n - 1)))).trans
    (LinearEquiv.prodCongr (LinearEquiv.refl B _)
      (TensorProduct.prodRight A B B (D.U.X n) (D.L.X (n - 1))))

theorem selBcEquiv_tmul (D : SelData A) (n : ℤ) (b : B) (x : selT D n) :
    selBcEquiv B D n (b ⊗ₜ[A] x) = ((b ⊗ₜ[A] x.1, b ⊗ₜ[A] x.2.1, b ⊗ₜ[A] x.2.2) :
      selT (SelData.bc B D) n) := by
  unfold selBcEquiv
  erw [LinearEquiv.trans_apply, TensorProduct.prodRight_tmul, LinearEquiv.prodCongr_apply,
    TensorProduct.prodRight_tmul]
  rfl

/-- **The identification of the base-changed cone commutes with the differentials.** PROVED. -/
theorem selBcEquiv_comm (D : SelData A) (a b : ℤ) (h : a + 1 = b) (x : (bcCx B (selCx D)).X a) :
    selBcEquiv B D b ((bcCx B (selCx D)).d a b h x) =
      (selCx (SelData.bc B D)).d a b h (selBcEquiv B D a x) := by
  change selBcEquiv B D b (((selCx D).d a b h).baseChange B x) = _
  induction x using TensorProduct.inductionOn with
  | tmul c y =>
    erw [LinearMap.baseChange_tmul, selBcEquiv_tmul, selBcEquiv_tmul]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change c ⊗ₜ[A] (D.res.f a (b - 1) _ y.1 - D.ι.f a (b - 1) _ y.2.1 -
          D.L.d (a - 1) (b - 1) _ y.2.2) =
        (D.res.f a (b - 1) _).baseChange B (c ⊗ₜ[A] y.1) -
          (D.ι.f a (b - 1) _).baseChange B (c ⊗ₜ[A] y.2.1) -
          (D.L.d (a - 1) (b - 1) _).baseChange B (c ⊗ₜ[A] y.2.2)
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
      TensorProduct.tmul_sub, TensorProduct.tmul_sub]
  | add x y hx hy =>
    have h1 := (selBcEquiv B D b).map_add (((selCx D).d a b h).baseChange B x)
      (((selCx D).d a b h).baseChange B y)
    have h2 := ((selCx (SelData.bc B D)).d a b h).map_add (selBcEquiv B D a x)
      (selBcEquiv B D a y)
    have h3 := (selBcEquiv B D a).map_add x y
    calc selBcEquiv B D b (((selCx D).d a b h).baseChange B (x + y))
        = selBcEquiv B D b (((selCx D).d a b h).baseChange B x +
            ((selCx D).d a b h).baseChange B y) := by rw [map_add]
      _ = _ := h1
      _ = _ := by rw [hx, hy]
      _ = _ := h2.symm
      _ = _ := congrArg _ h3.symm

end Cone

/-! ### A retained stage from a cone with a retained block model -/

/-- **One retained stage of (4.5) from a complex identified with a Selmer cone, with a retract
onto a block model** (tex 3912–3919, 4391–4437). The cone pieces are those of `D`, the projections
are those of the retract `Rt` read through the identifications `e0`, `e1` (compatible with `d⁰`,
`he`) and the reindexing `eN` of the degree-one model basis; `hd` says that `dC` lifts the model
differential. PROVED (a constructor). -/
def RetainedStage45.ofCone {G : Type} [AddCommGroup G] {P : G} {L : ℤ} {i N : ℕ}
    (S : SplitNormStage P) (D : SelData (Rz i)) (X : GCx (Rz i)) (Bk : BlockComplex (Rz i))
    (Rt : GRetract X Bk.toGCx)
    (e0 : X.X 0 ≃ₗ[Rz i] (selCx D).X 0) (e1 : X.X 1 ≃ₗ[Rz i] (selCx D).X 1)
    (he : ∀ x : X.X 0, e1 (X.d 0 1 rfl x) = (selCx D).d 0 1 rfl (e0 x))
    (eN : Bk.idx 1 ≃ Fin N) (dC : Matrix (Fin N) (Fin Bk.m0) ℤ_[2])
    (hd : ∀ k b, Ideal.Quotient.mk (twoAdicStage i) (dC k b) = Bk.d0 (eN.symm k) b)
    (honto : ∀ c : D.L.X 0, D.L.d 0 1 rfl c = 0 →
      ∃ w : D.U.X 0, D.U.d 0 1 rfl w = 0 ∧ D.ι.f 0 0 rfl w = c)
    (hinj : ∀ u : D.U.X 1, D.U.d 1 2 rfl u = 0 →
      (∃ c : D.L.X 0, D.ι.f 1 1 rfl u = D.L.d 0 1 rfl c) → ∃ w : D.U.X 0, D.U.d 0 1 rfl w = u)
    (H1 : Type) [AddCommGroup H1] (cls : D.G.X 1 →+ H1)
    (hexact : ∀ c : D.G.X 1, D.G.d 1 2 rfl c = 0 → cls c = 0 →
      ∃ g : D.G.X 0, D.G.d 0 1 rfl g = c)
    (δ : G →+ H1)
    (zG jG : D.G.X 1) (zU jU : D.U.X 1) (zL jL : D.L.X 0)
    (hzG : D.G.d 1 2 rfl zG = 0) (hjG : D.G.d 1 2 rfl jG = 0)
    (hzU : D.U.d 1 2 rfl zU = 0) (hjU : D.U.d 1 2 rfl jU = 0)
    (hz : D.res.f 1 1 rfl zG - D.ι.f 1 1 rfl zU = D.L.d 0 1 rfl zL)
    (hj : D.res.f 1 1 rfl jG - D.ι.f 1 1 rfl jU = D.L.d 0 1 rfl jL)
    (hzcls : cls zG = δ (L • S.W)) (hjcls : cls jG = δ P)
    (zeta jay : Fin N → ℤ_[2])
    (hzeta : ∀ k, Rt.p.f 1 1 rfl (e1.symm (zG, zU, zL)) (eN.symm k) =
      Ideal.Quotient.mk (twoAdicStage i) (zeta k))
    (hjay : ∀ k, Rt.p.f 1 1 rfl (e1.symm (jG, jU, jL)) (eN.symm k) =
      Ideal.Quotient.mk (twoAdicStage i) (jay k)) :
    RetainedStage45 P L i N Bk.m0 where
  S := S
  G0 := D.G.X 0
  G1 := D.G.X 1
  G2 := D.G.X 2
  U0 := D.U.X 0
  U1 := D.U.X 1
  U2 := D.U.X 2
  L0 := D.L.X 0
  L1 := D.L.X 1
  H1 := H1
  dG0 := (D.G.d 0 1 rfl).toAddMonoidHom
  dG1 := (D.G.d 1 2 rfl).toAddMonoidHom
  dU0 := (D.U.d 0 1 rfl).toAddMonoidHom
  dU1 := (D.U.d 1 2 rfl).toAddMonoidHom
  dL0 := (D.L.d 0 1 rfl).toAddMonoidHom
  loc0 := (D.res.f 0 0 rfl).toAddMonoidHom
  loc1 := (D.res.f 1 1 rfl).toAddMonoidHom
  ι0 := (D.ι.f 0 0 rfl).toAddMonoidHom
  ι1 := (D.ι.f 1 1 rfl).toAddMonoidHom
  hloc g := D.res.comm 0 1 0 1 rfl rfl rfl rfl g
  hι u := D.ι.comm 0 1 0 1 rfl rfl rfl rfl u
  honto := honto
  hinj := hinj
  cls := cls
  hexact := hexact
  δ := δ
  zG := zG
  jG := jG
  zU := zU
  jU := jU
  zL := zL
  jL := jL
  hzG := hzG
  hjG := hjG
  hzU := hzU
  hjU := hjU
  hz := hz
  hj := hj
  hzcls := hzcls
  hjcls := hjcls
  p1 := AddMonoidHom.mk' (fun c k => Rt.p.f 1 1 rfl (e1.symm c) (eN.symm k)) fun c c' => by
    funext k
    exact congrFun ((congrArg (Rt.p.f 1 1 rfl) (e1.symm.map_add c c')).trans
      ((Rt.p.f 1 1 rfl).map_add _ _)) (eN.symm k)
  p0 := AddMonoidHom.mk' (fun vw : D.G.X 0 × D.U.X 0 =>
      Rt.p.f 0 0 rfl (e0.symm ((vw.1, vw.2, 0) : selT D 0))) fun x y => by
    have hxy : ((x.1 + y.1, x.2 + y.2, 0) : selT D 0) =
        ((x.1, x.2, 0) : selT D 0) + ((y.1, y.2, 0) : selT D 0) :=
      Prod.ext rfl (Prod.ext rfl (add_zero (0 : D.L.X (0 - 1))).symm)
    change Rt.p.f 0 0 rfl (e0.symm ((x.1 + y.1, x.2 + y.2, 0) : selT D 0)) = _
    rw [hxy]
    exact (congrArg (Rt.p.f 0 0 rfl) (e0.symm.map_add _ _)).trans ((Rt.p.f 0 0 rfl).map_add _ _)
  dC := dC
  hdC v w := by
    set x0 := e0.symm ((v, w, 0) : selT D 0)
    have hsel : (selCx D).d 0 1 rfl ((v, w, 0) : selT D 0) =
        ((D.G.d 0 1 rfl v, D.U.d 0 1 rfl w, D.res.f 0 0 rfl v - D.ι.f 0 0 rfl w) : selT D 1) := by
      refine Prod.ext rfl (Prod.ext rfl ?_)
      change D.res.f 0 (1 - 1) _ v - D.ι.f 0 (1 - 1) _ w - D.L.d (0 - 1) (1 - 1) _ 0 = _
      rw [map_zero, sub_zero]
      rfl
    have h1 : e1.symm ((D.G.d 0 1 rfl v, D.U.d 0 1 rfl w,
        D.res.f 0 0 rfl v - D.ι.f 0 0 rfl w) : selT D 1) = X.d 0 1 rfl x0 := by
      rw [← hsel, LinearEquiv.symm_apply_eq, he]
      exact congrArg _ (e0.apply_symm_apply _).symm
    have hc : Rt.p.f 1 1 rfl (X.d 0 1 rfl x0) = Bk.d0 *ᵥ Rt.p.f 0 0 rfl x0 :=
      Rt.p.comm 0 1 0 1 rfl rfl rfl rfl x0
    have key : Rt.p.f 1 1 rfl (e1.symm ((D.G.d 0 1 rfl v, D.U.d 0 1 rfl w,
        D.res.f 0 0 rfl v - D.ι.f 0 0 rfl w) : selT D 1)) = Bk.d0 *ᵥ Rt.p.f 0 0 rfl x0 := by
      rw [h1]; exact hc
    funext k
    refine (congrFun key (eN.symm k)).trans ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hd]
    rfl
  zeta := zeta
  jay := jay
  hzeta := funext hzeta
  hjay := funext hjay

/-! ### On the fibre `t = 0` of the package's own stage complex -/

section Package

open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CommonCoordinate
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators GenuineCochainsInjective)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ) [∀ s, DecidableEq (Places C.K (P.S₀ s))]

/-- **The Selmer data of the stage complex `C_∅` at the stage `s`** (tex 3455–3498, 4142–4146):
global cochains over `G_{K, S s}`, the local conditions of the stage at `S₀ s` and the unramified
conditions at the places of the chain. Definition. -/
abbrev stageSelData (s : ℕ) :=
  suppDataS C.K (P.S₀ s) (P.S s) (StageRing s) (famM P s s) (famConds P s s) (P.place s)
    (famX P s s) (famEU P s s) ∅

omit [∀ s, DecidableEq (Places C.K (P.S₀ s))] in
/-- The stage complex `C_∅` is the cone of its Selmer data (definitional). PROVED. -/
theorem stagedCx_empty_eq (s : ℕ) : stagedCx P s ∅ = selCx (stageSelData P s) := rfl

/-- **The Selmer data of the fibre `t = 0` of `C_∅` at the stage `s`** (tex 3912–3916): the base
change of the stage's Selmer data along `fib0 s : A_s → ℤ₂/2^s`. Definition. -/
abbrev stageFibreData (s : ℕ) : SelData (Rz s) :=
  letI := (fib0 s).toAlgebra
  SelData.bc (Rz s) (stageSelData P s)

variable {P} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators} {hInj : GenuineCochainsInjective}
  {G : Set ℕ} {HC : ∀ s, s ∈ G → StageClassesAtS P s}

/-- **One retained stage of (4.5) on the fibre `t = 0` of the package's own stage complex**
(tex 3912–3919, 4391–4437, 4447–4450). The cone is the fibre `t = 0` of the Selmer cone of
`C_∅` at the stage `s` (`stageFibreData`), the model projection is that of the package's own
retained model carried to the fibre (`CMState.fibre0`), the model differential is the `t = 0`
reduction of the package's stage matrix (`stageD0`), and the class cycle is the fibre image of the
package's retained primitive class (`hzpin`), so that its model coordinates are `stageZeta`.
The arithmetic inputs are those of `RetainedStage45`. PROVED (a constructor). -/
def RetainedStage45.ofStageFibre {Gp : Type} [AddCommGroup Gp] {Pt : Gp} {L : ℤ}
    (Q : StageChainsS P h28 hI hInj G HC) {s : ℕ} (hs : s ∈ G) (S : SplitNormStage Pt)
    (honto : ∀ c : (stageFibreData P s).L.X 0, (stageFibreData P s).L.d 0 1 rfl c = 0 →
      ∃ w : (stageFibreData P s).U.X 0, (stageFibreData P s).U.d 0 1 rfl w = 0 ∧
        (stageFibreData P s).ι.f 0 0 rfl w = c)
    (hinj : ∀ u : (stageFibreData P s).U.X 1, (stageFibreData P s).U.d 1 2 rfl u = 0 →
      (∃ c : (stageFibreData P s).L.X 0,
        (stageFibreData P s).ι.f 1 1 rfl u = (stageFibreData P s).L.d 0 1 rfl c) →
      ∃ w : (stageFibreData P s).U.X 0, (stageFibreData P s).U.d 0 1 rfl w = u)
    (H1 : Type) [AddCommGroup H1] (cls : (stageFibreData P s).G.X 1 →+ H1)
    (hexact : ∀ c : (stageFibreData P s).G.X 1, (stageFibreData P s).G.d 1 2 rfl c = 0 →
      cls c = 0 → ∃ g : (stageFibreData P s).G.X 0, (stageFibreData P s).G.d 0 1 rfl g = c)
    (δ : Gp →+ H1)
    (zG jG : (stageFibreData P s).G.X 1) (zU jU : (stageFibreData P s).U.X 1)
    (zL jL : (stageFibreData P s).L.X 0)
    (hzG : (stageFibreData P s).G.d 1 2 rfl zG = 0) (hjG : (stageFibreData P s).G.d 1 2 rfl jG = 0)
    (hzU : (stageFibreData P s).U.d 1 2 rfl zU = 0) (hjU : (stageFibreData P s).U.d 1 2 rfl jU = 0)
    (hz : (stageFibreData P s).res.f 1 1 rfl zG - (stageFibreData P s).ι.f 1 1 rfl zU =
      (stageFibreData P s).L.d 0 1 rfl zL)
    (hj : (stageFibreData P s).res.f 1 1 rfl jG - (stageFibreData P s).ι.f 1 1 rfl jU =
      (stageFibreData P s).L.d 0 1 rfl jL)
    (hzcls : cls zG = δ (L • S.W)) (hjcls : cls jG = δ Pt)
    (hzpin : (letI := (fib0 s).toAlgebra
      selBcEquiv (Rz s) (stageSelData P s) 1 (CMState.fibre0 (Q.gs s hs).st0).z) =
      ((zG, zU, zL) : selT (stageFibreData P s) 1))
    (jay : Fin (Fintype.card (cD1 Q.m0 Q.m1 0)) → ℤ_[2])
    (hjay : ∀ k, (CMState.fibre0 (Q.gs s hs).st0).R.p.f 1 1 rfl
      ((letI := (fib0 s).toAlgebra
        (selBcEquiv (Rz s) (stageSelData P s) 1).symm)
        ((jG, jU, jL) : selT (stageFibreData P s) 1))
        ((Fintype.equivFin (cD1 Q.m0 Q.m1 0)).symm k) =
      Ideal.Quotient.mk (twoAdicStage s) (jay k)) :
    RetainedStage45 Pt L s (Fintype.card (cD1 Q.m0 Q.m1 0)) Q.m0 :=
  letI := (fib0 s).toAlgebra
  RetainedStage45.ofCone S (stageFibreData P s) (GCx.baseChange (fib0 s) (stagedCx P s ∅))
    _ (CMState.fibre0 (Q.gs s hs).st0).R
    (selBcEquiv (Rz s) (stageSelData P s) 0) (selBcEquiv (Rz s) (stageSelData P s) 1)
    (fun y => selBcEquiv_comm (Rz s) (stageSelData P s) 0 1 rfl y)
    (Fintype.equivFin (cD1 Q.m0 Q.m1 0))
    (fun k b => stageD0 Q.mats s ((Fintype.equivFin (cD1 Q.m0 Q.m1 0)).symm k) b)
    (fun k b => (StageChainsS.fibre0_d0 Q hs _ b).symm)
    honto hinj H1 cls hexact δ zG jG zU jU zL jL hzG hjG hzU hjU hz hj hzcls hjcls
    (fun k => stageZeta Q.mats s ((Fintype.equivFin (cD1 Q.m0 Q.m1 0)).symm k)) jay
    (fun k => by
      rw [← hzpin]
      erw [LinearEquiv.symm_apply_apply]
      exact congrFun (StageChainsS.fibre0_class Q hs) _)
    hjay

/-- **The arithmetic inputs of one retained stage of (4.5) on the fibre `t = 0` of the package's
stage complex** (tex 3912–3919), for the specified point `Pt` and the fixed multiplier `L`: the
split-norm stage, the two local facts (tex 3917–3918), the class map with `hexact`, the Kummer map,
the two cone cycles with their classes (`hzcls`: Proposition `ex:arith-finite-heegner` for
`I = ∅`, tex 2867–2868, 3293–3295; `hjcls`), the pin of the class cycle to the fibre image of the
package's retained primitive class (`hzpin`), and lifted model coordinates of the Kummer cycle
(`hjay`). Kind: definition (data). -/
structure FibreStageInputs {Gp : Type} [AddCommGroup Gp] (Pt : Gp) (L : ℤ)
    (Q : StageChainsS P h28 hI hInj G HC) {s : ℕ} (hs : s ∈ G) : Type 1 where
  /-- the split-norm stage at the moving prime of the stage -/
  S : SplitNormStage Pt
  /-- the local degree-zero maps are onto -/
  honto : ∀ c : (stageFibreData P s).L.X 0, (stageFibreData P s).L.d 0 1 rfl c = 0 →
    ∃ w : (stageFibreData P s).U.X 0, (stageFibreData P s).U.d 0 1 rfl w = 0 ∧
      (stageFibreData P s).ι.f 0 0 rfl w = c
  /-- the local degree-one maps inject -/
  hinj : ∀ u : (stageFibreData P s).U.X 1, (stageFibreData P s).U.d 1 2 rfl u = 0 →
    (∃ c : (stageFibreData P s).L.X 0,
      (stageFibreData P s).ι.f 1 1 rfl u = (stageFibreData P s).L.d 0 1 rfl c) →
    ∃ w : (stageFibreData P s).U.X 0, (stageFibreData P s).U.d 0 1 rfl w = u
  /-- global cohomology in degree one -/
  H1 : Type
  [aH1 : AddCommGroup H1]
  /-- the class map -/
  cls : (stageFibreData P s).G.X 1 →+ H1
  /-- a cocycle with zero class is a coboundary -/
  hexact : ∀ c : (stageFibreData P s).G.X 1, (stageFibreData P s).G.d 1 2 rfl c = 0 →
    cls c = 0 → ∃ g : (stageFibreData P s).G.X 0, (stageFibreData P s).G.d 0 1 rfl g = c
  /-- the global Kummer map -/
  δ : Gp →+ H1
  /-- the global part of `z_s(0)` -/
  zG : (stageFibreData P s).G.X 1
  /-- the global part of `j_s(b₁)` -/
  jG : (stageFibreData P s).G.X 1
  /-- the local-condition part of `z_s(0)` -/
  zU : (stageFibreData P s).U.X 1
  /-- the local-condition part of `j_s(b₁)` -/
  jU : (stageFibreData P s).U.X 1
  /-- the local part of `z_s(0)` -/
  zL : (stageFibreData P s).L.X 0
  /-- the local part of `j_s(b₁)` -/
  jL : (stageFibreData P s).L.X 0
  hzG : (stageFibreData P s).G.d 1 2 rfl zG = 0
  hjG : (stageFibreData P s).G.d 1 2 rfl jG = 0
  hzU : (stageFibreData P s).U.d 1 2 rfl zU = 0
  hjU : (stageFibreData P s).U.d 1 2 rfl jU = 0
  hz : (stageFibreData P s).res.f 1 1 rfl zG - (stageFibreData P s).ι.f 1 1 rfl zU =
    (stageFibreData P s).L.d 0 1 rfl zL
  hj : (stageFibreData P s).res.f 1 1 rfl jG - (stageFibreData P s).ι.f 1 1 rfl jU =
    (stageFibreData P s).L.d 0 1 rfl jL
  /-- the class of `z_s(0)` is the Kummer class of the `L`-multiplied weighted point -/
  hzcls : cls zG = δ (L • S.W)
  /-- the class of `j_s(b₁)` is the Kummer class of the specified point -/
  hjcls : cls jG = δ Pt
  /-- the class cycle is the fibre image of the package's retained primitive class -/
  hzpin : (letI := (fib0 s).toAlgebra
    selBcEquiv (Rz s) (stageSelData P s) 1 (CMState.fibre0 (Q.gs s hs).st0).z) =
      ((zG, zU, zL) : selT (stageFibreData P s) 1)
  /-- lifted model coordinates of the Kummer cycle -/
  jay : Fin (Fintype.card (cD1 Q.m0 Q.m1 0)) → ℤ_[2]
  /-- they are the model coordinates of the Kummer cycle -/
  hjay : ∀ k, (CMState.fibre0 (Q.gs s hs).st0).R.p.f 1 1 rfl
    ((letI := (fib0 s).toAlgebra
      (selBcEquiv (Rz s) (stageSelData P s) 1).symm) ((jG, jU, jL) : selT (stageFibreData P s) 1))
      ((Fintype.equivFin (cD1 Q.m0 Q.m1 0)).symm k) =
    Ideal.Quotient.mk (twoAdicStage s) (jay k)

attribute [instance] FibreStageInputs.aH1

/-- The retained stage of a set of fibre inputs. Definition. -/
def FibreStageInputs.toRetained {Gp : Type} [AddCommGroup Gp] {Pt : Gp} {L : ℤ}
    {Q : StageChainsS P h28 hI hInj G HC} {s : ℕ} {hs : s ∈ G} (I : FibreStageInputs Pt L Q hs) :
    RetainedStage45 Pt L s (Fintype.card (cD1 Q.m0 Q.m1 0)) Q.m0 :=
  RetainedStage45.ofStageFibre Q hs I.S I.honto I.hinj I.H1 I.cls I.hexact I.δ I.zG I.jG I.zU I.jU
    I.zL I.jL I.hzG I.hjG I.hzU I.hjU I.hz I.hj I.hzcls I.hjcls I.hzpin I.jay I.hjay

/-- **Its model coordinates of `z_s(0)` are the package's** (`stageZeta`). PROVED. -/
theorem FibreStageInputs.toRetained_zeta {Gp : Type} [AddCommGroup Gp] {Pt : Gp} {L : ℤ}
    {Q : StageChainsS P h28 hI hInj G HC} {s : ℕ} {hs : s ∈ G} (I : FibreStageInputs Pt L Q hs)
    (a : cD1 Q.m0 Q.m1 0) :
    I.toRetained.zeta (Fintype.equivFin (cD1 Q.m0 Q.m1 0) a) = stageZeta Q.mats s a := by
  change stageZeta Q.mats s ((Fintype.equivFin (cD1 Q.m0 Q.m1 0)).symm
    (Fintype.equivFin (cD1 Q.m0 Q.m1 0) a)) = _
  rw [Equiv.symm_apply_apply]

/-- **Its model differential is the package's** (`stageD0`). PROVED. -/
theorem FibreStageInputs.toRetained_dC {Gp : Type} [AddCommGroup Gp] {Pt : Gp} {L : ℤ}
    {Q : StageChainsS P h28 hI hInj G HC} {s : ℕ} {hs : s ∈ G} (I : FibreStageInputs Pt L Q hs)
    (a : cD1 Q.m0 Q.m1 0) (b : Fin Q.m0) :
    I.toRetained.dC (Fintype.equivFin (cD1 Q.m0 Q.m1 0) a) b = stageD0 Q.mats s a b := by
  change stageD0 Q.mats s ((Fintype.equivFin (cD1 Q.m0 Q.m1 0)).symm
    (Fintype.equivFin (cD1 Q.m0 Q.m1 0) a)) b = _
  rw [Equiv.symm_apply_apply]

open Classical in
/-- **The stage data of (4.5) on the package's stage models from fibre stages at the retained
stages** (tex 3912–3921, 4401–4406). The stages `stage s` (all `s`) are the split-norm stages;
at a retained stage `s ∈ G` the fibre inputs `I s hs` have that stage, and (4.5) holds there by
`RetainedStage45.exists_witness`. Off the retained stages (a set outside the ultrafilter, which
no statement sees: every field is read along `U`) the Kummer coordinates and witnesses are `0`,
the convention of the stage matrices themselves. PROVED (a constructor). -/
def PackageStages45.ofStageFibres {Gp : Type} [AddCommGroup Gp] {Pt : Gp}
    (Q : StageChainsS P h28 hI hInj G HC) (U : Ultrafilter ℕ) (hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G)
    (L : ℤ) (hL : L ≠ 0) (stage : ℕ → SplitNormStage Pt)
    (I : ∀ s (hs : s ∈ G), FibreStageInputs Pt L Q hs) (hS : ∀ s (hs : s ∈ G), (I s hs).S = stage s) :
    PackageStages45 Q.mats U Pt where
  L := L
  hL := hL
  stage := stage
  jay := fun s a => if hs : s ∈ G then
    (I s hs).toRetained.jay (Fintype.equivFin (cD1 Q.m0 Q.m1 0) a) else 0
  vv := fun s => if hs : s ∈ G then Classical.choose (I s hs).toRetained.exists_witness else 0
  hstage := hG.mono fun s hs a => by
    have h := Classical.choose_spec (I s hs).toRetained.exists_witness
      (Fintype.equivFin (cD1 Q.m0 Q.m1 0) a)
    simp only [hs, ↓reduceDIte]
    generalize Classical.choose (I s hs).toRetained.exists_witness = v at h ⊢
    have hrow : ((I s hs).toRetained.dC *ᵥ v) (Fintype.equivFin (cD1 Q.m0 Q.m1 0) a) =
        (stageD0 Q.mats s *ᵥ v) a := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun b _ => by rw [FibreStageInputs.toRetained_dC]
    have hSa : (I s hs).toRetained.S.a = (stage s).a := by
      change (I s hs).S.a = _
      rw [hS s hs]
    rw [FibreStageInputs.toRetained_zeta, hrow, hSa] at h
    exact h

end Package

end ZInQ.Contrib.OneProof.MsHeegnerStages
