import ZInQKernel.Contrib.OneProof.Ms7Mx.Q2.StageMap

/-!
# Q2′, part 13: the stage comparison `ιₛ` (piece D of CP4)

Lemma 8.8 (M: tex 3470–3499, 5315–5324) at the stage `s`, read in the fibre `t = 0`.
The stage comparison is
`ιₛ = (Rz s ⊗ C_{S₀}(M_s))⁻¹ ∘ supportMap ∘ (Rz s ⊗ C_K → C_{Rz s ⊗ C_K})`.
`supportMap` is the support-change comparison of `stageSCD`:
* inflation with the twist dictionary `θ` on global cochains (`gS`);
* row R-K's map `μ_v` at the places above `2N`;
* the Kummer condition into the full one at the other old places;
* the local restriction of the global component at the new places;
* the residual identification `Rz s ⊗_{A_s} C(M_s) ≅ C(Rz s ⊗_{A_s} M_s)`
  (`residualSelmerHom`, bijective).

Contents.
* `ghomComp_apply'`, `gcxTr_full`, `gcxTr_full1`, `ghomBaseChange_comm` (PROVED): generic
  transport lemmas.
* `hres_old`, `hres_new` (PROVED): `res⁺ ∘ g = λ ∘ res + ι⁺ ∘ r` at the old and new places.
* `smul_thetaG`, `lamOld_eq`, `kummer_square` (PROVED): at the places above `2N`, `θ` read in
  the fibre is `1 ⊗ κ_v`, so the Kummer square of row R-K commutes.
* `hι_new`, `hι_full`, `hι_kum` (PROVED): `ι⁺ ∘ μ = λ ∘ ι` at the new, full and Kummer places.
* `stageSCD` (definition): the support-change data.
* `iotaStage` (definition): `ιₛ`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.Q2

open NumberField IsDedekindDomain TensorProduct
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx GHom)
open ZInQ.Manuscript.RC.SelmerComplex (GKS Gloc locMap inflMap Places locMap_compat ResMod natCx
  contCochains)
open ZInQ.Manuscript.RC.CoefModules (KS TorsS CoefMod quadChar intUnitsTo FullTorsion Mcoef MinS
  galS)
open ZInQ.Manuscript.RC.TwistDictionary (twistK)
open ZInQ.Manuscript.RC.LambdaCoef (TateS projLev continuous_projLev Lev resN TateS.pt_padicSmul)
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Manuscript.RC.Wiring (StageRing stageCompModule)
open ZInQ.Manuscript.RC.KummerMaps (acoefConst)
open ZInQ.Contrib.OneProof.MsHeegnerStages (Rz fib0)
open ZInQ.Contrib.RC53Assist.ResidualFiniteness (BCoef bcTmul)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (gcxBaseChange)
open ZInQ.Manuscript.RC.SelmerComplex (localCx piCx piLift selData natHom resCochains)
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (SupportChangeData supportMap zeroGHom idGHom
  ghomComp)
open ZInQ.Contrib.RC53Assist.ResidualFiniteness (residualConditions residualSelmerHom
  residualSelmerHom_bijective localBaseChangeHom ghomBaseChange selDataBaseChange
  selBaseChangeHom natCochainsBaseChangeHomOf_bijective)
open ZInQ.Manuscript.RC.CoefModules (CondAt fullAt kummerAt IsOpenKer)
open ZInQ.Contrib.CloudB3E2.NormCochain (alphaStage alphaShap stageCondsK condK PsiTrivialAt2N
  isLocallyQuadAt_stage)
open ZInQ.Manuscript.RC.KummerMaps (kummerIotaS kummerIotaS_smul isElliptic_localTwist
  ne_zero_of_sqrt localTwist)
open ZInQ.Manuscript.RC53Assist.CentralKummer (tateKummerSelData tateKummerCondition
  tateKummerConditionι)
open ZInQ.Manuscript.RC.Wiring (presGv presLoc presCondS genuineUq genuineLq)

attribute [local instance] fibAlgebra stageCompModule
  ZInQ.Manuscript.RC.Wiring.stageComp_smulCommClass ZInQ.Contrib.CloudB3E2.NormCochain.stageIsoA
  stageRz_tower stageRz_comm

variable {K : Type} [Field K] [NumberField K] {S S₀ : Set (HeightOneSpectrum (𝓞 K))}
  (hS : S ⊆ S₀) (E : WeierstrassCurve K) [E.IsElliptic] (s : ℕ) [NeZero s] (sh : KS K S₀)
  {h : K} (hsh : sh ^ 2 = algebraMap K (KS K S₀) h) (hsh0 : sh ≠ 0)
  (hFullE : FullTorsion K S₀ E (2 ^ s)) [TopologicalSpace (Acoef s)] [DiscreteTopology (Acoef s)]
  {Δ : Type} [CommGroup Δ] [Finite Δ] (π : GKS K S₀ →* Δ) (ψ : Δ →* (Acoef s)ˣ)
  [IsOpenKer (alphaShap sh hsh hsh0 π)] [IsOpenKer (alphaStage s sh hsh hsh0 π ψ)]
  (P : Set (HeightOneSpectrum (𝓞 K))) (hΨ : PsiTrivialAt2N s π ψ P)
  [(twistK E h).IsElliptic] (hFullW : ∀ n : ℕ, FullTorsion K S (twistK E h) (2 ^ n))
  (v₀ : HeightOneSpectrum (𝓞 K)) [TopologicalSpace (StageRing s)] [DiscreteTopology (StageRing s)]
  (hα : ∀ g, acoefConst s (NeZero.ne s) (alphaStage s sh hsh hsh0 π ψ g) =
    ((quadChar sh hsh hsh0 g : ℤˣ) : ℤ))
  (place : Empty × Bool → Places K S₀)
  (X : (j : Empty × Bool) → TopRep.{0} (StageRing s)
    (ZInQ.Contrib.CloudB3RC53.RankCounts.GUr K (place j).1))
  (EU : ∀ j, ZInQ.Manuscript.RC.Limits.SplitInclusion
    (genuineUq K S₀ (StageRing s) (place j) (X j))
    (genuineLq K S₀ (StageRing s) (MinS (Set.Subset.refl S₀) E s (alphaStage s sh hsh hsh0 π ψ))
      (place j)))

/-- `(F ≫ G) y = G (F y)` for the graded composite. PROVED. -/
theorem ghomComp_apply' {R : Type} [CommRing R] {A B C : GCx R} (F : GHom A B) (G : GHom B C)
    (n : ℤ) (y : A.X n) : (ghomComp F G).f n n rfl y = G.f n n rfl (F.f n n rfl y) :=
  rfl

/-- A transported map into the full condition, read through the condition map and the residual
identification, is the original global-then-local map. PROVED. -/
theorem gcxTr_full {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {U L : GCx A}
    {L' X Y : GCx B} (e : U = L) (i : GHom U L) (hi : HEq i (idGHom L))
    (lbc : GHom (gcxBaseChange B L) L') (hb : ∀ n, Function.Bijective (lbc.f n n rfl))
    (g : GHom X Y) (r : GHom Y L') (n : ℤ) (x : X.X n) :
    lbc.f n n rfl ((ghomBaseChange B i).f n n rfl
      ((gcxTr e (ghomComp (ghomComp g r) (ghomInv lbc hb))).f n n rfl x)) =
      r.f n n rfl (g.f n n rfl x) := by
  subst e
  cases eq_of_heq hi
  change lbc.f n n rfl ((ghomBaseChange B (idGHom U)).f n n rfl
    ((ghomInv lbc hb).f n n rfl (r.f n n rfl (g.f n n rfl x)))) = _
  rw [ghomBaseChange_idGHom_apply]
  exact ghomInv_apply lbc hb n _

/-- The variant of `gcxTr_full` for a map `r ∘ (residual identification)⁻¹`. PROVED. -/
theorem gcxTr_full1 {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {U L : GCx A}
    {L' X : GCx B} (e : U = L) (i : GHom U L) (hi : HEq i (idGHom L))
    (lbc : GHom (gcxBaseChange B L) L') (hb : ∀ n, Function.Bijective (lbc.f n n rfl))
    (r : GHom X L') (n : ℤ) (x : X.X n) :
    lbc.f n n rfl ((ghomBaseChange B i).f n n rfl
      ((gcxTr e (ghomComp r (ghomInv lbc hb))).f n n rfl x)) = r.f n n rfl x := by
  subst e
  cases eq_of_heq hi
  change lbc.f n n rfl ((ghomBaseChange B (idGHom U)).f n n rfl
    ((ghomInv lbc hb).f n n rfl (r.f n n rfl x))) = _
  rw [ghomBaseChange_idGHom_apply]
  exact ghomInv_apply lbc hb n _

/-- Base change preserves commuting squares (in one degree). PROVED. -/
theorem ghomBaseChange_comm {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    {C D D' E : GCx A} (F : GHom C D) (G : GHom D E) (F' : GHom C D') (G' : GHom D' E) (n : ℤ)
    (h : ∀ x, G.f n n rfl (F.f n n rfl x) = G'.f n n rfl (F'.f n n rfl x))
    (y : (gcxBaseChange B C).X n) :
    (ghomBaseChange B G).f n n rfl ((ghomBaseChange B F).f n n rfl y) =
      (ghomBaseChange B G').f n n rfl ((ghomBaseChange B F').f n n rfl y) := by
  have hc : ((G.f n n rfl).baseChange B).comp ((F.f n n rfl).baseChange B) =
      ((G'.f n n rfl).baseChange B).comp ((F'.f n n rfl).baseChange B) := by
    rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp,
      LinearMap.ext (f := (G.f n n rfl).comp (F.f n n rfl))
        (g := (G'.f n n rfl).comp (F'.f n n rfl)) h]
  exact LinearMap.congr_fun hc y

omit [TopologicalSpace (Acoef s)] [DiscreteTopology (Acoef s)] [Finite Δ]
  [IsOpenKer (alphaShap sh hsh hsh0 π)] [TopologicalSpace (StageRing s)]
  [DiscreteTopology (StageRing s)] in
open scoped Classical in
include hα in
/-- At an old place, on pure tensors: `res_w (b • θ ∘ f ∘ inflⁿ) = λ_old (b ⊗ res_w f)`. PROVED. -/
theorem hres_old_tmul (w₀ : Places K S₀) (hw : w₀.1 ∈ S) (n : ℕ) (b : Rz s)
    (f : (contCochains ℤ_[2] (GKS K S) (TateS K S (twistK E h))).X n) :
    (natHom (resCochains (k := Rz s) (locMap K S₀ w₀.1))).f n n rfl
        ((gS hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα).f n n rfl (b ⊗ₜ[ℤ_[2]] f)) =
      (lamOld hS E h hFullW s hFullE sh hsh hsh0 (alphaStage s sh hsh hsh0 π ψ) v₀
        (NeZero.ne s) hα w₀.1).f n n rfl
          ((ghomBaseChange (Rz s) (piProjG _ (⟨w₀.1, hw⟩ : Places K S))).f n n rfl
            ((ghomBaseChange (Rz s) (tateKummerSelData S (twistK E h) hFullW).res).f n n rfl
              (b ⊗ₜ[ℤ_[2]] f))) := by
  have e1 : (gS hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα).f n n rfl (b ⊗ₜ[ℤ_[2]] f) =
      b • inflAdd (inflMap K hS)
        (thetaG E h hFullW s hFullE sh hsh hsh0 (alphaStage s sh hsh hsh0 π ψ) v₀)
        (thetaG_continuous E h hFullW s hFullE sh hsh hsh0 (alphaStage s sh hsh hsh0 π ψ) v₀)
        n f :=
    inflLiftHom_tmul _ _ _ _ _ n b f
  rw [e1]
  have e2 : (lamOld hS E h hFullW s hFullE sh hsh hsh0 (alphaStage s sh hsh hsh0 π ψ) v₀
      (NeZero.ne s) hα w₀.1).f n n rfl
        ((ghomBaseChange (Rz s) (piProjG _ (⟨w₀.1, hw⟩ : Places K S))).f n n rfl
          ((ghomBaseChange (Rz s) (tateKummerSelData S (twistK E h) hFullW).res).f n n rfl
            (b ⊗ₜ[ℤ_[2]] f))) =
      b • inflAdd (ContinuousMonoidHom.id (Gloc K w₀.1))
        (thetaL E h hFullW s hFullE sh hsh hsh0 (alphaStage s sh hsh hsh0 π ψ) v₀ w₀.1)
        (thetaL_continuous E h hFullW s hFullE sh hsh hsh0 (alphaStage s sh hsh hsh0 π ψ) v₀
          w₀.1) n (((resCochains (k := ℤ_[2]) (locMap K S w₀.1)).f n).hom f) :=
    inflLiftHom_tmul _ _ _ _ _ n b _
  rw [e2]
  exact (LinearMap.map_smul _ b _).trans (congrArg (b • ·) (res_inflAdd hS E h hFullW s hFullE
    sh hsh hsh0 (alphaStage s sh hsh hsh0 π ψ) v₀ w₀.1 n f))

omit [TopologicalSpace (Acoef s)] [DiscreteTopology (Acoef s)] [Finite Δ]
  [IsOpenKer (alphaShap sh hsh hsh0 π)] [TopologicalSpace (StageRing s)]
  [DiscreteTopology (StageRing s)] in
open scoped Classical in
include hα in
/-- At an old place: `res_w ∘ g = λ_old ∘ proj_w ∘ res`. PROVED. -/
theorem hres_old_main (w₀ : Places K S₀) (hw : w₀.1 ∈ S) (n : ℕ)
    (a : (gcxBaseChange (Rz s) (tateKummerSelData S (twistK E h) hFullW).G).X n) :
    (natHom (resCochains (k := Rz s) (locMap K S₀ w₀.1))).f n n rfl
        ((gS hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα).f n n rfl a) =
      (lamOld hS E h hFullW s hFullE sh hsh hsh0 (alphaStage s sh hsh hsh0 π ψ) v₀
        (NeZero.ne s) hα w₀.1).f n n rfl
          ((ghomBaseChange (Rz s) (piProjG _ (⟨w₀.1, hw⟩ : Places K S))).f n n rfl
            ((ghomBaseChange (Rz s) (tateKummerSelData S (twistK E h) hFullW).res).f n n rfl
              a)) := by
  let F₁ := ((natHom (resCochains (k := Rz s) (locMap K S₀ w₀.1))).f n n rfl).comp
      ((gS hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα).f n n rfl)
  let F₂ := ((lamOld hS E h hFullW s hFullE sh hsh hsh0 (alphaStage s sh hsh hsh0 π ψ) v₀
        (NeZero.ne s) hα w₀.1).f n n rfl).comp
        (((ghomBaseChange (Rz s) (piProjG _ (⟨w₀.1, hw⟩ : Places K S))).f n n rfl).comp
          ((ghomBaseChange (Rz s) (tateKummerSelData S (twistK E h) hFullW).res).f n n rfl))
  have key : ∀ y, F₁ y = F₂ y := by
    intro y
    induction y using TensorProduct.inductionOn with
    | add x y hx hy =>
      exact (F₁.map_add x y).trans ((congrArg₂ (· + ·) hx hy).trans (F₂.map_add x y).symm)
    | tmul b f => exact hres_old_tmul hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα w₀ hw n b f
  exact key a

open scoped Classical in
include hα in
/-- **`res⁺ ∘ g = λ ∘ res + ι⁺ ∘ r` at an old place** (`r_w = 0`). PROVED. -/
theorem hres_old (hPS : P ⊆ S) (w₀ : Places K S₀) (hw : w₀.1 ∈ S) (n : ℕ)
    (a : (gcxBaseChange (Rz s) (tateKummerSelData S (twistK E h) hFullW).G).X n) :
    (natHom (resCochains (k := Rz s) (locMap K S₀ w₀.1))).f n n rfl
        ((gS hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα).f n n rfl a) =
      (lamComp hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα place (.inl w₀)).f n n rfl
          ((ghomBaseChange (Rz s) (tateKummerSelData S (twistK E h) hFullW).res).f n n rfl a) +
        ((residualConditions (StageRing s) (Rz s) (GKS K S₀) (presGv K S₀ S₀ place)
          (presLoc K S₀ S₀ place) _ (stConds E s sh hsh hsh0 hFullE π ψ P hΨ place X EU)).i
            (.inl w₀)).f n n rfl
          ((rComp hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU hPS (.inl w₀)).f
            n n rfl a) := by
  have h0 : (rComp hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU hPS
      (.inl w₀)).f n n rfl a = 0 := by
    rw [rComp, dite_eq_left hw]
    rfl
  have hl : ∀ y, (lamComp hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα place (.inl w₀)).f n n rfl y =
      (lamOld hS E h hFullW s hFullE sh hsh hsh0 (alphaStage s sh hsh hsh0 π ψ) v₀
        (NeZero.ne s) hα w₀.1).f n n rfl
        ((ghomBaseChange (Rz s) (piProjG _ (⟨w₀.1, hw⟩ : Places K S))).f n n rfl y) := by
    intro y
    rw [lamComp, dite_eq_left hw]
    exact ghomComp_apply' _ _ _ _
  have hι0 : ((residualConditions (StageRing s) (Rz s) (GKS K S₀) (presGv K S₀ S₀ place)
      (presLoc K S₀ S₀ place) _ (stConds E s sh hsh hsh0 hFullE π ψ P hΨ place X EU)).i
        (.inl w₀)).f n n rfl
      ((rComp hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU hPS (.inl w₀)).f
        n n rfl a) = 0 := by
    rw [h0]
    exact LinearMap.map_zero _
  rw [hι0]
  refine Eq.trans ?_ (add_zero _).symm
  refine Eq.trans ?_ (hl _).symm
  exact hres_old_main hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα w₀ hw n a

open scoped Classical in
include hα in
/-- **`res⁺ ∘ g = λ ∘ res + ι⁺ ∘ r` at a new place** (`λ_w = 0`; `ι⁺_w ∘ r_w = res_w ∘ g` through
the full condition). PROVED. -/
theorem hres_new (hPS : P ⊆ S) (w₀ : Places K S₀) (hw : w₀.1 ∉ S) (n : ℤ)
    (a : (gcxBaseChange (Rz s) (tateKummerSelData S (twistK E h) hFullW).G).X n) :
    (natHom (resCochains (k := Rz s) (locMap K S₀ w₀.1))).f n n rfl
        ((gS hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα).f n n rfl a) =
      (lamComp hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα place (.inl w₀)).f n n rfl
          ((ghomBaseChange (Rz s) (tateKummerSelData S (twistK E h) hFullW).res).f n n rfl a) +
        ((residualConditions (StageRing s) (Rz s) (GKS K S₀) (presGv K S₀ S₀ place)
          (presLoc K S₀ S₀ place) _ (stConds E s sh hsh hsh0 hFullE π ψ P hΨ place X EU)).i
            (.inl w₀)).f n n rfl
          ((rComp hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU hPS (.inl w₀)).f
            n n rfl a) := by
  have h0 : (lamComp hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα place (.inl w₀)).f n n rfl
      ((ghomBaseChange (Rz s) (tateKummerSelData S (twistK E h) hFullW).res).f n n rfl a) = 0 := by
    rw [lamComp, dite_eq_right hw]
    rfl
  have h1 : (rComp hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU hPS
      (.inl w₀)).f n n rfl a =
      (rNew hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU hPS w₀ hw).f n n rfl a := by
    rw [rComp, dite_eq_right hw]
  simp only [h0, h1]
  refine Eq.trans ?_ (zero_add _).symm
  rw [rNew]
  refine Eq.trans ?_ (ghomComp_apply' _ _ _ _).symm
  exact (gcxTr_full _ _ (condK_eq_full_i E s sh hsh hsh0 hFullE π ψ P hΨ w₀
    (show w₀.1 ∉ P from fun hP => hw (hPS hP))) _ _ _ _ n a).symm

omit [NeZero s] [TopologicalSpace (Acoef s)] [DiscreteTopology (Acoef s)] [Finite Δ]
  [IsOpenKer (alphaShap sh hsh hsh0 π)] [IsOpenKer (alphaStage s sh hsh hsh0 π ψ)]
  [TopologicalSpace (StageRing s)] [DiscreteTopology (StageRing s)] in
/-- **`b • θ(t) = b ⊗ ι_w(j(t))`** for every place `w` (the dictionary does not depend on the
place, `dictAt_indep`). PROVED. -/
theorem smul_thetaG (w : HeightOneSpectrum (𝓞 K)) (b : Rz s) (t : TateS K S (twistK E h)) :
    b • thetaG E h hFullW s hFullE sh hsh hsh0 (alphaStage s sh hsh hsh0 π ψ) v₀ t =
      bcTmul (StageRing s) (Rz s) (MinS (Set.Subset.refl S₀) E s (alphaStage s sh hsh hsh0 π ψ)) b
        (ZInQ.Manuscript.RC.KummerMaps.oneTmul (Acoef s) (alphaStage s sh hsh hsh0 π ψ)
          (TorsS K S₀ E ((2 ^ s : ℕ) : ℤ)) (dictPt E h hFullW s hFullE sh hsh hsh0 w t)) := by
  rw [thetaG_apply, dictAt_indep E h hFullW s hFullE sh hsh hsh0 v₀ w]
  change b • (((rzEquiv s).symm 1 : Rz s) ⊗ₜ[StageRing s]
      (ZInQ.Manuscript.RC.KummerMaps.oneTmul (Acoef s) (alphaStage s sh hsh hsh0 π ψ)
        (TorsS K S₀ E ((2 ^ s : ℕ) : ℤ)) (dictPt E h hFullW s hFullE sh hsh hsh0 w t) :
        MinS (Set.Subset.refl S₀) E s (alphaStage s sh hsh hsh0 π ψ))) =
    b ⊗ₜ[StageRing s]
      (ZInQ.Manuscript.RC.KummerMaps.oneTmul (Acoef s) (alphaStage s sh hsh hsh0 π ψ)
        (TorsS K S₀ E ((2 ^ s : ℕ) : ℤ)) (dictPt E h hFullW s hFullE sh hsh hsh0 w t) :
        MinS (Set.Subset.refl S₀) E s (alphaStage s sh hsh hsh0 π ψ))
  rw [map_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

omit [TopologicalSpace (Acoef s)] [DiscreteTopology (Acoef s)] [Finite Δ]
  [IsOpenKer (alphaShap sh hsh hsh0 π)] [TopologicalSpace (StageRing s)]
  [DiscreteTopology (StageRing s)] in
open scoped Classical in
include hα in
/-- **`λ_old (b ⊗ f) = (residual identification) (b ⊗ κ_w ∘ f)`**: in the fibre `t = 0`, `θ` read
at `w` is `1 ⊗ κ_w`. PROVED. -/
theorem lamOld_eq (w₀ : Places K S₀) (n : ℕ) (b : Rz s)
    (f : (contCochains ℤ_[2] (Gloc K w₀.1)
      (ResMod (locMap K S w₀.1) (TateS K S (twistK E h)))).X n) :
    haveI := isElliptic_localTwist E (ne_zero_of_sqrt sh hsh hsh0) w₀.1
    (lamOld hS E h hFullW s hFullE sh hsh hsh0 (alphaStage s sh hsh hsh0 π ψ) v₀ (NeZero.ne s) hα
      w₀.1).f n n rfl (b ⊗ₜ[ℤ_[2]] f) =
    (localBaseChangeHom (StageRing s) (Rz s) (GKS K S₀) (fun v : Places K S₀ => Gloc K v.1)
      (fun v => locMap K S₀ v.1) (MinS (Set.Subset.refl S₀) E s (alphaStage s sh hsh hsh0 π ψ))
      w₀).f n n rfl
      (b ⊗ₜ[StageRing s] (ZInQ.Manuscript.RC.SelmerComplex.contSubCx (StageRing s) (Gloc K w₀.1)
        (ResMod (locMap K S₀ w₀.1)
          (MinS (Set.Subset.refl S₀) E s (alphaStage s sh hsh hsh0 π ψ)))).ofSub
        (kapC (StageRing s) (kapV E s sh hsh hsh0 hFullE π ψ hFullW w₀)
          (kapV_continuous E s sh hsh hsh0 hFullE π ψ hFullW w₀) n
          ((ZInQ.Manuscript.RC.SelmerComplex.contSubCx ℤ_[2] (Gloc K w₀.1)
            (ResMod (locMap K S w₀.1) (TateS K S (twistK E h)))).el f))) := by
  have e : (lamOld hS E h hFullW s hFullE sh hsh hsh0 (alphaStage s sh hsh hsh0 π ψ) v₀
      (NeZero.ne s) hα w₀.1).f n n rfl (b ⊗ₜ[ℤ_[2]] f) =
      b • inflAdd (ContinuousMonoidHom.id (Gloc K w₀.1))
        (thetaL E h hFullW s hFullE sh hsh hsh0 (alphaStage s sh hsh hsh0 π ψ) v₀ w₀.1)
        (thetaL_continuous E h hFullW s hFullE sh hsh hsh0 (alphaStage s sh hsh hsh0 π ψ) v₀
          w₀.1) n f :=
    inflLiftHom_tmul _ _ _ _ _ n b f
  refine e.trans ?_
  apply Subtype.ext
  funext x
  exact smul_thetaG E s sh hsh hsh0 hFullE π ψ hFullW v₀ w₀.1 b _

omit [TopologicalSpace (StageRing s)] [DiscreteTopology (StageRing s)] in
open scoped Classical in
include hα in
/-- **The Kummer square** at a place above `2N`: the residual identification after
`ι(Kummer) ∘ μ_v` (row R-K's map) is `λ_old` after the Kummer condition map of `C_K`. PROVED. -/
theorem kummer_square (w₀ : Places K S₀) (hP : w₀.1 ∈ P) (n : ℕ)
    (y : (gcxBaseChange (Rz s) (tateKummerCondition (twistK E h) hFullW w₀.1)).X n) :
    haveI := isElliptic_localTwist E (ne_zero_of_sqrt sh hsh hsh0) w₀.1
    (localBaseChangeHom (StageRing s) (Rz s) (GKS K S₀) (fun v : Places K S₀ => Gloc K v.1)
      (fun v => locMap K S₀ v.1) (MinS (Set.Subset.refl S₀) E s (alphaStage s sh hsh hsh0 π ψ))
      w₀).f n n rfl
      ((ghomBaseChange (Rz s) (kummerAt (k := StageRing s) ⟨w₀.1, (Set.Subset.refl S₀) w₀.2⟩
          (localTwist E h w₀.1) (2 ^ s)
          (kummerIotaS (Set.Subset.refl S₀) E s sh hsh hsh0 (alphaStage s sh hsh hsh0 π ψ) hFullE
            ⟨w₀.1, (Set.Subset.refl S₀) w₀.2⟩)
          (kummerIotaS_smul (Set.Subset.refl S₀) E s sh hsh hsh0 (alphaStage s sh hsh hsh0 π ψ)
            hFullE ⟨w₀.1, (Set.Subset.refl S₀) w₀.2⟩
            (isLocallyQuadAt_stage s sh hsh hsh0 π ψ hΨ w₀.1 hP))).i).f n n rfl
        ((muV E s sh hsh hsh0 hFullE π ψ hFullW w₀
          (isLocallyQuadAt_stage s sh hsh hsh0 π ψ hΨ w₀.1 hP)).f n n rfl y)) =
    (lamOld hS E h hFullW s hFullE sh hsh hsh0 (alphaStage s sh hsh hsh0 π ψ) v₀ (NeZero.ne s) hα
      w₀.1).f n n rfl
      ((ghomBaseChange (Rz s) (tateKummerConditionι (twistK E h) hFullW w₀.1)).f n n rfl y) := by
  have := isElliptic_localTwist E (ne_zero_of_sqrt sh hsh hsh0) w₀.1
  let F₁ := ((localBaseChangeHom (StageRing s) (Rz s) (GKS K S₀)
      (fun v : Places K S₀ => Gloc K v.1) (fun v => locMap K S₀ v.1)
      (MinS (Set.Subset.refl S₀) E s (alphaStage s sh hsh hsh0 π ψ)) w₀).f n n rfl).comp
    (((ghomBaseChange (Rz s) (kummerAt (k := StageRing s) ⟨w₀.1, (Set.Subset.refl S₀) w₀.2⟩
          (localTwist E h w₀.1) (2 ^ s)
          (kummerIotaS (Set.Subset.refl S₀) E s sh hsh hsh0 (alphaStage s sh hsh hsh0 π ψ) hFullE
            ⟨w₀.1, (Set.Subset.refl S₀) w₀.2⟩)
          (kummerIotaS_smul (Set.Subset.refl S₀) E s sh hsh hsh0 (alphaStage s sh hsh hsh0 π ψ)
            hFullE ⟨w₀.1, (Set.Subset.refl S₀) w₀.2⟩
            (isLocallyQuadAt_stage s sh hsh hsh0 π ψ hΨ w₀.1 hP))).i).f n n rfl).comp
      ((muV E s sh hsh hsh0 hFullE π ψ hFullW w₀
          (isLocallyQuadAt_stage s sh hsh hsh0 π ψ hΨ w₀.1 hP)).f n n rfl))
  let F₂ := ((lamOld hS E h hFullW s hFullE sh hsh hsh0 (alphaStage s sh hsh hsh0 π ψ) v₀
      (NeZero.ne s) hα w₀.1).f n n rfl).comp
    ((ghomBaseChange (Rz s) (tateKummerConditionι (twistK E h) hFullW w₀.1)).f n n rfl)
  have key : ∀ z, F₁ z = F₂ z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add x z hx hz =>
      exact (F₁.map_add x z).trans ((congrArg₂ (· + ·) hx hz).trans (F₂.map_add x z).symm)
    | tmul b c =>
      exact (congrArg (fun z => (localBaseChangeHom (StageRing s) (Rz s) (GKS K S₀)
          (fun v : Places K S₀ => Gloc K v.1) (fun v => locMap K S₀ v.1)
          (MinS (Set.Subset.refl S₀) E s (alphaStage s sh hsh hsh0 π ψ)) w₀).f n n rfl
          ((ghomBaseChange (Rz s) (kummerAt (k := StageRing s) ⟨w₀.1, (Set.Subset.refl S₀) w₀.2⟩
            (localTwist E h w₀.1) (2 ^ s)
            (kummerIotaS (Set.Subset.refl S₀) E s sh hsh hsh0 (alphaStage s sh hsh hsh0 π ψ) hFullE
              ⟨w₀.1, (Set.Subset.refl S₀) w₀.2⟩)
            (kummerIotaS_smul (Set.Subset.refl S₀) E s sh hsh hsh0 (alphaStage s sh hsh hsh0 π ψ)
              hFullE ⟨w₀.1, (Set.Subset.refl S₀) w₀.2⟩
              (isLocallyQuadAt_stage s sh hsh hsh0 π ψ hΨ w₀.1 hP))).i).f n n rfl z))
          (condPsi_tmul _ _ _ _ _ _ _ n b c)).trans
        (lamOld_eq hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα w₀ n b _).symm
  exact key y

omit [E.IsElliptic] [NeZero s] [TopologicalSpace (Acoef s)] [DiscreteTopology (Acoef s)]
  [TopologicalSpace (StageRing s)] [DiscreteTopology (StageRing s)] in
open scoped Classical in
/-- The Kummer conditions of `C_K` read at an old place: `proj_w ∘ ι = ι_w ∘ proj_w`. PROVED. -/
theorem kum_comm (w₀ : Places K S₀) (hw : w₀.1 ∈ S) (n : ℤ)
    (u : (gcxBaseChange (Rz s) (tateKummerSelData S (twistK E h) hFullW).U).X n) :
    (kumToLoc E h hFullW s w₀ hw).f n n rfl u =
      (ghomBaseChange (Rz s) (piProjG _ (⟨w₀.1, hw⟩ : Places K S))).f n n rfl
        ((ghomBaseChange (Rz s) (tateKummerSelData S (twistK E h) hFullW).ι).f n n rfl u) :=
  (ghomComp_apply' _ _ n u).trans (ghomBaseChange_comm
    (piProjG (ZInQ.Manuscript.RC53Assist.CentralKummer.tateKummerLocalConditions S (twistK E h)
      hFullW).U (⟨w₀.1, hw⟩ : Places K S))
    (tateKummerConditionι (twistK E h) hFullW w₀.1)
    (tateKummerSelData S (twistK E h) hFullW).ι
    (piProjG (localCx ℤ_[2] (GKS K S) (fun v : Places K S => Gloc K v.1)
      (fun v => locMap K S v.1) (TateS K S (twistK E h))) (⟨w₀.1, hw⟩ : Places K S))
    n (fun _ => rfl) u)

open scoped Classical in
include hα in
/-- **`ι⁺ ∘ μ = λ ∘ ι` at a new place** (both sides vanish). PROVED. -/
theorem hι_new (w₀ : Places K S₀) (hw : w₀.1 ∉ S) (n : ℤ)
    (u : (gcxBaseChange (Rz s) (tateKummerSelData S (twistK E h) hFullW).U).X n) :
    ((residualConditions (StageRing s) (Rz s) (GKS K S₀) (presGv K S₀ S₀ place)
      (presLoc K S₀ S₀ place) _ (stConds E s sh hsh hsh0 hFullE π ψ P hΨ place X EU)).i
        (.inl w₀)).f n n rfl
      ((muComp hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU (.inl w₀)).f n n rfl u) =
    (lamComp hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα place (.inl w₀)).f n n rfl
      ((ghomBaseChange (Rz s) (tateKummerSelData S (twistK E h) hFullW).ι).f n n rfl u) := by
  have h0 : (muComp hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU
      (.inl w₀)).f n n rfl u = 0 := by
    rw [muComp, dite_eq_right hw]
    rfl
  have h1 : (lamComp hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα place (.inl w₀)).f n n rfl
      ((ghomBaseChange (Rz s) (tateKummerSelData S (twistK E h) hFullW).ι).f n n rfl u) = 0 := by
    rw [lamComp, dite_eq_right hw]
    rfl
  simp only [h0, h1]
  exact LinearMap.map_zero _

open scoped Classical in
include hα in
/-- **`ι⁺ ∘ μ = λ ∘ ι` at an old place outside `P`** (the Kummer condition into the full one).
PROVED. -/
theorem hι_full (w₀ : Places K S₀) (hw : w₀.1 ∈ S) (hP : w₀.1 ∉ P) (n : ℤ)
    (u : (gcxBaseChange (Rz s) (tateKummerSelData S (twistK E h) hFullW).U).X n) :
    ((residualConditions (StageRing s) (Rz s) (GKS K S₀) (presGv K S₀ S₀ place)
      (presLoc K S₀ S₀ place) _ (stConds E s sh hsh hsh0 hFullE π ψ P hΨ place X EU)).i
        (.inl w₀)).f n n rfl
      ((muComp hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU (.inl w₀)).f n n rfl u) =
    (lamComp hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα place (.inl w₀)).f n n rfl
      ((ghomBaseChange (Rz s) (tateKummerSelData S (twistK E h) hFullW).ι).f n n rfl u) := by
  have hm : (muComp hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU
      (.inl w₀)).f n n rfl u =
      (fulLoc hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU w₀ hP).f n n rfl
        ((kumToLoc E h hFullW s w₀ hw).f n n rfl u) := by
    rw [muComp, dite_eq_left hw, dite_eq_right hP]
    exact ghomComp_apply' _ _ _ _
  have hl : (lamComp hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα place (.inl w₀)).f n n rfl
      ((ghomBaseChange (Rz s) (tateKummerSelData S (twistK E h) hFullW).ι).f n n rfl u) =
      (lamOld hS E h hFullW s hFullE sh hsh hsh0 (alphaStage s sh hsh hsh0 π ψ) v₀
        (NeZero.ne s) hα w₀.1).f n n rfl
        ((ghomBaseChange (Rz s) (piProjG _ (⟨w₀.1, hw⟩ : Places K S))).f n n rfl
          ((ghomBaseChange (Rz s) (tateKummerSelData S (twistK E h) hFullW).ι).f n n rfl u)) := by
    rw [lamComp, dite_eq_left hw]
    exact ghomComp_apply' _ _ _ _
  simp only [hm, hl]
  refine Eq.trans (ghomComp_apply' _ _ _ _) ?_
  rw [fulLoc]
  refine (gcxTr_full1 _ _ (condK_eq_full_i E s sh hsh hsh0 hFullE π ψ P hΨ w₀ hP) _ _ _ n _).trans
    ?_
  exact congrArg _ (kum_comm E s hFullW w₀ hw n u)

open scoped Classical in
include hα in
/-- **`ι⁺ ∘ μ = λ ∘ ι` at a place above `2N`** (row R-K's map; the Kummer square). PROVED. -/
theorem hι_kum (w₀ : Places K S₀) (hw : w₀.1 ∈ S) (hP : w₀.1 ∈ P) (n : ℕ)
    (u : (gcxBaseChange (Rz s) (tateKummerSelData S (twistK E h) hFullW).U).X n) :
    ((residualConditions (StageRing s) (Rz s) (GKS K S₀) (presGv K S₀ S₀ place)
      (presLoc K S₀ S₀ place) _ (stConds E s sh hsh hsh0 hFullE π ψ P hΨ place X EU)).i
        (.inl w₀)).f n n rfl
      ((muComp hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU (.inl w₀)).f n n rfl u) =
    (lamComp hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα place (.inl w₀)).f n n rfl
      ((ghomBaseChange (Rz s) (tateKummerSelData S (twistK E h) hFullW).ι).f n n rfl u) := by
  have := isElliptic_localTwist E (ne_zero_of_sqrt sh hsh hsh0) w₀.1
  have hm : (muComp hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU
      (.inl w₀)).f n n rfl u =
      (gcxTr (condK_eq_kum_U E s sh hsh hsh0 hFullE π ψ P hΨ w₀ hP)
        (muV E s sh hsh hsh0 hFullE π ψ hFullW w₀
          (isLocallyQuadAt_stage s sh hsh hsh0 π ψ hΨ w₀.1 hP))).f n n rfl
        ((ghomBaseChange (Rz s) (piProjG _ (⟨w₀.1, hw⟩ : Places K S))).f n n rfl u) := by
    rw [muComp, dite_eq_left hw, dite_eq_left hP]
    exact ghomComp_apply' _ _ _ _
  have hl : (lamComp hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα place (.inl w₀)).f n n rfl
      ((ghomBaseChange (Rz s) (tateKummerSelData S (twistK E h) hFullW).ι).f n n rfl u) =
      (lamOld hS E h hFullW s hFullE sh hsh hsh0 (alphaStage s sh hsh hsh0 π ψ) v₀
        (NeZero.ne s) hα w₀.1).f n n rfl
        ((ghomBaseChange (Rz s) (piProjG _ (⟨w₀.1, hw⟩ : Places K S))).f n n rfl
          ((ghomBaseChange (Rz s) (tateKummerSelData S (twistK E h) hFullW).ι).f n n rfl u)) := by
    rw [lamComp, dite_eq_left hw]
    exact ghomComp_apply' _ _ _ _
  simp only [hm, hl]
  refine Eq.trans (ghomComp_apply' _ _ _ _) ?_
  refine (congrArg _ (gcxTr_f _ _ _ (condK_eq_kum_i E s sh hsh hsh0 hFullE π ψ P hΨ w₀ hP) _
    n _)).trans ?_
  refine (kummer_square hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα w₀ hP n _).trans ?_
  exact congrArg _ ((ghomComp_apply' _ _ _ _).symm.trans (kum_comm E s hFullW w₀ hw n u))

open scoped Classical in
include hα in
/-- **The stage support-change data.** Definition. -/
def stageSCD (hPS : P ⊆ S) : SupportChangeData (Rz s) where
  D := selDataBaseChange (Rz s) (tateKummerSelData S (twistK E h) hFullW)
  Dp := resData E s sh hsh hsh0 hFullE π ψ P hΨ place X EU
  g := gS hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα
  lam := piLift (lamComp hS E s sh hsh hsh0 hFullE π ψ hFullW v₀ hα place)
  mu := piLift (muComp hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU)
  r := piLift (rComp hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU hPS)
  hres := by
    intro i j hij a
    subst hij
    funext w
    rcases w with w₀ | j
    · by_cases hw : w₀.1 ∈ S
      · rcases i with n | k
        · exact hres_old hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU hPS w₀ hw n a
        · rfl
      · exact hres_new hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU hPS w₀ hw i a
    · exact j.1.elim
  hι := by
    intro i j hij u
    subst hij
    funext w
    rcases w with w₀ | j
    · by_cases hw : w₀.1 ∈ S
      · by_cases hP : w₀.1 ∈ P
        · rcases i with n | k
          · exact hι_kum hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU w₀ hw hP n u
          · rfl
        · exact hι_full hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU w₀ hw hP i u
      · exact hι_new hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU w₀ hw i u
    · exact j.1.elim

open scoped Classical in
include hα in
/-- **The stage comparison** `ιₛ = (residual base change)⁻¹ ∘ supportMap ∘ (base change)`.
Definition. -/
def iotaStage [Fintype (Places K S₀)] (hPS : P ⊆ S) :
    GHom (gcxBaseChange (Rz s)
      (ZInQ.Contrib.CloudB3RC53.PairedFunctional.selCx (tateKummerSelData S (twistK E h) hFullW)))
      (gcxBaseChange (Rz s) (ZInQ.Contrib.CloudB3RC53.PairedFunctional.selCx
        (selData (StageRing s) (GKS K S₀) (presGv K S₀ S₀ place)
        (presLoc K S₀ S₀ place) (MinS (Set.Subset.refl S₀) E s (alphaStage s sh hsh hsh0 π ψ))
        (stConds E s sh hsh hsh0 hFullE π ψ P hΨ place X EU)))) :=
  ghomComp (ghomComp (selBaseChangeHom (Rz s) (tateKummerSelData S (twistK E h) hFullW))
      (supportMap (stageSCD hS E s sh hsh hsh0 hFullE π ψ P hΨ hFullW v₀ hα place X EU hPS)))
    (ghomInv (residualSelmerHom (StageRing s) (Rz s) (GKS K S₀) (presGv K S₀ S₀ place)
        (presLoc K S₀ S₀ place) _ (stConds E s sh hsh hsh0 hFullE π ψ P hΨ place X EU))
      (residualSelmerHom_bijective (StageRing s) (Rz s) (GKS K S₀) (presGv K S₀ S₀ place)
        (presLoc K S₀ S₀ place) _ (stConds E s sh hsh hsh0 hFullE π ψ P hΨ place X EU)))

end ZInQ.Contrib.OneProof.Ms7Mx.Q2
