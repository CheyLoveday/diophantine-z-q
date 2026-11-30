import ZInQKernel.Contrib.OneProof.KatoEtaleGaloisBridgeCompat
import ZInQKernel.Contrib.OneProof.KatoEtaleRealTower
import ZInQKernel.Contrib.OneProof.KatoEtaleDeltaCohomology

/-! # The real subtower and the coefficient projection on sheaves

Notation: `U = Spec ℤ[1/(2M)]`, `U_n`, `U_n⁺` the cyclotomic and real layers,
`π = katoTowPiU n M : U_n ⟶ U`, `π⁺ = katoRealPiFull n M : U_n⁺ ⟶ U`,
`ρ = katoRealRhoFull n M : U_n ⟶ U_n⁺` (`ρ ≫ π⁺ = π`), `δ = katoRealDelta n`,
`q = katoGBQ n : Gal(Ω/ℚ) ↠ G_n`, `F = galoisSheaf M`.

## Route

No new field is introduced. The real layer is reached by Galois descent along the degree-`2`
cover `ρ` (route (ii)):

* `katoRBRes` (restriction from the real layer) `π⁺_* π⁺^{-1} F ⟶ π_* π^{-1} F` is, on sections
  over `W`, restriction along `1 ×_U ρ : W ×_U U_n ⟶ W ×_U U_n⁺`.
* `katoRB_descent_sections`: sections over `W ×_U U_n` invariant under `1 ×_U act h`
  (`h ∈ ⟨δ⟩`) descend uniquely to `W ×_U U_n⁺`. Proof: the sheaf condition for the single
  surjective étale map `1 ×_U ρ` (a base change of the surjective `ρ`); compatibility on a pair
  `gᵢ, gⱼ : Z ⟶ W ×_U U_n` is checked on the pieces of `Z` where `(gᵢ, gⱼ)` lands in the graph
  of `h` of the cover `ρ` (these pieces cover `Z`, by `etaleGalSection_cover`), on which
  `gⱼ = gᵢ ≫ (1 ×_U act h)`.
* `katoRBRes_isLimit`: hence `katoRBRes` is the equalizer of `1` and the action
  `etaleGalSheafAct δ` on `π_* π^{-1} F` (sectionwise criterion `katoRB_isLimit_of_sections`).
* Module side, `katoRBModNorm_isLimit`: for `πq : G_n ↠ Γp` with fibres `{x, δ x}`
  (`DeltaCSetup`), the transfer `s₊ = deltaCModNorm` is the equalizer of `1` and the translation
  by `δ` on `M ⊗ ℤ[G_n]`. `galoisSheaf` preserves it (right adjoint), and
  `katoGBInducedIsoTower` with the action compatibility `katoGBCTower_action` transports it to
  an equalizer of `1` and `δ` on `π_* π^{-1} F` (`katoRBGalFork_isLimit`).
* Uniqueness of limits gives the isomorphism; naturality is checked after the mono `s₊ˢ`.
* The two models of `Γ_n` are related by `katoRBGammaEquiv : G_n ⧸ ⟨δ⟩ ≃* CycGroup n`,
  `mk σ ↦ deltaCPi n σ` (`katoRBGammaEquiv_mk`).

## Results

* **(RB1)** `katoRBInducedIsoOf n M h : π⁺_* π⁺^{-1} ∘ galoisSheaf ≅ galoisSheaf ∘ CoInd_{πq ∘ q}`
  for any `h : DeltaCSetup πq δ`; instances `katoRBInducedIso` (Lane P's model
  `q₊ = deltaCPi n ∘ katoGBQ n`, using `katoRB_conj_eq : deltaCConj n = katoRealDelta n`) and
  `katoRBInducedIsoQuot` (`q₊ = (G_n ↠ G_n ⧸ ⟨δ⟩) ∘ katoGBQ n`).
* **(RB2, restriction)** `katoRBInducedIsoOf_hom_norm` (and the two instances):
  `RB1.hom ≫ galoisSheaf.map s₊ = katoRBRes ≫ katoGBInducedIsoTower.hom`.
* **(RB2, corestriction)** `katoRBInducedIsoOf_trace` (and `katoRBInducedIso_trace`,
  `katoRBInducedIsoQuot_trace`, `katoRBInducedIso_trace_katoDCp`):
  `katoRBTr ≫ RB1.hom = katoGBInducedIsoTower.hom ≫ galoisSheaf.map p₊`, where
  `katoRBTr = (katoRBCompIso).hom ≫ π⁺_* (trace of ρ)` and `katoRBCompIso` is
  `etaleTrCompDirectImageIso ρ π⁺` transported along `ρ ≫ π⁺ = π` (`katoRBCompIso_rfl`).
  Route: after the mono `s₊ˢ` it suffices that `katoRBTr ≫ katoRBRes = 1 + δ`
  (`katoRBTr_res`). This follows from `katoRBResGen_compIso` (restriction is `π⁺_*` of the
  unit of `ρ`), `katoRB_act_compIso` (the `G_n`-action of `h ∈ ⟨δ⟩` is `π⁺_*` of the deck action
  of `ρ`) and `katoRB_trace_unit` (`trace ≫ unit = ∑_γ γ` for any Galois cover, checked after
  pullback and decomposition with `etaleGU_trace_augmentation` and `katoRB_unit_component`);
  on the module side `p₊ ≫ s₊ = 1 + δ` is `deltaCModProj_comp_norm`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.KatoDeltaComponent

universe u

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb
  etaleR1HasPullbacksAlong etaleR1IsStableUnderBaseChangeAlong
  etaleR1IsStableUnderComposition etaleR1HasFiniteBiproducts

section ModuleEqualizer

variable {G : Type u} [Group G] {Γ Γp : Type u} [Group Γ] [Group Γp] (q : G →* Γ)
  {π : Γ →* Γp} {δ : Γ} (h : DeltaCSetup π δ)
  [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace Γ] [DiscreteTopology Γ]
  [TopologicalSpace Γp] [DiscreteTopology Γp] (hq : Continuous q) [Finite Γ] [Finite Γp]

include h in
theorem katoRB_norm_translate (M : DiscreteGMod G) :
    (deltaCModNorm q π hq).app M ≫ 𝟙 _ =
      (deltaCModNorm q π hq).app M ≫ (galCoindTensorTranslate q hq δ).app M := by
  rw [Category.comp_id]
  ext g
  funext x
  change g (π x) = g (π (δ * x))
  rw [deltaC_pi_delta_mul h]

omit [TopologicalSpace Γp] [DiscreteTopology Γp] [Finite Γp] in
include h in
theorem katoRB_fork_fibre (M : DiscreteGMod G)
    (t : Fork (𝟙 ((galCoindTensor q hq).obj M)) ((galCoindTensorTranslate q hq δ).app M))
    (z : t.pt.obj.V) {a b : Γ} (hab : π a = π b) :
    t.ι.hom.hom.hom z a = t.ι.hom.hom.hom z b := by
  have hc := congrArg (fun k => k.hom.hom.hom z) t.condition
  have hd : ∀ x, t.ι.hom.hom.hom z (δ * x) = t.ι.hom.hom.hom z x := fun x =>
    (congrFun hc x).symm
  rcases (h.fib a b).1 hab with rfl | rfl
  · rfl
  · exact (hd a).symm

/-- The lift into `M ⊗ ℤ[Γp]` of a map into `M ⊗ ℤ[Γ]` invariant under translation by `δ`:
`z ↦ (y ↦ f z (x_y))` for any `x_y` with `π x_y = y`. -/
def katoRBModLift (M : DiscreteGMod G)
    (t : Fork (𝟙 ((galCoindTensor q hq).obj M)) ((galCoindTensorTranslate q hq δ).app M)) :
    t.pt ⟶ (galCoindTensor (π.comp q) (deltaC_continuous_comp q π hq)).obj M :=
  ObjectProperty.homMk
    { hom := AddCommGrpCat.ofHom
        { toFun := fun z y => t.ι.hom.hom.hom z (Function.surjInv h.surj y)
          map_zero' := by
            funext y
            rw [map_zero]
            rfl
          map_add' := fun z z' => by
            funext y
            rw [map_add]
            rfl }
      comm := fun σ => by
        ext z
        funext y
        have hcomm := congrArg (fun k => k.hom z) (t.ι.hom.comm σ)
        change t.ι.hom.hom.hom ((t.pt.obj.ρ σ).asHom.hom z) (Function.surjInv h.surj y) =
          (M.obj.ρ σ).asHom.hom (t.ι.hom.hom.hom z (Function.surjInv h.surj (y * π (q σ))))
        have e1 : t.ι.hom.hom.hom ((t.pt.obj.ρ σ).asHom.hom z) (Function.surjInv h.surj y) =
            (M.obj.ρ σ).asHom.hom (t.ι.hom.hom.hom z (Function.surjInv h.surj y * q σ)) :=
          congrFun hcomm (Function.surjInv h.surj y)
        refine e1.trans (congrArg _ (katoRB_fork_fibre q h hq M t z ?_))
        rw [map_mul, Function.surjInv_eq h.surj, Function.surjInv_eq h.surj] }

/-- **`s₊` is the equalizer of `1` and the translation by `δ`**: `M ⊗ ℤ[Γp]` is the submodule
of `M ⊗ ℤ[Γ]` of functions invariant under `x ↦ δ x`. -/
def katoRBModNorm_isLimit (M : DiscreteGMod G) :
    IsLimit (Fork.ofι ((deltaCModNorm q π hq).app M) (katoRB_norm_translate q h hq M)) :=
  Fork.IsLimit.mk _ (fun t => katoRBModLift q h hq M t)
    (fun t => by
      ext z
      funext x
      change t.ι.hom.hom.hom z (Function.surjInv h.surj (π x)) = t.ι.hom.hom.hom z x
      exact katoRB_fork_fibre q h hq M t z (Function.surjInv_eq h.surj _))
    (fun t m hm => by
      ext z
      funext y
      have e := congrFun (congrArg (fun k => k.hom.hom.hom z) hm) (Function.surjInv h.surj y)
      change m.hom.hom.hom z (π (Function.surjInv h.surj y)) = _ at e
      rw [Function.surjInv_eq h.surj] at e
      exact e)

end ModuleEqualizer

section ForkSections

variable {X : Scheme.{u}} {B A : EtaleAb X} (r : B ⟶ A) (d : A ⟶ A)
  (hex : ∀ (W : X.Etale) (a : A.obj.obj (op W)), d.hom.app (op W) a = a →
    ∃! b : B.obj.obj (op W), r.hom.app (op W) b = a)

include hex in
theorem katoRB_sec_inj (W : X.Etale) (b b' : B.obj.obj (op W))
    (hd : ∀ b'' : B.obj.obj (op W), d.hom.app (op W) (r.hom.app (op W) b'') = r.hom.app (op W) b'')
    (h : r.hom.app (op W) b = r.hom.app (op W) b') : b = b' :=
  (hex W _ (hd b')).unique h rfl

theorem katoRB_fork_inv (t : Fork (𝟙 A) d) (W : X.Etale) (z : t.pt.obj.obj (op W)) :
    d.hom.app (op W) (t.ι.hom.app (op W) z) = t.ι.hom.app (op W) z := by
  have hc := congrArg (fun k => k.hom.app (op W) z) t.condition
  exact hc.symm

/-- The lift of a fork through `r`, sectionwise. -/
def katoRBSecLift (t : Fork (𝟙 A) d) (W : X.Etale) (z : t.pt.obj.obj (op W)) :
    B.obj.obj (op W) :=
  (hex W _ (katoRB_fork_inv d t W z)).exists.choose

theorem katoRBSecLift_spec (t : Fork (𝟙 A) d) (W : X.Etale) (z : t.pt.obj.obj (op W)) :
    r.hom.app (op W) (katoRBSecLift r d hex t W z) = t.ι.hom.app (op W) z :=
  (hex W _ (katoRB_fork_inv d t W z)).exists.choose_spec

variable (w : r ≫ 𝟙 A = r ≫ d)

include w in
theorem katoRB_r_inv (W : X.Etale) (b : B.obj.obj (op W)) :
    d.hom.app (op W) (r.hom.app (op W) b) = r.hom.app (op W) b := by
  have hc := congrArg (fun k => k.hom.app (op W) b) w
  exact hc.symm

/-- The lift of a fork through `r`, as a map of sheaves. -/
def katoRBSheafLift (t : Fork (𝟙 A) d) : t.pt ⟶ B :=
  ObjectProperty.homMk
    { app := fun W => AddCommGrpCat.ofHom
        { toFun := katoRBSecLift r d hex t W.unop
          map_zero' := katoRB_sec_inj r d hex W.unop _ _ (katoRB_r_inv r d w W.unop) (by
            rw [katoRBSecLift_spec, map_zero, map_zero])
          map_add' := fun z z' => katoRB_sec_inj r d hex W.unop _ _ (katoRB_r_inv r d w W.unop)
            (by rw [katoRBSecLift_spec, map_add, map_add, katoRBSecLift_spec,
              katoRBSecLift_spec]) }
      naturality := fun W W' f => by
        ext z
        refine katoRB_sec_inj r d hex W'.unop _ _ (katoRB_r_inv r d w W'.unop) ?_
        change r.hom.app (op W'.unop) (katoRBSecLift r d hex t W'.unop (t.pt.obj.map f z)) =
          r.hom.app (op W'.unop) (B.obj.map f (katoRBSecLift r d hex t W.unop z))
        rw [katoRBSecLift_spec]
        have h1 := ConcreteCategory.congr_hom (r.hom.naturality f)
          (katoRBSecLift r d hex t W.unop z)
        have h2 := ConcreteCategory.congr_hom (t.ι.hom.naturality f) z
        simp only [ConcreteCategory.comp_apply] at h1 h2
        rw [h1, katoRBSecLift_spec, ← h2] }

/-- A fork whose map is sectionwise injective with image the `d`-invariant sections is a
limit. -/
def katoRB_isLimit_of_sections : IsLimit (Fork.ofι r w) :=
  Fork.IsLimit.mk _ (fun t => katoRBSheafLift r d hex w t)
    (fun t => by
      ext W z
      exact katoRBSecLift_spec r d hex t W.unop z)
    (fun t m hm => by
      ext W z
      refine katoRB_sec_inj r d hex W.unop _ _ (katoRB_r_inv r d w W.unop) ?_
      have := ConcreteCategory.congr_hom (congrArg (fun k => k.hom.app W) hm) z
      exact this.trans (katoRBSecLift_spec r d hex t W.unop z).symm)

end ForkSections

section ForkTransport

variable {C : Type*} [Category C]

/-- Transport of an equalizer fork along an isomorphism of the target intertwining the two
pairs of maps. -/
def katoRB_fork_transport {P X Y : C} {f g : X ⟶ X} {ιX : P ⟶ X} {w : ιX ≫ f = ιX ≫ g}
    (hl : IsLimit (Fork.ofι ιX w)) (e : X ≅ Y) {f' g' : Y ⟶ Y} (hf : e.inv ≫ f ≫ e.hom = f')
    (hg : e.inv ≫ g ≫ e.hom = g') (w' : (ιX ≫ e.hom) ≫ f' = (ιX ≫ e.hom) ≫ g') :
    IsLimit (Fork.ofι (ιX ≫ e.hom) w') :=
  Fork.isLimitOfIsos _ hl _ e e (Iso.refl _)
    (by rw [← hf, Iso.hom_inv_id_assoc]) (by rw [← hg, Iso.hom_inv_id_assoc])
    (by rw [Iso.refl_hom, Category.id_comp]; rfl)

end ForkTransport

section Descent

variable {X'' X' U : Scheme.{u}} (ρ : X'' ⟶ X') (πp : X' ⟶ U) (p : X'' ⟶ U) [Etale ρ]
  [Etale πp] [Etale p] (hp : ρ ≫ πp = p)

omit [Etale ρ] [Etale πp] [Etale p] in
include hp in
theorem katoRBResLeft_cond (W : U.Etale) :
    pullback.fst W.hom p ≫ W.hom = (pullback.snd W.hom p ≫ ρ) ≫ πp := by
  rw [Category.assoc, hp, pullback.condition]

/-- The map `1 ×_U ρ : W ×_U X'' ⟶ W ×_U X'` of schemes. -/
def katoRBResLeft (W : U.Etale) : pullback W.hom p ⟶ pullback W.hom πp :=
  pullback.lift (pullback.fst W.hom p) (pullback.snd W.hom p ≫ ρ) (katoRBResLeft_cond ρ πp p hp W)

omit [Etale ρ] [Etale πp] [Etale p] in
@[reassoc]
theorem katoRBResLeft_fst (W : U.Etale) :
    katoRBResLeft ρ πp p hp W ≫ pullback.fst W.hom πp = pullback.fst W.hom p :=
  pullback.lift_fst _ _ _

omit [Etale ρ] [Etale πp] [Etale p] in
@[reassoc]
theorem katoRBResLeft_snd (W : U.Etale) :
    katoRBResLeft ρ πp p hp W ≫ pullback.snd W.hom πp = pullback.snd W.hom p ≫ ρ :=
  pullback.lift_snd _ _ _

omit [Etale ρ] [Etale πp] [Etale p] in
theorem katoRBResLeft_comm (W₁ W₂ : U.Etale) (gl : W₁.left ⟶ W₂.left)
    (m₁ : pullback W₁.hom p ⟶ pullback W₂.hom p) (m₂ : pullback W₁.hom πp ⟶ pullback W₂.hom πp)
    (h1 : m₁ ≫ pullback.fst W₂.hom p = pullback.fst W₁.hom p ≫ gl)
    (h2 : m₁ ≫ pullback.snd W₂.hom p = pullback.snd W₁.hom p)
    (h3 : m₂ ≫ pullback.fst W₂.hom πp = pullback.fst W₁.hom πp ≫ gl)
    (h4 : m₂ ≫ pullback.snd W₂.hom πp = pullback.snd W₁.hom πp) :
    m₁ ≫ katoRBResLeft ρ πp p hp W₂ = katoRBResLeft ρ πp p hp W₁ ≫ m₂ := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, katoRBResLeft_fst, h3, katoRBResLeft_fst_assoc, h1]
  · rw [Category.assoc, Category.assoc, katoRBResLeft_snd, h4, katoRBResLeft_snd, reassoc_of% h2]

/-- `1 ×_U ρ` as a morphism of étale `U`-schemes. -/
def katoRBResApp (W : U.Etale) :
    (etaleBaseChange p ⋙ etalePostcompose p).obj W ⟶
      (etaleBaseChange πp ⋙ etalePostcompose πp).obj W :=
  MorphismProperty.Over.homMk (katoRBResLeft ρ πp p hp W) (by
    change katoRBResLeft ρ πp p hp W ≫ pullback.snd W.hom πp ≫ πp = pullback.snd W.hom p ≫ p
    rw [katoRBResLeft_snd_assoc, hp]) trivial

/-- `W ↦ (1 ×_U ρ : W ×_U X'' ⟶ W ×_U X')`, natural in `W`. -/
def katoRBResNat :
    etaleBaseChange p ⋙ etalePostcompose p ⟶ etaleBaseChange πp ⋙ etalePostcompose πp where
  app W := katoRBResApp ρ πp p hp W
  naturality W₁ W₂ g := by
    apply MorphismProperty.Over.Hom.ext
    have h1 : ((etaleBaseChange p).map g).left ≫ pullback.fst W₂.hom p =
        pullback.fst W₁.hom p ≫ g.left := (etaleBaseChange_isPullback_fst p g).w
    have h2 : ((etaleBaseChange p).map g).left ≫ pullback.snd W₂.hom p =
        pullback.snd W₁.hom p := MorphismProperty.Over.w ((etaleBaseChange p).map g)
    have h3 : ((etaleBaseChange πp).map g).left ≫ pullback.fst W₂.hom πp =
        pullback.fst W₁.hom πp ≫ g.left := (etaleBaseChange_isPullback_fst πp g).w
    have h4 : ((etaleBaseChange πp).map g).left ≫ pullback.snd W₂.hom πp =
        pullback.snd W₁.hom πp := MorphismProperty.Over.w ((etaleBaseChange πp).map g)
    exact katoRBResLeft_comm ρ πp p hp W₁ W₂ g.left _ _ h1 h2 h3 h4

omit [Etale ρ] [Etale πp] [Etale p] in
include hp in
/-- The square `1 ×_U ρ`, `ρ` is cartesian: `W ×_U X'' = (W ×_U X') ×_{X'} X''`. -/
theorem katoRBResLeft_isPullback (W : U.Etale) :
    IsPullback (katoRBResLeft ρ πp p hp W) (pullback.snd W.hom p) (pullback.snd W.hom πp) ρ := by
  have outer : IsPullback (katoRBResLeft ρ πp p hp W ≫ pullback.fst W.hom πp)
      (pullback.snd W.hom p) W.hom (ρ ≫ πp) := by
    rw [katoRBResLeft_fst, hp]
    exact IsPullback.of_hasPullback W.hom p
  exact IsPullback.of_right outer (katoRBResLeft_snd ρ πp p hp W)
    (IsPullback.of_hasPullback W.hom πp)

omit [Etale ρ] [Etale πp] [Etale p] in
theorem katoRBResLeft_surjective [Surjective ρ] (W : U.Etale) :
    Function.Surjective (katoRBResLeft ρ πp p hp W) := by
  intro y
  obtain ⟨x, hx⟩ := ρ.surjective (pullback.snd W.hom πp y)
  obtain ⟨w, hw, -⟩ := Scheme.exists_preimage_of_isPullback
    (katoRBResLeft_isPullback ρ πp p hp W) y x hx.symm
  exact ⟨w, hw⟩

variable {G H : Type} [Group G] [Finite G] [Group H] [Finite H] (C : EtaleGaloisCover p G)
  (CH : EtaleGaloisCover ρ H) (ι : H → G) (hι : ∀ h, CH.act h = C.act (ι h))

omit [Etale ρ] [Etale πp] [Etale p] in
include hι in
/-- On a piece where the second coordinates differ by `h`, two maps into `W ×_U X''` with the
same image in `W ×_U X'` differ by `1 ×_U act h`. -/
theorem katoRB_piece_left (W : U.Etale) {Zl Pl : Scheme.{u}} (gi gj : Zl ⟶ pullback W.hom p)
    (hij : gi ≫ katoRBResLeft ρ πp p hp W = gj ≫ katoRBResLeft ρ πp p hp W) (h : H)
    (k : Pl ⟶ Zl) (m : Pl ⟶ X'') (hk1 : k ≫ gi ≫ pullback.snd W.hom p = m)
    (hk2 : k ≫ gj ≫ pullback.snd W.hom p = m ≫ CH.act h) :
    k ≫ gj = k ≫ gi ≫ etaleGalActLeft C (ι h) W := by
  have e2 : gi ≫ pullback.fst W.hom p = gj ≫ pullback.fst W.hom p := by
    have := congrArg (· ≫ pullback.fst W.hom πp) hij
    simpa only [Category.assoc, katoRBResLeft_fst] using this
  apply pullback.hom_ext
  · simp only [Category.assoc, etaleGalActLeft_fst, e2]
  · have hk1' : k ≫ gi ≫ pullback.snd W.hom p ≫ C.act (ι h) = m ≫ C.act (ι h) := by
      simpa only [Category.assoc] using congrArg (· ≫ C.act (ι h)) hk1
    simp only [Category.assoc, etaleGalActLeft_snd, hk2, hk1', hι]

omit [Etale ρ] [Etale πp] [Etale p] in
theorem katoRB_pair_cond (W : U.Etale) {Zl : Scheme.{u}} (gi gj : Zl ⟶ pullback W.hom p)
    (hij : gi ≫ katoRBResLeft ρ πp p hp W = gj ≫ katoRBResLeft ρ πp p hp W) :
    (gi ≫ pullback.snd W.hom p) ≫ ρ = (gj ≫ pullback.snd W.hom p) ≫ ρ := by
  have := congrArg (· ≫ pullback.snd W.hom πp) hij
  simpa only [Category.assoc, katoRBResLeft_snd] using this

/-- The piece of `Z` where a map `L : Z ⟶ X'' ×_{X'} X''` lands in the graph of `h`. -/
def katoRBPiece (Z : U.Etale) (L : Z.left ⟶ pullback ρ ρ) (h : H) : U.Etale :=
  MorphismProperty.Over.mk ⊤ (pullback.fst L (etaleGalSection CH h) ≫ Z.hom)
    (MorphismProperty.comp_mem (@Etale : MorphismProperty Scheme.{u}) _ _ (by infer_instance)
      Z.prop)

/-- Its inclusion into `Z`. -/
def katoRBPieceMap (Z : U.Etale) (L : Z.left ⟶ pullback ρ ρ) (h : H) :
    katoRBPiece ρ CH Z L h ⟶ Z :=
  MorphismProperty.Over.homMk (pullback.fst L (etaleGalSection CH h)) rfl trivial

omit [Etale ρ] [Etale πp] [Etale p] in
theorem katoRBPiece_cover (Z : U.Etale) (L : Z.left ⟶ pullback ρ ρ) :
    ⋃ h, Set.range (katoRBPieceMap ρ CH Z L h).left = Set.univ := by
  refine Set.eq_univ_of_forall fun z => ?_
  obtain ⟨h, v, hv⟩ := etaleGalSection_cover CH (L z)
  obtain ⟨w, hw, -⟩ := Scheme.exists_preimage_of_isPullback
    (IsPullback.of_hasPullback L (etaleGalSection CH h)) z v hv.symm
  exact Set.mem_iUnion.mpr ⟨h, w, hw⟩

omit [Etale ρ] [Etale πp] [Etale p] in
/-- `(1 ×_U act γ) ≫ (1 ×_U ρ) = 1 ×_U ρ` when `act γ ≫ ρ = ρ`. -/
theorem katoRB_actLeft_res (γ : G) (hγ : C.act γ ≫ ρ = ρ) (W : U.Etale) :
    etaleGalActLeft C γ W ≫ katoRBResLeft ρ πp p hp W = katoRBResLeft ρ πp p hp W := by
  apply pullback.hom_ext
  · simp only [Category.assoc, katoRBResLeft_fst, etaleGalActLeft_fst]
  · simp only [Category.assoc, katoRBResLeft_snd, etaleGalActLeft_snd_assoc, hγ]

omit [Etale ρ] in
theorem katoRB_actApp_res (γ : G) (hγ : C.act γ ≫ ρ = ρ) (W : U.Etale) :
    etaleGalActApp C γ W ≫ katoRBResApp ρ πp p hp W = katoRBResApp ρ πp p hp W :=
  MorphismProperty.Over.Hom.ext (katoRB_actLeft_res ρ πp p hp C γ hγ W)

omit [Etale ρ] in
include hι in
/-- **Galois descent along `ρ` on sections.** A section of `F` over `W ×_U X''` invariant under
`1 ×_U act h` for all `h` comes from a unique section over `W ×_U X'`. -/
theorem katoRB_descent_sections [Surjective ρ] (F : EtaleAb U) (W : U.Etale)
    (s : F.obj.obj (op ((etaleBaseChange p ⋙ etalePostcompose p).obj W)))
    (hs : ∀ h, F.obj.map (etaleGalActApp C (ι h) W).op s = s) :
    ∃! t : F.obj.obj (op ((etaleBaseChange πp ⋙ etalePostcompose πp).obj W)),
      F.obj.map (katoRBResApp ρ πp p hp W).op t = s := by
  have hcov : ⋃ _ : Unit, Set.range (katoRBResApp ρ πp p hp W).left = Set.univ :=
    Set.eq_univ_of_forall fun y => Set.mem_iUnion.mpr ⟨(), katoRBResLeft_surjective ρ πp p hp W y⟩
  have hS := (Presieve.isSheafFor_arrows_iff _ _).mp
    (etaleSheaf_isSheafFor_ofArrows F (fun _ : Unit => katoRBResApp ρ πp p hp W) hcov)
  obtain ⟨t, ht, hu⟩ := hS (fun _ => s) (by
    intro i j Z gi gj hij
    change F.obj.map gi.op s = F.obj.map gj.op s
    have hij' : gi.left ≫ katoRBResLeft ρ πp p hp W = gj.left ≫ katoRBResLeft ρ πp p hp W :=
      congrArg (fun k => k.left) hij
    let L : Z.left ⟶ pullback ρ ρ := pullback.lift (gi.left ≫ pullback.snd W.hom p)
      (gj.left ≫ pullback.snd W.hom p) (katoRB_pair_cond ρ πp p hp W gi.left gj.left hij')
    refine etaleTr_ext_of_cover F (katoRBPieceMap ρ CH Z L) (katoRBPiece_cover ρ CH Z L)
      (fun h => ?_)
    have hpc := pullback.condition (f := L) (g := etaleGalSection CH h)
    have hk1 : pullback.fst L (etaleGalSection CH h) ≫ gi.left ≫ pullback.snd W.hom p =
        pullback.snd L (etaleGalSection CH h) := by
      have := congrArg (· ≫ pullback.fst ρ ρ) hpc
      simp only [Category.assoc, etaleGalSection_fst, Category.comp_id] at this
      exact (congrArg (pullback.fst L (etaleGalSection CH h) ≫ ·)
        (pullback.lift_fst _ _ _)).symm.trans this
    have hk2 : pullback.fst L (etaleGalSection CH h) ≫ gj.left ≫ pullback.snd W.hom p =
        pullback.snd L (etaleGalSection CH h) ≫ CH.act h := by
      have := congrArg (· ≫ pullback.snd ρ ρ) hpc
      simp only [Category.assoc, etaleGalSection_snd] at this
      exact (congrArg (pullback.fst L (etaleGalSection CH h) ≫ ·)
        (pullback.lift_snd _ _ _)).symm.trans this
    have key : katoRBPieceMap ρ CH Z L h ≫ gj =
        katoRBPieceMap ρ CH Z L h ≫ gi ≫ etaleGalActApp C (ι h) W := by
      apply MorphismProperty.Over.Hom.ext
      exact katoRB_piece_left ρ πp p hp C CH ι hι W gi.left gj.left hij' h _ _ hk1 hk2
    rw [etaleTr_map_map, etaleTr_map_map, key, ← Category.assoc,
      ← etaleTr_map_map F _ (etaleGalActApp C (ι h) W) s, hs])
  exact ⟨t, ht (), fun t' ht' => hu t' (fun _ => ht')⟩

end Descent

/-- `W ↦ W ×_Y X ⟶ Y` is continuous (local instance). -/
local instance katoRBComposite_isContinuous {X Y : Scheme.{0}} (f : X ⟶ Y) [Etale f] :
    Functor.IsContinuous (etaleBaseChange f ⋙ etalePostcompose f)
      Y.smallEtaleTopology Y.smallEtaleTopology :=
  Functor.isContinuous_comp _ _ _ X.smallEtaleTopology _

/-- Restriction along an étale map is additive (local instance). -/
local instance katoRBRestriction_additive {X Y : Scheme.{0}} (j : X ⟶ Y) [Etale j] :
    (etaleOrdinaryRestriction j AddCommGrpCat.{0}).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- Direct image along an étale map is additive (local instance; it is a right adjoint). -/
local instance katoRBDirect_additive {X Y : Scheme.{0}} (f : X ⟶ Y) [Etale f] :
    (etaleDirectImage f AddCommGrpCat.{0}).Additive := by
  have : PreservesLimits (etaleDirectImage f AddCommGrpCat.{0}) :=
    (etaleOrdinaryRestrictionAdjunction f AddCommGrpCat.{0}).rightAdjoint_preservesLimits
  exact Functor.additive_of_preserves_binary_products _

/-- The counit `j_♯ (W ×_Y X) ⟶ W` of `j_♯ ⊣ j^*`: the first projection. -/
def katoRBCounitApp {X Y : Scheme.{0}} (j : X ⟶ Y) [Etale j] (W : Y.Etale) :
    (etalePostcompose j).obj ((etaleBaseChange j).obj W) ⟶ W :=
  MorphismProperty.Over.homMk (pullback.fst W.hom j) pullback.condition trivial

theorem katoRB_unit_app {X Y : Scheme.{0}} (j : X ⟶ Y) [Etale j] (G : EtaleAb Y) (W : Y.Etale) :
    ((etaleOrdinaryRestrictionAdjunction j AddCommGrpCat.{0}).unit.app G).hom.app (op W) =
      G.obj.map (katoRBCounitApp j W).op := by
  rfl

theorem katoRB_map_id_apply {X : Scheme.{0}} (G : EtaleAb X) (A : X.Etale)
    (y : G.obj.obj (op A)) : G.obj.map (𝟙 A).op y = y := by
  rw [op_id, G.obj.map_id]
  rfl

theorem katoRB_map_comp_self {X : Scheme.{0}} (G : EtaleAb X) {A B : X.Etale} (a : A ⟶ B)
    (b : B ⟶ A) (h : a ≫ b = 𝟙 A) (y : G.obj.obj (op A)) :
    G.obj.map a.op (G.obj.map b.op y) = y := by
  rw [etaleTr_map_map, h, katoRB_map_id_apply]

section TraceUnit

variable {U' U : Scheme.{0}} {π : U' ⟶ U} [Etale π] {Γ : Type} [Group Γ] [Finite Γ]
  (C : EtaleGaloisCover π Γ)

/-- After `π^{-1}`, the unit `G ⟶ π_* π^{-1} G` followed by the `γ`-component is the identity. -/
theorem katoRB_unit_component (γ : Γ) (G : EtaleAb U) :
    (etaleOrdinaryRestriction π AddCommGrpCat.{0}).map
        ((etaleOrdinaryRestrictionAdjunction π AddCommGrpCat.{0}).unit.app G) ≫
      etaleGalComponent C γ G = 𝟙 _ := by
  ext1
  refine NatTrans.ext (funext fun V => ?_)
  induction V with | op V => ?_
  ext x
  change G.obj.map ((etaleGalGraph C γ).app V).op
    (G.obj.map (katoRBCounitApp π ((etalePostcompose π).obj V)).op x) = x
  exact katoRB_map_comp_self G _ _ (MorphismProperty.Over.Hom.ext (etaleGalGraphLeft_fst C γ V)) x

/-- **Trace followed by unit is the norm**: for a Galois cover `π` with group `Γ`,
`tr ≫ unit = ∑_γ γ` on `π_* π^{-1} G`. -/
theorem katoRB_trace_unit [Fintype Γ] [IsSeparated π] [Surjective π] (G : EtaleAb U) :
    (etaleGU_trace C).app G ≫ (etaleOrdinaryRestrictionAdjunction π AddCommGrpCat.{0}).unit.app G =
      ∑ γ, etaleGalSheafAct C γ G := by
  apply etaleGal_restriction_faithful π
  rw [Functor.map_comp, Functor.map_sum, ← cancel_mono (etaleGalDecompApp C G).hom]
  apply biproduct.hom_ext
  intro γ
  simp only [Category.assoc, etaleGalDecompApp_hom_π, Preadditive.sum_comp,
    etaleGalSheafAct_component, katoRB_unit_component, Category.comp_id]
  rw [← etaleGU_trace_augmentation, biproduct.desc_eq, Preadditive.comp_sum]
  simp only [Category.comp_id, etaleGalDecompApp_hom_π]
  exact Fintype.sum_equiv (Equiv.mulRight γ⁻¹) _ _ (fun x => by
    rw [Equiv.coe_mulRight, inv_mul_cancel_right])

end TraceUnit

theorem katoRB_map3 {X : Scheme.{0}} (G : EtaleAb X) {A B C D : X.Etale} (a1 : A ⟶ B)
    (a2 : B ⟶ C) (a3 : C ⟶ D) (a4 : A ⟶ D) (h : a1 ≫ a2 ≫ a3 = a4) (y : G.obj.obj (op D)) :
    G.obj.map a1.op (G.obj.map a2.op (G.obj.map a3.op y)) = G.obj.map a4.op y := by
  rw [etaleTr_map_map, etaleTr_map_map, Category.assoc, h]

theorem katoRB_map_swap {X : Scheme.{0}} (G : EtaleAb X) {A B C : X.Etale} (x : A ⟶ A)
    (a1 : A ⟶ B) (a2 : B ⟶ C) (y : C ⟶ C) (h : x ≫ a1 ≫ a2 = a1 ≫ a2 ≫ y)
    (b : G.obj.obj (op C)) :
    G.obj.map a1.op (G.obj.map a2.op (G.obj.map y.op b)) =
      G.obj.map x.op (G.obj.map a1.op (G.obj.map a2.op b)) := by
  rw [katoRB_map3 G a1 a2 y _ rfl, katoRB_map3 G x a1 a2 _ rfl, h]

section CompIso

variable {X'' X' U : Scheme.{0}} (ρ : X'' ⟶ X') (πp : X' ⟶ U) (p : X'' ⟶ U) [Etale ρ]
  [Etale πp] [Etale p] (hp : ρ ≫ πp = p)

/-- Restriction from `X'` to `X''` over `U`, for any `p` with `ρ ≫ πp = p`. -/
def katoRBResGen (F : EtaleAb U) :
    (etaleDirectImage πp AddCommGrpCat.{0}).obj
        ((etaleOrdinaryRestriction πp AddCommGrpCat.{0}).obj F) ⟶
      (etaleDirectImage p AddCommGrpCat.{0}).obj
        ((etaleOrdinaryRestriction p AddCommGrpCat.{0}).obj F) :=
  (Functor.sheafPushforwardContinuousNatTrans (katoRBResNat ρ πp p hp) AddCommGrpCat.{0}
    U.smallEtaleTopology U.smallEtaleTopology).app F

/-- `p_* p^{-1} F ≅ πp_* ρ_* ρ^{-1} πp^{-1} F` (`etaleTrCompDirectImageIso` along `ρ ≫ πp = p`). -/
def katoRBCompIso (F : EtaleAb U) :
    (etaleDirectImage p AddCommGrpCat.{0}).obj
        ((etaleOrdinaryRestriction p AddCommGrpCat.{0}).obj F) ≅
      (etaleDirectImage πp AddCommGrpCat.{0}).obj ((etaleDirectImage ρ AddCommGrpCat.{0}).obj
        ((etaleOrdinaryRestriction ρ AddCommGrpCat.{0}).obj
          ((etaleOrdinaryRestriction πp AddCommGrpCat.{0}).obj F))) := by
  subst hp
  exact etaleTrCompDirectImageIso ρ πp F

omit [Etale ρ] [Etale πp] in
theorem katoRB_compInv_res (W : U.Etale) :
    ((etaleBaseChangeComp ρ πp).inv.app W).left ≫ 𝟙 _ ≫
        katoRBResLeft ρ πp (ρ ≫ πp) rfl W =
      pullback.fst (pullback.snd W.hom πp) ρ := by
  apply pullback.hom_ext
  · exact ((Category.assoc _ _ _).trans (congrArg (((etaleBaseChangeComp ρ πp).inv.app W).left ≫ ·)
      ((Category.assoc _ _ _).trans ((Category.id_comp _).trans
        (katoRBResLeft_fst ρ πp _ rfl W))))).trans (etaleTrBeta_fst ρ πp W)
  · exact (Category.assoc _ _ _).trans
      ((congrArg (((etaleBaseChangeComp ρ πp).inv.app W).left ≫ ·)
        ((Category.assoc _ _ _).trans ((Category.id_comp _).trans
          (katoRBResLeft_snd ρ πp _ rfl W)))).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ ρ) (etaleTrBeta_snd ρ πp W)).trans pullback.condition.symm)))

theorem katoRBCompIso_rfl (F : EtaleAb U) :
    katoRBCompIso ρ πp (ρ ≫ πp) rfl F = etaleTrCompDirectImageIso ρ πp F :=
  rfl

/-- Restriction from the intermediate layer is `πp_*` of the unit of `ρ`, transported. -/
theorem katoRBResGen_compIso (F : EtaleAb U) :
    katoRBResGen ρ πp p hp F ≫ (katoRBCompIso ρ πp p hp F).hom =
      (etaleDirectImage πp AddCommGrpCat.{0}).map
        ((etaleOrdinaryRestrictionAdjunction ρ AddCommGrpCat.{0}).unit.app
          ((etaleOrdinaryRestriction πp AddCommGrpCat.{0}).obj F)) := by
  subst hp
  ext W b
  exact katoRB_map3 F
    ((etalePostcompose πp).map ((etalePostcompose ρ).map ((etaleBaseChangeComp ρ πp).inv.app W.unop)))
    (etaleTrCompInv ρ πp ((etaleBaseChange (ρ ≫ πp)).obj W.unop))
    (katoRBResApp ρ πp (ρ ≫ πp) rfl W.unop)
    ((etalePostcompose πp).map (katoRBCounitApp ρ ((etaleBaseChange πp).obj W.unop)))
    (MorphismProperty.Over.Hom.ext (katoRB_compInv_res ρ πp W.unop)) b

variable {G H : Type} [Group G] [Finite G] [Group H] [Finite H] (C : EtaleGaloisCover p G)
  (CH : EtaleGaloisCover ρ H) (ι : H → G) (hι : ∀ h, CH.act h = C.act (ι h))

omit [Etale ρ] [Etale πp] [Etale p] in
theorem katoRB_actLeft_compInv (C : EtaleGaloisCover (ρ ≫ πp) G) (hι : ∀ h, CH.act h = C.act (ι h))
    (h : H) (W : U.Etale) :
    etaleGalActLeft CH h ((etaleBaseChange πp).obj W) ≫
        ((etaleBaseChangeComp ρ πp).inv.app W).left =
      ((etaleBaseChangeComp ρ πp).inv.app W).left ≫ etaleGalActLeft C (ι h) W := by
  apply pullback.hom_ext
  · exact ((Category.assoc _ _ _).trans
      ((congrArg (etaleGalActLeft CH h ((etaleBaseChange πp).obj W) ≫ ·)
        (etaleTrBeta_fst ρ πp W)).trans ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ pullback.fst W.hom πp) (etaleGalActLeft_fst CH h _))))).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (((etaleBaseChangeComp ρ πp).inv.app W).left ≫ ·)
          (etaleGalActLeft_fst C (ι h) W)).trans (etaleTrBeta_fst ρ πp W))).symm
  · exact ((Category.assoc _ _ _).trans
      ((congrArg (etaleGalActLeft CH h ((etaleBaseChange πp).obj W) ≫ ·)
        (etaleTrBeta_snd ρ πp W)).trans (etaleGalActLeft_snd CH h _))).trans
      ((congrArg (_ ≫ ·) (hι h)).trans ((Category.assoc _ _ _).trans
        ((congrArg (((etaleBaseChangeComp ρ πp).inv.app W).left ≫ ·)
          (etaleGalActLeft_snd C (ι h) W)).trans ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ C.act (ι h)) (etaleTrBeta_snd ρ πp W))))).symm)

include hι in
/-- The action of `ι h` on `p_* p^{-1} F` is `πp_*` of the action of `h` on `ρ_* ρ^{-1}`. -/
theorem katoRB_act_compIso (h : H) (F : EtaleAb U) :
    etaleGalSheafAct C (ι h) F ≫ (katoRBCompIso ρ πp p hp F).hom =
      (katoRBCompIso ρ πp p hp F).hom ≫ (etaleDirectImage πp AddCommGrpCat.{0}).map
        (etaleGalSheafAct CH h ((etaleOrdinaryRestriction πp AddCommGrpCat.{0}).obj F)) := by
  subst hp
  ext W b
  refine (katoRB_map_swap F _ _ _ _ (MorphismProperty.Over.Hom.ext ?_) b)
  exact (congrArg (etaleGalActLeft CH h ((etaleBaseChange πp).obj W.unop) ≫ ·)
    (Category.comp_id _)).trans ((katoRB_actLeft_compInv ρ πp CH ι C hι h W.unop).trans
      (congrArg (((etaleBaseChangeComp ρ πp).inv.app W.unop).left ≫ ·) (Category.id_comp _).symm))

/-- Corestriction from `X''` to `X'` over `U`: `p_* p^{-1} F ≅ πp_* ρ_* ρ^{-1} πp^{-1} F`
followed by `πp_*` of the trace of `ρ`. -/
def katoRBTrGen [IsSeparated ρ] (hρ : IsIso (etaleR1ShriekToStar ρ)) (F : EtaleAb U) :
    (etaleDirectImage p AddCommGrpCat.{0}).obj
        ((etaleOrdinaryRestriction p AddCommGrpCat.{0}).obj F) ⟶
      (etaleDirectImage πp AddCommGrpCat.{0}).obj
        ((etaleOrdinaryRestriction πp AddCommGrpCat.{0}).obj F) :=
  (katoRBCompIso ρ πp p hp F).hom ≫ (etaleDirectImage πp AddCommGrpCat.{0}).map
    ((etaleR1Trace ρ hρ).app ((etaleOrdinaryRestriction πp AddCommGrpCat.{0}).obj F))

include hι in
/-- **Corestriction followed by restriction is the norm of `H`**: `res ∘ cor = ∑_{h ∈ H} h`
on `p_* p^{-1} F`. -/
theorem katoRB_tr_res [Fintype H] [IsSeparated ρ] [Surjective ρ]
    (hρ : IsIso (etaleR1ShriekToStar ρ)) (F : EtaleAb U) :
    katoRBTrGen ρ πp p hp hρ F ≫ katoRBResGen ρ πp p hp F = ∑ h, etaleGalSheafAct C (ι h) F := by
  have e1 : katoRBResGen ρ πp p hp F = (etaleDirectImage πp AddCommGrpCat.{0}).map
      ((etaleOrdinaryRestrictionAdjunction ρ AddCommGrpCat.{0}).unit.app
        ((etaleOrdinaryRestriction πp AddCommGrpCat.{0}).obj F)) ≫
      (katoRBCompIso ρ πp p hp F).inv := by
    rw [← katoRBResGen_compIso ρ πp p hp F, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have e2 : (etaleR1Trace ρ hρ).app ((etaleOrdinaryRestriction πp AddCommGrpCat.{0}).obj F) ≫
      (etaleOrdinaryRestrictionAdjunction ρ AddCommGrpCat.{0}).unit.app
        ((etaleOrdinaryRestriction πp AddCommGrpCat.{0}).obj F) =
      ∑ h, etaleGalSheafAct CH h ((etaleOrdinaryRestriction πp AddCommGrpCat.{0}).obj F) :=
    katoRB_trace_unit CH _
  rw [katoRBTrGen, e1, Category.assoc, ← Category.assoc ((etaleDirectImage πp AddCommGrpCat.{0}).map
      ((etaleR1Trace ρ hρ).app ((etaleOrdinaryRestriction πp AddCommGrpCat.{0}).obj F))),
    ← Functor.map_comp, e2, Functor.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← Category.assoc, ← katoRB_act_compIso ρ πp p hp C CH ι hι h F, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

end CompIso

section Tower

variable (n M : ℕ) [NeZero M]

/-- `ρ_n : U_n ⟶ U_n⁺` is surjective (instance). -/
instance katoRB_rho_surjective : Surjective (katoRealRhoFull n M) :=
  etaleGU_spec_surjective_of_integral
    (katoRealIota_injective (katoCyc_twoM_eq n M) (katoRealFull_ne_zero M))

/-- Restriction from the real layer: `π⁺_* π⁺^{-1} F ⟶ π_* π^{-1} F`, on sections over `W` the
restriction along `1 ×_U ρ : W ×_U U_n ⟶ W ×_U U_n⁺`. -/
def katoRBRes (F : EtaleAb (katoTowU M)) :
    (etaleDirectImage (katoRealPiFull n M) AddCommGrpCat.{0}).obj
        ((etaleOrdinaryRestriction (katoRealPiFull n M) AddCommGrpCat.{0}).obj F) ⟶
      (etaleDirectImage (katoTowPiU n M) AddCommGrpCat.{0}).obj
        ((etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).obj F) :=
  katoRBResGen (katoRealRhoFull n M) (katoRealPiFull n M) (katoTowPiU n M)
    (katoRealFull_comp n M) F

theorem katoRBRes_app (F : EtaleAb (katoTowU M)) (W : (katoTowU M).Etale) (b) :
    (katoRBRes n M F).hom.app (op W) b = F.obj.map (katoRBResApp (katoRealRhoFull n M)
      (katoRealPiFull n M) (katoTowPiU n M) (katoRealFull_comp n M) W).op b :=
  rfl

/-- The deck transformation `δ` of `U_n` over `U_n⁺`: `act δ ≫ ρ = ρ`. -/
theorem katoRB_act_delta_rho :
    (katoTowCoverFull n M).act (katoRealDelta n) ≫ katoRealRhoFull n M = katoRealRhoFull n M :=
  (katoRealCoverTopFull n M).act_comp ⟨katoRealDelta n, Subgroup.mem_zpowers _⟩

/-- `H = {1, δ}`. -/
theorem katoRB_H_cases (h : katoRealH n) :
    (h : katoTowG n) = 1 ∨ (h : katoTowG n) = katoRealDelta n := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h.2
  have ho : orderOf (katoRealDelta n) = 2 :=
    orderOf_eq_prime (by rw [sq]; exact katoRealDelta_mul_self n) (katoRealDelta_ne_one n)
  rw [← hk, ← zpow_mod_orderOf, ho]
  rcases Int.emod_two_eq_zero_or_one k with h0 | h1
  · left
    rw [Nat.cast_ofNat, h0, zpow_zero]
  · right
    rw [Nat.cast_ofNat, h1, zpow_one]

/-- Restriction from the real layer is invariant under `δ`. -/
theorem katoRBRes_act (F : EtaleAb (katoTowU M)) :
    katoRBRes n M F ≫ 𝟙 _ =
      katoRBRes n M F ≫ etaleGalSheafAct (katoTowCoverFull n M) (katoRealDelta n) F := by
  rw [Category.comp_id]
  ext W b
  change F.obj.map (katoRBResApp (katoRealRhoFull n M) (katoRealPiFull n M) (katoTowPiU n M)
      (katoRealFull_comp n M) W.unop).op b = F.obj.map (etaleGalActApp (katoTowCoverFull n M) (katoRealDelta n) W.unop).op
    (F.obj.map (katoRBResApp (katoRealRhoFull n M) (katoRealPiFull n M) (katoTowPiU n M)
      (katoRealFull_comp n M) W.unop).op b)
  exact (congrArg (fun m => F.obj.map (Quiver.Hom.op m) b)
    (katoRB_actApp_res _ _ _ _ _ _ (katoRB_act_delta_rho n M) W.unop).symm).trans
    (etaleTr_map_map F _ _ b).symm

/-- **Descent on sections**: a section of `π_* π^{-1} F` invariant under `δ` is the
restriction of a unique section of `π⁺_* π⁺^{-1} F`. -/
theorem katoRBRes_descent (F : EtaleAb (katoTowU M)) (W : (katoTowU M).Etale)
    (a : ((etaleDirectImage (katoTowPiU n M) AddCommGrpCat.{0}).obj
        ((etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).obj F)).obj.obj (op W))
    (ha : (etaleGalSheafAct (katoTowCoverFull n M) (katoRealDelta n) F).hom.app (op W) a = a) :
    ∃! b, (katoRBRes n M F).hom.app (op W) b = a := by
  refine katoRB_descent_sections (katoRealRhoFull n M) (katoRealPiFull n M) (katoTowPiU n M)
    (katoRealFull_comp n M) (katoTowCoverFull n M) (katoRealCoverTopFull n M) Subtype.val
    (katoRealCoverTopFull_act n M) F W a (fun h => ?_)
  rcases katoRB_H_cases n h with h1 | h1
  · rw [h1]
    have e : etaleGalActApp (katoTowCoverFull n M) 1 W = 𝟙 _ :=
      congrArg (fun T => T.app W) (etaleGalAct_one (katoTowCoverFull n M))
    rw [e, op_id, F.obj.map_id]
    rfl
  · rw [h1]
    exact ha

/-- **`π⁺_* π⁺^{-1} F` is the equalizer of `1` and `δ` on `π_* π^{-1} F`** (Galois descent along
the degree-`2` cover `ρ : U_n ⟶ U_n⁺`). -/
def katoRBRes_isLimit (F : EtaleAb (katoTowU M)) :
    IsLimit (Fork.ofι (katoRBRes n M F) (katoRBRes_act n M F)) :=
  katoRB_isLimit_of_sections _ _ (katoRBRes_descent n M F) _

/-- **Corestriction to the real layer** `π_* π^{-1} F ⟶ π⁺_* π⁺^{-1} F`: the isomorphism
`π_* π^{-1} F ≅ π⁺_* ρ_* ρ^{-1} π⁺^{-1} F` (`etaleTrCompDirectImageIso` transported along
`ρ ≫ π⁺ = π`) followed by `π⁺_*` of the trace of `ρ`. -/
def katoRBTr (F : EtaleAb (katoTowU M)) :
    (etaleDirectImage (katoTowPiU n M) AddCommGrpCat.{0}).obj
        ((etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).obj F) ⟶
      (etaleDirectImage (katoRealPiFull n M) AddCommGrpCat.{0}).obj
        ((etaleOrdinaryRestriction (katoRealPiFull n M) AddCommGrpCat.{0}).obj F) :=
  katoRBTrGen (katoRealRhoFull n M) (katoRealPiFull n M) (katoTowPiU n M) (katoRealFull_comp n M)
    (katoRealRhoFull_shriekToStar_isIso n M) F

/-- **Restriction after corestriction is `1 + δ`** on `π_* π^{-1} F`. -/
theorem katoRBTr_res (F : EtaleAb (katoTowU M)) :
    katoRBTr n M F ≫ katoRBRes n M F =
      𝟙 _ + etaleGalSheafAct (katoTowCoverFull n M) (katoRealDelta n) F := by
  have : Fintype (katoRealH n) := Fintype.ofFinite _
  have h1 := katoRB_tr_res (katoRealRhoFull n M) (katoRealPiFull n M) (katoTowPiU n M)
    (katoRealFull_comp n M) (katoTowCoverFull n M) (katoRealCoverTopFull n M) Subtype.val
    (katoRealCoverTopFull_act n M) (katoRealRhoFull_shriekToStar_isIso n M) F
  refine h1.trans ?_
  rw [Fintype.sum_eq_add ⟨1, Subgroup.one_mem _⟩ ⟨katoRealDelta n, Subgroup.mem_zpowers _⟩
    (fun e => katoRealDelta_ne_one n (congrArg Subtype.val e).symm)
    (fun x hx => absurd (katoRB_H_cases n x) (fun hc => by
      rcases hc with hc | hc
      · exact hx.1 (Subtype.ext hc)
      · exact hx.2 (Subtype.ext hc))), etaleGalSheafAct_one]

section Induced

variable {Γp : Type} [Group Γp] [TopologicalSpace Γp] [DiscreteTopology Γp] [Finite Γp]
  {πq : katoTowG n →* Γp} (h : DeltaCSetup πq (katoRealDelta n))

/-- `galoisSheaf` preserves limits (local instance; it is a right adjoint). -/
local instance katoRBSheaf_preservesLimits :
    PreservesLimits (galoisSheaf (katoGTEtaQ M) katoGTOmega) :=
  (genericAdjunction (katoGTEtaQ M) katoGTOmega).rightAdjoint_preservesLimits

theorem katoRBGal_hf (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    ((katoGBInducedIsoTower n M).app N).symm.inv ≫
        (galoisSheaf (katoGTEtaQ M) katoGTOmega).map (𝟙 _) ≫
          ((katoGBInducedIsoTower n M).app N).symm.hom = 𝟙 _ := by
  simp

theorem katoRBGal_hg (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    ((katoGBInducedIsoTower n M).app N).symm.inv ≫
        (galoisSheaf (katoGTEtaQ M) katoGTOmega).map
          ((galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) (katoRealDelta n)).app N) ≫
          ((katoGBInducedIsoTower n M).app N).symm.hom =
      etaleGalSheafAct (katoTowCoverFull n M) (katoRealDelta n)
        ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N) := by
  simp only [Iso.symm_inv, Iso.symm_hom, Iso.app_hom, Iso.app_inv]
  rw [← Category.assoc, ← katoGBCTower_action, Category.assoc, Iso.hom_inv_id_app]
  exact Category.comp_id _

include h in
theorem katoRBGal_w (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    ((galoisSheaf (katoGTEtaQ M) katoGTOmega).map
        ((deltaCModNorm (katoGBQ n) πq (katoGBQ_continuous n)).app N) ≫
        ((katoGBInducedIsoTower n M).app N).symm.hom) ≫ 𝟙 _ =
      ((galoisSheaf (katoGTEtaQ M) katoGTOmega).map
        ((deltaCModNorm (katoGBQ n) πq (katoGBQ_continuous n)).app N) ≫
        ((katoGBInducedIsoTower n M).app N).symm.hom) ≫
        etaleGalSheafAct (katoTowCoverFull n M) (katoRealDelta n)
          ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N) := by
  rw [← katoRBGal_hg, Category.comp_id, Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc,
    ← Functor.map_comp, ← katoRB_norm_translate (katoGBQ n) h (katoGBQ_continuous n) N,
    Category.comp_id]

/-- `galoisSheaf (M ⊗ ℤ[Γp]) ⟶ galoisSheaf (M ⊗ ℤ[G_n]) ≅ π_* π^{-1} galoisSheaf M` is the
equalizer of `1` and `δ`. -/
def katoRBGalFork_isLimit (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    IsLimit (Fork.ofι _ (katoRBGal_w n M h N)) :=
  katoRB_fork_transport (isLimitForkMapOfIsLimit (galoisSheaf (katoGTEtaQ M) katoGTOmega) _
    (katoRBModNorm_isLimit (katoGBQ n) h (katoGBQ_continuous n) N))
    ((katoGBInducedIsoTower n M).app N).symm (katoRBGal_hf n M N) (katoRBGal_hg n M N) _

/-- The component at `N` of the real-layer induced-sheaf isomorphism. -/
def katoRBInducedIsoApp (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (galoisSheaf (katoGTEtaQ M) katoGTOmega ⋙
        etaleOrdinaryRestriction (katoRealPiFull n M) AddCommGrpCat.{0} ⋙
          etaleDirectImage (katoRealPiFull n M) AddCommGrpCat.{0}).obj N ≅
      (galCoindTensor (πq.comp (katoGBQ n)) (deltaC_continuous_comp _ πq (katoGBQ_continuous n)) ⋙
        galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N :=
  IsLimit.conePointUniqueUpToIso (katoRBRes_isLimit n M ((galoisSheaf (katoGTEtaQ M)
    katoGTOmega).obj N)) (katoRBGalFork_isLimit n M h N)

theorem katoRBInducedIsoApp_hom_comp (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (katoRBInducedIsoApp n M h N).hom ≫
      (galoisSheaf (katoGTEtaQ M) katoGTOmega).map
        ((deltaCModNorm (katoGBQ n) πq (katoGBQ_continuous n)).app N) ≫
        ((katoGBInducedIsoTower n M).app N).symm.hom =
      katoRBRes n M ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N) :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero

theorem katoRBRes_naturality {F F' : EtaleAb (katoTowU M)} (φ : F ⟶ F') :
    (etaleDirectImage (katoRealPiFull n M) AddCommGrpCat.{0}).map
        ((etaleOrdinaryRestriction (katoRealPiFull n M) AddCommGrpCat.{0}).map φ) ≫
        katoRBRes n M F' =
      katoRBRes n M F ≫ (etaleDirectImage (katoTowPiU n M) AddCommGrpCat.{0}).map
        ((etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).map φ) :=
  (Functor.sheafPushforwardContinuousNatTrans (katoRBResNat (katoRealRhoFull n M)
    (katoRealPiFull n M) (katoTowPiU n M) (katoRealFull_comp n M)) AddCommGrpCat.{0}
    (katoTowU M).smallEtaleTopology (katoTowU M).smallEtaleTopology).naturality φ

theorem katoRBInducedIsoApp_naturality {N N' : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)}
    (f : N ⟶ N') :
    (galoisSheaf (katoGTEtaQ M) katoGTOmega ⋙
        etaleOrdinaryRestriction (katoRealPiFull n M) AddCommGrpCat.{0} ⋙
          etaleDirectImage (katoRealPiFull n M) AddCommGrpCat.{0}).map f ≫
        (katoRBInducedIsoApp n M h N').hom =
      (katoRBInducedIsoApp n M h N).hom ≫
        (galCoindTensor (πq.comp (katoGBQ n)) (deltaC_continuous_comp _ πq (katoGBQ_continuous n)) ⋙
          galoisSheaf (katoGTEtaQ M) katoGTOmega).map f := by
  have hm : Mono ((galoisSheaf (katoGTEtaQ M) katoGTOmega).map
      ((deltaCModNorm (katoGBQ n) πq (katoGBQ_continuous n)).app N') ≫
        ((katoGBInducedIsoTower n M).app N').symm.hom) := by
    have := Fork.IsLimit.mono (katoRBGalFork_isLimit n M h N')
    rwa [Fork.ι_ofι] at this
  rw [← cancel_mono ((galoisSheaf (katoGTEtaQ M) katoGTOmega).map
      ((deltaCModNorm (katoGBQ n) πq (katoGBQ_continuous n)).app N') ≫
        ((katoGBInducedIsoTower n M).app N').symm.hom), Category.assoc,
    katoRBInducedIsoApp_hom_comp]
  have e1 := (katoGBInducedIsoTower n M).inv.naturality f
  have e2 := (deltaCModNorm (katoGBQ n) πq (katoGBQ_continuous n)).naturality f
  simp only [Functor.comp_map, Iso.symm_hom, Iso.app_inv] at e1 ⊢
  rw [Category.assoc, ← Category.assoc ((galoisSheaf (katoGTEtaQ M) katoGTOmega).map _),
    ← Functor.map_comp, e2, Functor.map_comp, Category.assoc, e1]
  have e3 := katoRBInducedIsoApp_hom_comp n M h N
  simp only [Iso.symm_hom, Iso.app_inv] at e3
  rw [reassoc_of% e3]
  exact katoRBRes_naturality n M ((galoisSheaf (katoGTEtaQ M) katoGTOmega).map f)

/-- **(RB1) The induced sheaf on the real layer**: for any `πq : G_n ↠ Γp` with fibres
`{x, δ x}`, `π⁺_* π⁺^{-1} (galoisSheaf M) ≅ galoisSheaf (M ⊗ ℤ[Γp])`, natural in `M`.
It is characterised by `katoRBInducedIsoOf_hom_norm`. -/
def katoRBInducedIsoOf :
    galoisSheaf (katoGTEtaQ M) katoGTOmega ⋙
        etaleOrdinaryRestriction (katoRealPiFull n M) AddCommGrpCat.{0} ⋙
          etaleDirectImage (katoRealPiFull n M) AddCommGrpCat.{0} ≅
      galCoindTensor (πq.comp (katoGBQ n)) (deltaC_continuous_comp _ πq (katoGBQ_continuous n)) ⋙
        galoisSheaf (katoGTEtaQ M) katoGTOmega :=
  NatIso.ofComponents (katoRBInducedIsoApp n M h) (katoRBInducedIsoApp_naturality n M h)

/-- **(RB2, restriction)**: under `katoRBInducedIsoOf` and `katoGBInducedIsoTower`, restriction
from the real layer `π⁺_* π⁺^{-1} F ⟶ π_* π^{-1} F` is `galoisSheaf` of the transfer
`s₊ = deltaCModNorm` (`g ↦ g ∘ πq`). -/
theorem katoRBInducedIsoOf_hom_norm (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (katoRBInducedIsoOf n M h).hom.app N ≫
        (galoisSheaf (katoGTEtaQ M) katoGTOmega).map
          ((deltaCModNorm (katoGBQ n) πq (katoGBQ_continuous n)).app N) =
      katoRBRes n M ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N) ≫
        (katoGBInducedIsoTower n M).hom.app N := by
  rw [← katoRBInducedIsoApp_hom_comp n M h N]
  simp [katoRBInducedIsoOf]

/-- `galoisSheaf` is additive (local instance). -/
local instance katoRBSheaf_additive : (galoisSheaf (katoGTEtaQ M) katoGTOmega).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- `katoGBInducedIsoTower` at `N`, with its source written as `π_* π^{-1} (galoisSheaf N)`. -/
def katoRBTowerApp (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (etaleDirectImage (katoTowPiU n M) AddCommGrpCat.{0}).obj
        ((etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).obj
          ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)) ≅
      (galoisSheaf (katoGTEtaQ M) katoGTOmega).obj
        ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N) :=
  (katoGBInducedIsoTower n M).app N

theorem katoRBTowerApp_action (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    etaleGalSheafAct (katoTowCoverFull n M) (katoRealDelta n)
        ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N) ≫ (katoRBTowerApp n M N).hom =
      (katoRBTowerApp n M N).hom ≫ (galoisSheaf (katoGTEtaQ M) katoGTOmega).map
        ((galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) (katoRealDelta n)).app N) :=
  katoGBCTower_action n M (katoRealDelta n) N

include h in
theorem katoRBTowerApp_ps [DecidableEq Γp] (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (katoRBTowerApp n M N).hom ≫ (galoisSheaf (katoGTEtaQ M) katoGTOmega).map
        ((deltaCModProj (katoGBQ n) πq (katoGBQ_continuous n)).app N) ≫
      (galoisSheaf (katoGTEtaQ M) katoGTOmega).map
        ((deltaCModNorm (katoGBQ n) πq (katoGBQ_continuous n)).app N) ≫
      (katoRBTowerApp n M N).inv =
    𝟙 _ + etaleGalSheafAct (katoTowCoverFull n M) (katoRealDelta n)
        ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N) := by
  have e1 : (deltaCModProj (katoGBQ n) πq (katoGBQ_continuous n)).app N ≫
      (deltaCModNorm (katoGBQ n) πq (katoGBQ_continuous n)).app N =
      𝟙 _ + (galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) (katoRealDelta n)).app N := by
    have := congrArg (fun T => T.app N)
      (deltaCModProj_comp_norm (katoGBQ n) (katoGBQ_continuous n) h)
    simpa only [NatTrans.comp_app, NatTrans.app_add, NatTrans.id_app] using this
  rw [← Category.assoc ((galoisSheaf (katoGTEtaQ M) katoGTOmega).map _), ← Functor.map_comp, e1,
    Functor.map_add, CategoryTheory.Functor.map_id, Preadditive.add_comp, Preadditive.comp_add,
    Category.id_comp, Iso.hom_inv_id, ← Category.assoc, ← katoRBTowerApp_action, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- **(RB2, corestriction)**: under `katoGBInducedIsoTower` and `katoRBInducedIsoOf`,
corestriction to the real layer (`katoRBTr`, `π⁺_*` of the trace of `ρ`) is `galoisSheaf` of the
fibre-sum projection `p₊ = deltaCModProj`. -/
theorem katoRBInducedIsoOf_trace [DecidableEq Γp]
    (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    katoRBTr n M ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N) ≫
        (katoRBInducedIsoOf n M h).hom.app N =
      (katoGBInducedIsoTower n M).hom.app N ≫ (galoisSheaf (katoGTEtaQ M) katoGTOmega).map
        ((deltaCModProj (katoGBQ n) πq (katoGBQ_continuous n)).app N) := by
  have hm : Mono ((galoisSheaf (katoGTEtaQ M) katoGTOmega).map
      ((deltaCModNorm (katoGBQ n) πq (katoGBQ_continuous n)).app N) ≫
        (katoRBTowerApp n M N).inv) :=
    Fork.IsLimit.mono (katoRBGalFork_isLimit n M h N)
  have hc : (katoRBInducedIsoOf n M h).hom.app N ≫
      (galoisSheaf (katoGTEtaQ M) katoGTOmega).map
        ((deltaCModNorm (katoGBQ n) πq (katoGBQ_continuous n)).app N) ≫
        (katoRBTowerApp n M N).inv =
      katoRBRes n M ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N) :=
    katoRBInducedIsoApp_hom_comp n M h N
  have hT := katoRBTr_res n M ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)
  have hR := katoRBTowerApp_ps n M h N
  have e : (katoGBInducedIsoTower n M).hom.app N = (katoRBTowerApp n M N).hom := rfl
  rw [e]
  apply hm.right_cancellation
  rw [Category.assoc, hc, hT, Category.assoc, hR]

end Induced

section Models

/-- Lane P's complex conjugation `deltaCConj n` is `katoRealDelta n`. -/
theorem katoRB_conj_eq (n : ℕ) : deltaCConj n = katoRealDelta n := by
  apply katoReal_ext
  rw [katoRealDelta_zeta]
  have h := deltaCChi_spec n (deltaCConj n)
  rw [deltaCChi_conj] at h
  refine h.trans ?_
  have hz := IsCyclotomicExtension.zeta_spec (2 ^ (n + 2)) ℚ (Kn n)
  have hN : 2 ^ (n + 2) ∣ ((-1 : ZMod (2 ^ (n + 2))).val + 1) := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one,
      neg_add_cancel]
  have h1 : IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (Kn n) ^
      ((-1 : ZMod (2 ^ (n + 2))).val + 1) = 1 := (hz.pow_eq_one_iff_dvd _).mpr hN
  rw [pow_succ] at h1
  exact eq_inv_of_mul_eq_one_left h1


/-- The discrete topology on `Γ_n = CycGroup n` (local instance). -/
local instance katoRBCycTop : TopologicalSpace (ZInQ.Manuscript.RC.IwasawaLimit.CycGroup n) := ⊥

/-- `CycGroup n` is discrete (local instance). -/
local instance katoRBCycDiscrete :
    DiscreteTopology (ZInQ.Manuscript.RC.IwasawaLimit.CycGroup n) := ⟨rfl⟩

/-- The discrete topology on `Γ_n = G_n ⧸ ⟨δ⟩` (local instance). -/
local instance katoRBGammaTop : TopologicalSpace (katoRealGamma n) := ⊥

/-- `G_n ⧸ ⟨δ⟩` is discrete (local instance). -/
local instance katoRBGammaDiscrete : DiscreteTopology (katoRealGamma n) := ⟨rfl⟩

/-- Lane P's projection `deltaCPi n : G_n ↠ Γ_n` has fibres `{x, δ x}` for `δ = katoRealDelta n`. -/
theorem katoRBSetupCyc : DeltaCSetup (deltaCPi n) (katoRealDelta n) :=
  katoRB_conj_eq n ▸ deltaCSetup_level n

/-- `H = ⟨δ⟩ = {1, δ}` as a membership statement. -/
theorem katoRB_mem_H (g : katoTowG n) : g ∈ katoRealH n ↔ (g = 1 ∨ g = katoRealDelta n) :=
  ⟨fun hg => katoRB_H_cases n ⟨g, hg⟩, fun hg => by
    rcases hg with rfl | rfl
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers _⟩

/-- The quotient map `G_n ↠ G_n ⧸ ⟨δ⟩` has fibres `{x, δ x}`. -/
theorem katoRBSetupQuot : DeltaCSetup (QuotientGroup.mk' (katoRealH n)) (katoRealDelta n) :=
  deltaCSetup_quotient _ (katoRB_mem_H n) (katoRealDelta_ne_one n)

theorem katoRB_ker_deltaCPi : (deltaCPi n).ker = katoRealH n := by
  ext g
  rw [MonoidHom.mem_ker, katoRB_mem_H, ← map_one (deltaCPi n), eq_comm,
    (katoRBSetupCyc n).fib 1 g, mul_one]

/-- The two models of `Γ_n`: `G_n ⧸ ⟨δ⟩ ≃* CycGroup n`, induced by `deltaCPi n`. -/
def katoRBGammaEquiv : katoRealGamma n ≃* ZInQ.Manuscript.RC.IwasawaLimit.CycGroup n :=
  (QuotientGroup.quotientMulEquivOfEq (katoRB_ker_deltaCPi n)).symm.trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (katoRBSetupCyc n).surj)

theorem katoRBGammaEquiv_mk (σ : katoTowG n) :
    katoRBGammaEquiv n (QuotientGroup.mk' (katoRealH n) σ) = deltaCPi n σ :=
  rfl

/-- **(RB1), Lane P's model**: `π⁺_* π⁺^{-1} (galoisSheaf M) ≅ galoisSheaf (M ⊗ ℤ[Γ_n])` for
`q₊ = deltaCPi n ∘ katoGBQ n`. -/
def katoRBInducedIso :
    galoisSheaf (katoGTEtaQ M) katoGTOmega ⋙
        etaleOrdinaryRestriction (katoRealPiFull n M) AddCommGrpCat.{0} ⋙
          etaleDirectImage (katoRealPiFull n M) AddCommGrpCat.{0} ≅
      galCoindTensor ((deltaCPi n).comp (katoGBQ n))
          (deltaC_continuous_comp _ (deltaCPi n) (katoGBQ_continuous n)) ⋙
        galoisSheaf (katoGTEtaQ M) katoGTOmega :=
  katoRBInducedIsoOf n M (katoRBSetupCyc n)

/-- **(RB1), quotient model**: the same for `q₊ = (G_n ↠ G_n ⧸ ⟨δ⟩) ∘ katoGBQ n`, the group of
the Galois cover `katoRealCoverFull n M`. -/
def katoRBInducedIsoQuot :
    galoisSheaf (katoGTEtaQ M) katoGTOmega ⋙
        etaleOrdinaryRestriction (katoRealPiFull n M) AddCommGrpCat.{0} ⋙
          etaleDirectImage (katoRealPiFull n M) AddCommGrpCat.{0} ≅
      galCoindTensor ((QuotientGroup.mk' (katoRealH n)).comp (katoGBQ n))
          (deltaC_continuous_comp _ (QuotientGroup.mk' (katoRealH n)) (katoGBQ_continuous n)) ⋙
        galoisSheaf (katoGTEtaQ M) katoGTOmega :=
  katoRBInducedIsoOf n M (katoRBSetupQuot n)

/-- **(RB2, restriction), Lane P's model**: restriction from the real layer is `s₊ˢ`. -/
theorem katoRBInducedIso_hom_norm (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (katoRBInducedIso n M).hom.app N ≫
        (galoisSheaf (katoGTEtaQ M) katoGTOmega).map
          ((deltaCModNorm (katoGBQ n) (deltaCPi n) (katoGBQ_continuous n)).app N) =
      katoRBRes n M ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N) ≫
        (katoGBInducedIsoTower n M).hom.app N :=
  katoRBInducedIsoOf_hom_norm n M (katoRBSetupCyc n) N

/-- **(RB2, restriction), quotient model.** -/
theorem katoRBInducedIsoQuot_hom_norm (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (katoRBInducedIsoQuot n M).hom.app N ≫
        (galoisSheaf (katoGTEtaQ M) katoGTOmega).map
          ((deltaCModNorm (katoGBQ n) (QuotientGroup.mk' (katoRealH n))
            (katoGBQ_continuous n)).app N) =
      katoRBRes n M ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N) ≫
        (katoGBInducedIsoTower n M).hom.app N :=
  katoRBInducedIsoOf_hom_norm n M (katoRBSetupQuot n) N

/-- `G_n ⧸ ⟨δ⟩` has decidable equality (local instance). -/
local instance katoRBGammaDecEq : DecidableEq (katoRealGamma n) := Classical.decEq _

/-- **(RB2, corestriction), Lane P's model**: corestriction to the real layer is `p₊ˢ`. -/
theorem katoRBInducedIso_trace (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    katoRBTr n M ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N) ≫
        (katoRBInducedIso n M).hom.app N =
      (katoGBInducedIsoTower n M).hom.app N ≫ (galoisSheaf (katoGTEtaQ M) katoGTOmega).map
        ((deltaCModProj (katoGBQ n) (deltaCPi n) (katoGBQ_continuous n)).app N) :=
  katoRBInducedIsoOf_trace n M (katoRBSetupCyc n) N

/-- **(RB2, corestriction), quotient model.** -/
theorem katoRBInducedIsoQuot_trace (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    katoRBTr n M ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N) ≫
        (katoRBInducedIsoQuot n M).hom.app N =
      (katoGBInducedIsoTower n M).hom.app N ≫ (galoisSheaf (katoGTEtaQ M) katoGTOmega).map
        ((deltaCModProj (katoGBQ n) (QuotientGroup.mk' (katoRealH n))
          (katoGBQ_continuous n)).app N) :=
  katoRBInducedIsoOf_trace n M (katoRBSetupQuot n) N

/-- **(RB2) in Lane P's notation**: `cor ≫ RB1 = katoGBInducedIsoTower ≫ katoDCp`. -/
theorem katoRBInducedIso_trace_katoDCp (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    katoRBTr n M ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N) ≫
        (katoRBInducedIso n M).hom.app N =
      (katoGBInducedIsoTower n M).hom.app N ≫ katoDCp n M N :=
  katoRBInducedIso_trace n M N

/-- **(RB2) in Lane P's notation**: `RB1 ≫ katoDCs = res ≫ katoGBInducedIsoTower`. -/
theorem katoRBInducedIso_norm_katoDCs (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (katoRBInducedIso n M).hom.app N ≫ katoDCs n M N =
      katoRBRes n M ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N) ≫
        (katoGBInducedIsoTower n M).hom.app N :=
  katoRBInducedIso_hom_norm n M N

end Models

end Tower

end ZInQ.Manuscript.RC.KatoSupport
