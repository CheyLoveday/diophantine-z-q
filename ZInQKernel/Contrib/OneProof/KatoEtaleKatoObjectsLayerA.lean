import ZInQKernel.Contrib.OneProof.KatoEtaleKatoObjectsBase
import ZInQKernel.Contrib.OneProof.KatoEtaleGaloisBridgeCompat
import ZInQKernel.Contrib.OneProof.KatoEtaleCycTowerTrace

/-! # Corestriction along a layer of the cyclotomic tower is a coefficient projection

Notation: `ρ = ρ_n : U_{n+1} ⟶ U_n` (the layer), `π = π_n : U_n ⟶ U`, `p = π_{n+1}`,
`F = galoisSheaf N`, `I_n = katoGBInducedIsoTower n M : π_{n*} π_n^{-1} F ≅ galoisSheaf (N ⊗ ℤ[G_n])`.

The induced-sheaf isomorphisms `I_n` are normalised by the chosen embeddings `ι_n : K_n ⟶ Ω`
(`katoGTEmb n`), which are chosen independently for each `n`. Writing `e : K_n ⟶ K_{n+1}` for the
tower embedding, `ι_{n+1} ∘ e = ι_n ∘ τ` for a unique `τ ∈ G_n` (`katoKOLATwist`), and on schemes
`x̄_{n+1} ≫ η_{n+1} ≫ ρ = x̄_n ≫ η_n ≫ act τ⁻¹` (`katoKOLA_twist_point`). Consequently the
corestriction along the layer corresponds to the coefficient projection followed by the
translation by `τ` (`katoKOLA_cor_proj_twist`); without compatibility of the embeddings the
untwisted statement cannot be expected.

* `katoKOLAGraph`, `katoKOLAComponent`: for `ρ ≫ π = p` and a Galois cover `C` of `π`, the
  restriction `p^{-1} π_* π^{-1} F ⟶ p^{-1} F` along the graph `v ↦ (v, act γ (ρ v))`.
* `katoKOLA_tower_component`: the corestriction along `ρ`, followed by the `γ`-th mixed
  component, is the sum of the components `etaleGalComponent C'' δ` with `q δ = γ` (from
  `etaleGTU_tower_matrix`).
* `katoKOLA_component`: after `π_{n+1}^{-1}` and `katoGBPullbackIso (n+1)`, the evaluation at
  `x ∈ G_n` of `I_n` is the mixed component of index `x * τ`.
* `katoKOLA_cor_proj_tw`, `katoKOLA_cor_proj_twist`: the main statement. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction NumberField

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

/-- Finite biproducts of abelian étale sheaves (local instance). -/
local instance katoKOLAHasFiniteBiproducts (X : Scheme.{0}) : HasFiniteBiproducts (EtaleAb X) :=
  HasFiniteBiproducts.of_hasFiniteProducts

/-- The composite `W ↦ W ×_U U'` is continuous (local instance). -/
local instance katoKOLAComposite_isContinuous {U' U : Scheme.{0}} (π : U' ⟶ U) [Etale π] :
    Functor.IsContinuous (etaleBaseChange π ⋙ etalePostcompose π)
      U.smallEtaleTopology U.smallEtaleTopology :=
  Functor.isContinuous_comp _ _ _ U'.smallEtaleTopology _

/-- The composite `V ↦ V ×_U U'` on étale `U''`-schemes is continuous (local instance). -/
local instance katoKOLATriple_isContinuous {U'' U' U : Scheme.{0}} (π : U' ⟶ U) (p : U'' ⟶ U)
    [Etale π] [Etale p] :
    Functor.IsContinuous (etalePostcompose p ⋙ etaleBaseChange π ⋙ etalePostcompose π)
      U''.smallEtaleTopology U.smallEtaleTopology :=
  Functor.isContinuous_comp _ _ _ U.smallEtaleTopology _

section Generic

variable {U'' U' U : Scheme.{0}} (ρ : U'' ⟶ U') (π : U' ⟶ U) (p : U'' ⟶ U) [Etale ρ] [Etale π]
  [Etale p] (hp : ρ ≫ π = p) {Γ : Type} [Group Γ] [Finite Γ] (C : EtaleGaloisCover π Γ)

/-- The mixed graph `v ↦ (v, act γ (ρ v))`, `V ⟶ V ×_U U'` for `V` étale over `U''`. -/
def katoKOLAGraphLeft (γ : Γ) (V : U''.Etale) : V.left ⟶ pullback (V.hom ≫ p) π :=
  pullback.lift (𝟙 V.left) (V.hom ≫ ρ ≫ C.act γ)
    (by rw [Category.id_comp, Category.assoc, Category.assoc, C.act_comp, hp])

omit [Etale ρ] [Etale π] [Etale p] in
theorem katoKOLAGraphLeft_fst (γ : Γ) (V : U''.Etale) :
    katoKOLAGraphLeft ρ π p hp C γ V ≫ pullback.fst (V.hom ≫ p) π = 𝟙 V.left :=
  pullback.lift_fst _ _ _

omit [Etale ρ] [Etale π] [Etale p] in
theorem katoKOLAGraphLeft_snd (γ : Γ) (V : U''.Etale) :
    katoKOLAGraphLeft ρ π p hp C γ V ≫ pullback.snd (V.hom ≫ p) π = V.hom ≫ ρ ≫ C.act γ :=
  pullback.lift_snd _ _ _

/-- The mixed graph as a morphism of étale `U`-schemes. -/
def katoKOLAGraphApp (γ : Γ) (V : U''.Etale) :
    (etalePostcompose p).obj V ⟶
      (etalePostcompose p ⋙ etaleBaseChange π ⋙ etalePostcompose π).obj V :=
  MorphismProperty.Over.homMk (katoKOLAGraphLeft ρ π p hp C γ V) (by
    change katoKOLAGraphLeft ρ π p hp C γ V ≫ pullback.snd (V.hom ≫ p) π ≫ π = V.hom ≫ p
    rw [← Category.assoc, katoKOLAGraphLeft_snd, Category.assoc, Category.assoc, C.act_comp, hp])
    trivial

omit [Etale ρ] [Etale π] [Etale p] in
theorem katoKOLAGraphLeft_comm (γ : Γ) (V₁ V₂ : U''.Etale) (gl : V₁.left ⟶ V₂.left)
    (hg : gl ≫ V₂.hom = V₁.hom)
    (m : pullback (V₁.hom ≫ p) π ⟶ pullback (V₂.hom ≫ p) π)
    (hm1 : m ≫ pullback.fst (V₂.hom ≫ p) π = pullback.fst (V₁.hom ≫ p) π ≫ gl)
    (hm2 : m ≫ pullback.snd (V₂.hom ≫ p) π = pullback.snd (V₁.hom ≫ p) π) :
    gl ≫ katoKOLAGraphLeft ρ π p hp C γ V₂ = katoKOLAGraphLeft ρ π p hp C γ V₁ ≫ m := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, katoKOLAGraphLeft_fst, hm1, ← Category.assoc,
      katoKOLAGraphLeft_fst, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, Category.assoc, katoKOLAGraphLeft_snd, hm2, katoKOLAGraphLeft_snd,
      ← Category.assoc, hg]

/-- The mixed graphs are natural in `V`. -/
def katoKOLAGraph (γ : Γ) :
    etalePostcompose p ⟶ etalePostcompose p ⋙ etaleBaseChange π ⋙ etalePostcompose π where
  app V := katoKOLAGraphApp ρ π p hp C γ V
  naturality V₁ V₂ g := by
    apply MorphismProperty.Over.Hom.ext
    have hm1 : ((etaleBaseChange π).map ((etalePostcompose p).map g)).left ≫
        pullback.fst (V₂.hom ≫ p) π = pullback.fst (V₁.hom ≫ p) π ≫ g.left :=
      (etaleBaseChange_isPullback_fst π ((etalePostcompose p).map g)).w
    have hm2 : ((etaleBaseChange π).map ((etalePostcompose p).map g)).left ≫
        pullback.snd (V₂.hom ≫ p) π = pullback.snd (V₁.hom ≫ p) π :=
      MorphismProperty.Over.w ((etaleBaseChange π).map ((etalePostcompose p).map g))
    exact katoKOLAGraphLeft_comm ρ π p hp C γ V₁ V₂ g.left (MorphismProperty.Over.w g) _ hm1 hm2

/-- The mixed component `p^{-1} π_* π^{-1} F ⟶ p^{-1} F`: restriction along the mixed graphs. -/
def katoKOLAComponent (γ : Γ) (F : EtaleAb U) :
    (etaleOrdinaryRestriction p AddCommGrpCat.{0}).obj
        ((etaleDirectImage π AddCommGrpCat.{0}).obj
          ((etaleOrdinaryRestriction π AddCommGrpCat.{0}).obj F)) ⟶
      (etaleOrdinaryRestriction p AddCommGrpCat.{0}).obj F :=
  (Functor.sheafPushforwardContinuousNatTrans (katoKOLAGraph ρ π p hp C γ) AddCommGrpCat.{0}
    U''.smallEtaleTopology U.smallEtaleTopology).app F

omit [Etale ρ] in
theorem katoKOLAComponent_hom_app (γ : Γ) (F : EtaleAb U) (V : U''.Etale) :
    (katoKOLAComponent ρ π p hp C γ F).hom.app (op V) =
      F.obj.map ((katoKOLAGraph ρ π p hp C γ).app V).op :=
  rfl

/-- For `p = ρ ≫ π`, the mixed component is `ρ^{-1}` of the component of the cover `C`. -/
theorem katoKOLAComponent_eq (γ : Γ) (F : EtaleAb U) :
    (etaleTrRestrictionCompIso ρ π ((etaleDirectImage π AddCommGrpCat.{0}).obj
        ((etaleOrdinaryRestriction π AddCommGrpCat.{0}).obj F))).inv ≫
      (etaleOrdinaryRestriction ρ AddCommGrpCat.{0}).map (etaleGalComponent C γ F) ≫
      (etaleTrRestrictionCompIso ρ π F).hom =
    katoKOLAComponent ρ π (ρ ≫ π) rfl C γ F := by
  ext1
  refine NatTrans.ext (funext fun V => ?_)
  induction V with | op V => ?_
  have key : etaleTrCompHom ρ π V ≫ (etaleGalGraph C γ).app ((etalePostcompose ρ).obj V) ≫
      (etalePostcompose π).map ((etaleBaseChange π).map (etaleTrCompInv ρ π V)) =
      (katoKOLAGraph ρ π (ρ ≫ π) rfl C γ).app V := by
    apply MorphismProperty.Over.Hom.ext
    have hm1 : ((etaleBaseChange π).map (etaleTrCompInv ρ π V)).left ≫
        pullback.fst (V.hom ≫ ρ ≫ π) π = pullback.fst ((V.hom ≫ ρ) ≫ π) π ≫ 𝟙 V.left :=
      (etaleBaseChange_isPullback_fst π (etaleTrCompInv ρ π V)).w
    have hm2 : ((etaleBaseChange π).map (etaleTrCompInv ρ π V)).left ≫
        pullback.snd (V.hom ≫ ρ ≫ π) π = pullback.snd ((V.hom ≫ ρ) ≫ π) π :=
      MorphismProperty.Over.w ((etaleBaseChange π).map (etaleTrCompInv ρ π V))
    change 𝟙 V.left ≫ etaleGalGraphLeft C γ ((etalePostcompose ρ).obj V) ≫
      ((etaleBaseChange π).map (etaleTrCompInv ρ π V)).left =
        katoKOLAGraphLeft ρ π (ρ ≫ π) rfl C γ V
    apply pullback.hom_ext
    · rw [Category.id_comp]
      exact (Category.assoc _ _ _).trans
        ((congrArg (etaleGalGraphLeft C γ ((etalePostcompose ρ).obj V) ≫ ·) hm1).trans
          ((Category.assoc _ _ _).symm.trans ((Category.comp_id _).trans
            ((etaleGalGraphLeft_fst C γ _).trans
              (katoKOLAGraphLeft_fst ρ π (ρ ≫ π) rfl C γ V).symm))))
    · rw [Category.id_comp]
      exact (Category.assoc _ _ _).trans
        ((congrArg (etaleGalGraphLeft C γ ((etalePostcompose ρ).obj V) ≫ ·) hm2).trans
          ((etaleGalGraphLeft_snd C γ _).trans ((Category.assoc _ _ _).trans
            (katoKOLAGraphLeft_snd ρ π (ρ ≫ π) rfl C γ V).symm)))
  rw [katoKOLAComponent_hom_app, ← key, op_comp, op_comp, F.obj.map_comp, F.obj.map_comp]
  rfl

variable {Γ'' : Type} [Group Γ''] [Finite Γ''] (C'' : EtaleGaloisCover p Γ'') (q : Γ'' →* Γ)
  (hq : ∀ δ, C''.act δ ≫ ρ = ρ ≫ C.act (q δ))

theorem katoKOLA_pushPullCongr_self {X Y : Scheme.{0}} (f : X ⟶ Y) [Etale f] (h : f = f)
    (F : EtaleAb Y) : (katoKOBPushPullCongr h F).hom = 𝟙 _ :=
  rfl

include hq in
/-- **Corestriction along a tower layer, componentwise.** After `p^{-1}`, the corestriction
`p_* p^{-1} F ⟶ π_* π^{-1} F` along `ρ` followed by the mixed component of index `γ` is the sum
of the components `δ` of the cover `C''` of `p` with `q δ = γ`. -/
theorem katoKOLA_tower_component [IsSeparated ρ] (hρ : IsIso (etaleR1ShriekToStar ρ)) (γ : Γ)
    (F : EtaleAb U) [Fintype Γ''] [DecidableEq Γ] :
    (etaleOrdinaryRestriction p AddCommGrpCat.{0}).map
        ((katoKOBPushPullCongr hp.symm F).hom ≫ (etaleTrCompDirectImageIso ρ π F).hom ≫
          (etaleDirectImage π AddCommGrpCat.{0}).map
            ((etaleR1Trace ρ hρ).app ((etaleOrdinaryRestriction π AddCommGrpCat.{0}).obj F))) ≫
      katoKOLAComponent ρ π p hp C γ F =
    ∑ δ ∈ Finset.univ.filter (fun δ => q δ = γ), etaleGalComponent C'' δ F := by
  subst hp
  have hm := etaleGTU_tower_matrix C'' C q hq hρ γ F
  rw [etaleGalDecompApp_hom_π, Iso.inv_comp_eq] at hm
  rw [katoKOLA_pushPullCongr_self, Category.id_comp, ← katoKOLAComponent_eq, hm,
    biproduct.desc_eq, Preadditive.comp_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [← Category.assoc, etaleGalDecompApp_hom_π]
  split_ifs
  · exact Category.comp_id _
  · exact Limits.comp_zero

end Generic

section Tower

variable (n M : ℕ) [NeZero M]

/-- Decidable equality on `G_n` (local instance). -/
local instance katoKOLADecEq (n : ℕ) : DecidableEq (katoTowG n) := Classical.decEq _

/-- The twist `τ ∈ G_n` with `ι_{n+1} ∘ e = ι_n ∘ τ`. -/
def katoKOLATwist (n : ℕ) : katoTowG n := Classical.choose (katoKOB_emb_twist n)

theorem katoKOLATwist_spec (n : ℕ) (x : Kn n) :
    katoGTEmb (n + 1) (katoTowEmb n x) = katoGTEmb n (katoKOLATwist n x) :=
  Classical.choose_spec (katoKOB_emb_twist n) x

/-- `q_n` kills `Gal(Ω/K_{n+1})`. -/
theorem katoKOLA_q_phi (σ : katoGTOmega ≃ₐ[Kn (n + 1)] katoGTOmega) :
    katoGBQ n (katoGBPhi (n + 1) σ) = 1 := by
  rw [← katoKOB_res_comp_q n, MonoidHom.comp_apply,
    galCoind_q_phi (katoGBPhi (n + 1)) (katoGBQ (n + 1)) (katoGBQ_ker (n + 1)) σ, map_one]

/-- **The twist on schemes**: `x̄_{n+1} ≫ η_{n+1} ≫ ρ = x̄_n ≫ η_n ≫ act τ⁻¹` (ring level:
`ι_{n+1} ∘ e = ι_n ∘ τ`). -/
theorem katoKOLA_twist_point :
    geomPt (Kn (n + 1)) katoGTOmega ≫ katoGTEtaN (n + 1) M ≫ katoTowRelFull n M =
      geomPt (Kn n) katoGTOmega ≫ katoGTEtaN n M ≫ katoTowActFull n M (katoKOLATwist n)⁻¹ := by
  rw [katoGTEtaN, katoGTEtaN, k16GenericPoint, k16GenericPoint, katoTowActFull, katoTowActOf,
    inv_inv]
  unfold geomPt
  rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply IsLocalization.ringHom_ext (Submonoid.powers ((2 : 𝓞 (Kn n)) * (M : 𝓞 (Kn n))))
  ext y
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
    katoTowLocAut_algebraMap, RingHom.algebraMap_toAlgebra, katoTowRelRingOf_algebraMap,
    IsLocalization.Away.lift, IsLocalization.lift_eq]
  exact katoKOLATwist_spec n (y : Kn n)

/-- Evaluation at `x ∈ G_n`, `Res_{n+1} (N ⊗ ℤ[G_n]) ⟶ Res_{n+1} N`, `f ↦ f x`: it is
`Gal(Ω/K_{n+1})`-equivariant since `q_n` kills `Gal(Ω/K_{n+1})`. -/
def katoKOLAEval (x : katoTowG n) (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (katoGBRes (n + 1)).obj ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N) ⟶
      (katoGBRes (n + 1)).obj N :=
  ObjectProperty.homMk
    { hom := AddCommGrpCat.ofHom (Pi.evalAddMonoidHom (fun _ : katoTowG n => N.obj.V) x)
      comm := fun σ => by
        ext f
        change (N.obj.ρ (katoGBPhi (n + 1) σ)).asHom.hom (f (x * katoGBQ n (katoGBPhi (n + 1) σ))) =
          (N.obj.ρ (katoGBPhi (n + 1) σ)).asHom.hom (f x)
        rw [katoKOLA_q_phi, mul_one] }

/-- The mixed components for the layer `U_{n+1} ⟶ U_n`. -/
abbrev katoKOLAComp (γ : katoTowG n) (F : EtaleAb (katoTowU M)) :=
  katoKOLAComponent (katoTowRelFull n M) (katoTowPiU n M) (katoTowPiU (n + 1) M)
    (katoTowRelFull_comp n M) (katoTowCoverFull n M) γ F

/-- **The mixed point identity.** For a `K_{n+1}`-point `t` of `V ×_{U_{n+1}} Spec K_{n+1}` with
underlying `ℚ`-point `t̄`, `σ⁻¹ • katoGBCIndPt t̄ σ` (level `n`) is the image of `t̄` under the
mixed graph of index `q_n σ * τ`. -/
theorem katoKOLA_point (V : (katoTowUn (n + 1) M).Etale)
    (t : Fib (Kn (n + 1)) katoGTOmega ((etaleBaseChange (katoGTEtaN (n + 1) M)).obj V))
    (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) :
    (galAction ℚ katoGTOmega).smul σ⁻¹
        (katoGBCIndPt n M ((etalePostcompose (katoTowPiU (n + 1) M)).obj V)
          (katoGBCPt (n + 1) M V t) σ) =
      (point ℚ katoGTOmega).fiber.map ((etaleBaseChange (katoGTEtaQ M)).map
        ((katoKOLAGraph (katoTowRelFull n M) (katoTowPiU n M) (katoTowPiU (n + 1) M)
          (katoTowRelFull_comp n M) (katoTowCoverFull n M)
            (katoGBQ n σ * katoKOLATwist n)).app V)) (katoGBCPt (n + 1) M V t) := by
  apply katoGBCFst_ext (katoGTEtaQ M)
  rw [katoGBCFst_smul, katoGBCFst_map]
  apply pullback.hom_ext
  · exact katoGBC_aux7 _ _ (katoGBC_galOver_inv_mul σ) _ _ _ (katoGBCIndPt_fst n M _ _ σ) _
      (katoKOLAGraphLeft_fst (katoTowRelFull n M) (katoTowPiU n M) (katoTowPiU (n + 1) M)
        (katoTowRelFull_comp n M) (katoTowCoverFull n M) _ V)
  · have hb : katoGBCFst (katoGTEtaQ M) (katoGBCPt (n + 1) M V t) ≫
        (V.hom ≫ katoTowRelFull n M ≫ katoTowActFull n M (katoKOLATwist n)) =
          geomPt (Kn n) katoGTOmega ≫ katoGTEtaN n M := by
      rw [katoGBCPt_fst]
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ katoTowRelFull n M ≫
        katoTowActFull n M (katoKOLATwist n)) (katoGBCFst_cond (katoGTEtaN (n + 1) M) t)).trans ?_)
      rw [Category.assoc, reassoc_of% (katoKOLA_twist_point n M), ← katoTowCoverFull_act,
        ← katoTowCoverFull_act, ← (katoTowCoverFull n M).act_mul, mul_inv_cancel,
        (katoTowCoverFull n M).act_one, Category.comp_id]
    have hG : katoKOLAGraphLeft (katoTowRelFull n M) (katoTowPiU n M) (katoTowPiU (n + 1) M)
        (katoTowRelFull_comp n M) (katoTowCoverFull n M) (katoGBQ n σ * katoKOLATwist n) V ≫
          pullback.snd (V.hom ≫ katoTowPiU (n + 1) M) (katoTowPiU n M) =
        (V.hom ≫ katoTowRelFull n M ≫ katoTowActFull n M (katoKOLATwist n)) ≫
          katoTowActFull n M (katoGBQ n σ) := by
      rw [katoKOLAGraphLeft_snd, Category.assoc, Category.assoc, ← katoTowCoverFull_act,
        ← katoTowCoverFull_act, ← (katoTowCoverFull n M).act_mul]
    exact katoGBC_aux8 _ _ _ _ _ _ (katoGBCIndPt_snd n M _ _ σ) (katoGBC_key n M σ) _ _ hb _ hG

/-- **(c), mixed level.** After `π_{n+1}^{-1}` and `katoGBPullbackIso (n+1)`, the evaluation at
`x ∈ G_n` of `I_n` is the mixed component of index `x * τ`. -/
theorem katoKOLA_component (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) (x : katoTowG n) :
    (etaleOrdinaryRestriction (katoTowPiU (n + 1) M) AddCommGrpCat.{0}).map
        ((katoGBInducedIsoTower n M).hom.app N) ≫
      (katoGBPullbackIso (n + 1) M).hom.app
          ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N) ≫
        (galoisSheaf (katoGTEtaN (n + 1) M) katoGTOmega).map (katoKOLAEval n x N) =
    katoKOLAComp n M (x * katoKOLATwist n) ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N) ≫
      (katoGBPullbackIso (n + 1) M).hom.app N := by
  rw [← katoGBCInducedIsoTower_eq]
  ext1
  refine NatTrans.ext (funext fun V => ?_)
  induction V with | op V => ?_
  ext s
  apply Subtype.ext
  funext t
  refine (congrFun (katoGBCPullbackIso_apply (n + 1) M
    ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N) V
      ((((etaleOrdinaryRestriction (katoTowPiU (n + 1) M) AddCommGrpCat.{0}).map
        ((katoGBCInducedIsoTower n M).hom.app N)).hom.app (op V)).hom s) t) x).trans ?_
  refine (katoGBCInducedIsoTower_apply n M N _ s (katoGBCPt (n + 1) M V t) x).trans ?_
  refine Eq.trans ?_ (katoGBCPullbackIso_apply (n + 1) M N V
    (((katoKOLAComp n M (x * katoKOLATwist n)
      ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)).hom.app (op V)).hom s) t).symm
  refine ((s : (galAction ℚ katoGTOmega).equivariantMaps N.obj _).2 _ _).symm.trans ?_
  have hpt := (katoKOLA_point n M V t (Function.surjInv (katoGBQ_surjective n) x)).trans
    (congrArg (fun γ => (point ℚ katoGTOmega).fiber.map
      ((etaleBaseChange (katoGTEtaQ M)).map ((katoKOLAGraph (katoTowRelFull n M) (katoTowPiU n M)
        (katoTowPiU (n + 1) M) (katoTowRelFull_comp n M) (katoTowCoverFull n M)
          (γ * katoKOLATwist n)).app V)) (katoGBCPt (n + 1) M V t))
      (Function.surjInv_eq (katoGBQ_surjective n) x))
  rw [hpt]
  rfl

/-- Maps into `galoisSheaf_{K_{n+1}}(Res (N ⊗ ℤ[G_n]))` are determined by their composites with
the evaluations at all `x ∈ G_n`. -/
theorem katoKOLA_ev_ext (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega))
    {Z : EtaleAb (katoTowUn (n + 1) M)}
    (f g : Z ⟶ (galoisSheaf (katoGTEtaN (n + 1) M) katoGTOmega).obj
      ((katoGBRes (n + 1)).obj ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N)))
    (h : ∀ x, f ≫ (galoisSheaf (katoGTEtaN (n + 1) M) katoGTOmega).map (katoKOLAEval n x N) =
      g ≫ (galoisSheaf (katoGTEtaN (n + 1) M) katoGTOmega).map (katoKOLAEval n x N)) :
    f = g := by
  ext1
  refine NatTrans.ext (funext fun V => ?_)
  induction V with | op V => ?_
  ext a
  apply Subtype.ext
  funext t
  funext x
  exact congrArg (fun φ : Z ⟶ (galoisSheaf (katoGTEtaN (n + 1) M) katoGTOmega).obj
      ((katoGBRes (n + 1)).obj N) =>
    (((φ.hom.app (op V)).hom a : (galAction (Kn (n + 1)) katoGTOmega).equivariantMaps
      ((katoGBRes (n + 1)).obj N).obj _).1 t)) (h x)

/-- `galoisSheaf_{K_{n+1}}` of (projection, translation by `τ`, evaluation at `x`) is the sum of
the evaluations at the `δ ∈ G_{n+1}` with `res δ = τ * x`. -/
theorem katoKOLA_sum_eq (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) (x : katoTowG n) :
    (galoisSheaf (katoGTEtaN (n + 1) M) katoGTOmega).map ((katoGBRes (n + 1)).map
        ((katoKOBProj n).app N ≫ (galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n)
          (katoKOLATwist n)).app N) ≫ katoKOLAEval n x N) =
      ∑ δ ∈ Finset.univ.filter (fun δ => katoTowRes n δ = katoKOLATwist n * x),
        (galoisSheaf (katoGTEtaN (n + 1) M) katoGTOmega).map (katoGBCEval (n + 1) δ N) := by
  ext1
  refine NatTrans.ext (funext fun V => ?_)
  induction V with | op V => ?_
  ext a
  refine Eq.trans ?_ (map_sum (katoGBCEvalAt V a)
    (fun δ => (galoisSheaf (katoGTEtaN (n + 1) M) katoGTOmega).map (katoGBCEval (n + 1) δ N))
      _).symm
  apply Subtype.ext
  funext t
  refine (finsum_eq_sum_of_fintype _).trans ?_
  erw [AddSubgroup.val_finsetSum, Finset.sum_apply]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun δ _ => ?_
  split_ifs <;> rfl

/-- `katoKOLA_tower_component` for the layer `U_{n+1} ⟶ U_n`. -/
theorem katoKOLA_cor_component (γ : katoTowG n) (F : EtaleAb (katoTowU M)) :
    (etaleOrdinaryRestriction (katoTowPiU (n + 1) M) AddCommGrpCat.{0}).map
        ((katoKOBPushPullCongr (katoTowRelFull_comp n M).symm F).hom ≫ katoKOBCorSheaf n M F) ≫
      katoKOLAComp n M γ F =
    ∑ δ ∈ Finset.univ.filter (fun δ => katoTowRes n δ = γ),
      etaleGalComponent (katoTowCoverFull (n + 1) M) δ F :=
  katoKOLA_tower_component (katoTowRelFull n M) (katoTowPiU n M) (katoTowPiU (n + 1) M)
    (katoTowRelFull_comp n M) (katoTowCoverFull n M) (katoTowCoverFull (n + 1) M) (katoTowRes n)
    (katoTowCoverFull_act_rel n M) (katoTowRelFull_shriekToStar_isIso n M) γ F

/-- **Corestriction along the layer is the twisted coefficient projection.** Under the
induced-sheaf isomorphisms, the corestriction `π_{n+1,*} π_{n+1}^{-1} F ⟶ π_{n*} π_n^{-1} F`
(`F = galoisSheaf N`) is `galoisSheaf` of `f ↦ (x ↦ ∑_{res δ = τ x} f δ)`, the coefficient
projection followed by the translation by the twist `τ = katoKOLATwist n`. -/
theorem katoKOLA_cor_proj_tw (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (katoKOBPushPullCongr (katoTowRelFull_comp n M).symm
        ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)).hom ≫
      katoKOBCorSheaf n M ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N) ≫
        (katoGBInducedIsoTower n M).hom.app N =
    (katoGBInducedIsoTower (n + 1) M).hom.app N ≫
      (galoisSheaf (katoGTEtaQ M) katoGTOmega).map ((katoKOBProj n).app N ≫
        (galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) (katoKOLATwist n)).app N) := by
  apply etaleGal_restriction_faithful (katoTowPiU (n + 1) M)
  have katoKOLAMono : Mono ((katoGBPullbackIso (n + 1) M).hom.app
      ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N)) :=
    inferInstanceAs (Mono ((katoGBPullbackIso (n + 1) M).app
      ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N)).hom)
  rw [← cancel_mono ((katoGBPullbackIso (n + 1) M).hom.app
    ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N))]
  apply katoKOLA_ev_ext n M N
  intro x
  have hc := katoKOLA_cor_component n M (x * katoKOLATwist n)
    ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)
  rw [Functor.map_comp, Category.assoc] at hc
  have nat : (etaleOrdinaryRestriction (katoTowPiU (n + 1) M) AddCommGrpCat.{0}).map
        ((galoisSheaf (katoGTEtaQ M) katoGTOmega).map ((katoKOBProj n).app N ≫
          (galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) (katoKOLATwist n)).app N)) ≫
        (katoGBPullbackIso (n + 1) M).hom.app
          ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N) =
      (katoGBPullbackIso (n + 1) M).hom.app
          ((galCoindTensor (katoGBQ (n + 1)) (katoGBQ_continuous (n + 1))).obj N) ≫
        (galoisSheaf (katoGTEtaN (n + 1) M) katoGTOmega).map ((katoGBRes (n + 1)).map
          ((katoKOBProj n).app N ≫ (galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n)
            (katoKOLATwist n)).app N)) :=
    (katoGBPullbackIso (n + 1) M).hom.naturality _
  have hL : ((etaleOrdinaryRestriction (katoTowPiU (n + 1) M) AddCommGrpCat.{0}).map
        ((katoKOBPushPullCongr (katoTowRelFull_comp n M).symm
          ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)).hom ≫
        katoKOBCorSheaf n M ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N) ≫
          (katoGBInducedIsoTower n M).hom.app N) ≫
        (katoGBPullbackIso (n + 1) M).hom.app
          ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N)) ≫
        (galoisSheaf (katoGTEtaN (n + 1) M) katoGTOmega).map (katoKOLAEval n x N) =
      (∑ δ ∈ Finset.univ.filter (fun δ => katoTowRes n δ = x * katoKOLATwist n),
        etaleGalComponent (katoTowCoverFull (n + 1) M) δ
          ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)) ≫
        (katoGBPullbackIso (n + 1) M).hom.app N := by
    simp only [Functor.map_comp, Category.assoc]
    rw [katoKOLA_component, reassoc_of% hc]
  have hR : ((etaleOrdinaryRestriction (katoTowPiU (n + 1) M) AddCommGrpCat.{0}).map
        ((katoGBInducedIsoTower (n + 1) M).hom.app N ≫
          (galoisSheaf (katoGTEtaQ M) katoGTOmega).map ((katoKOBProj n).app N ≫
            (galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n)
              (katoKOLATwist n)).app N)) ≫
        (katoGBPullbackIso (n + 1) M).hom.app
          ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N)) ≫
        (galoisSheaf (katoGTEtaN (n + 1) M) katoGTOmega).map (katoKOLAEval n x N) =
      (∑ δ ∈ Finset.univ.filter (fun δ => katoTowRes n δ = katoKOLATwist n * x),
        etaleGalComponent (katoTowCoverFull (n + 1) M) δ
          ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)) ≫
        (katoGBPullbackIso (n + 1) M).hom.app N := by
    rw [Functor.map_comp, Category.assoc, Category.assoc, reassoc_of% nat,
      ← (galoisSheaf (katoGTEtaN (n + 1) M) katoGTOmega).map_comp, katoKOLA_sum_eq,
      Preadditive.comp_sum, Preadditive.comp_sum, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun δ _ => katoGBCTower_component (n + 1) M N δ
  rw [hL, hR, katoKOB_galois_comm n x (katoKOLATwist n)]

/-- **Main statement** (existential form, `τ` independent of `N`). -/
theorem katoKOLA_cor_proj_twist : ∃ τ : katoTowG n,
    ∀ N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega),
    (katoKOBPushPullCongr (katoTowRelFull_comp n M).symm
        ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)).hom ≫
      katoKOBCorSheaf n M ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N) ≫
        (katoGBInducedIsoTower n M).hom.app N =
    (katoGBInducedIsoTower (n + 1) M).hom.app N ≫
      (galoisSheaf (katoGTEtaQ M) katoGTOmega).map ((katoKOBProj n).app N ≫
        (galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) τ).app N) :=
  ⟨katoKOLATwist n, katoKOLA_cor_proj_tw n M⟩

/-- Translating by `δ ∈ G_{n+1}` and then projecting is projecting and then translating by
`res δ`. -/
theorem katoKOLA_translate_proj (δ : katoTowG (n + 1))
    (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (galCoindTensorTranslate (katoGBQ (n + 1)) (katoGBQ_continuous (n + 1)) δ).app N ≫
        (katoKOBProj n).app N =
      (katoKOBProj n).app N ≫
        (galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) (katoTowRes n δ)).app N := by
  ext f
  funext z
  change (∑ᶠ y, if katoTowRes n y = z then f (δ * y) else 0) =
    ∑ᶠ y, if katoTowRes n y = katoTowRes n δ * z then f y else 0
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact Fintype.sum_equiv (Equiv.mulLeft δ) _ _ fun y => by
    simp only [Equiv.coe_mulLeft, map_mul, mul_right_inj]

/-- Translations on `N ⊗ ℤ[G_n]` commute (`G_n` is commutative). -/
theorem katoKOLA_translate_comm (a b : katoTowG n)
    (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) a).app N ≫
        (galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) b).app N =
      (galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) b).app N ≫
        (galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) a).app N := by
  ext f
  funext x
  change f (a * (b * x)) = f (b * (a * x))
  rw [← mul_assoc, ← mul_assoc, katoKOB_galois_comm n a b]

/-- **Equivariance of the corestriction along the layer**: the action of `δ ∈ G_{n+1}` on
`π_{n+1,*} π_{n+1}^{-1} F` corresponds to the action of `res δ ∈ G_n` on `π_{n*} π_n^{-1} F`
(`F = galoisSheaf N`). -/
theorem katoKOLA_cor_equivariant (δ : katoTowG (n + 1))
    (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    etaleGalSheafAct (katoTowCoverFull (n + 1) M) δ ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N) ≫
      (katoKOBPushPullCongr (katoTowRelFull_comp n M).symm
        ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)).hom ≫
        katoKOBCorSheaf n M ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N) =
    (katoKOBPushPullCongr (katoTowRelFull_comp n M).symm
        ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)).hom ≫
      katoKOBCorSheaf n M ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N) ≫
        etaleGalSheafAct (katoTowCoverFull n M) (katoTowRes n δ)
          ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N) := by
  have katoKOLAMonoI : Mono ((katoGBInducedIsoTower n M).hom.app N) :=
    inferInstanceAs (Mono ((katoGBInducedIsoTower n M).app N).hom)
  rw [← cancel_mono ((katoGBInducedIsoTower n M).hom.app N)]
  simp only [Category.assoc]
  rw [katoGBCTower_action n M (katoTowRes n δ) N, reassoc_of% (katoKOLA_cor_proj_tw n M N),
    katoKOLA_cor_proj_tw n M N, reassoc_of% (katoGBCTower_action (n + 1) M δ N),
    ← Functor.map_comp, ← Functor.map_comp, ← Category.assoc, katoKOLA_translate_proj,
    Category.assoc, Category.assoc, katoKOLA_translate_comm]

/-- With compatible embeddings, the twist is trivial. -/
theorem katoKOLATwist_eq_one (h : ∀ x : Kn n, katoGTEmb (n + 1) (katoTowEmb n x) = katoGTEmb n x) :
    katoKOLATwist n = 1 := by
  ext x
  apply (katoGTEmb n).toRingHom.injective
  change katoGTEmb n (katoKOLATwist n x) = katoGTEmb n x
  rw [← katoKOLATwist_spec, h]

/-- **The untwisted statement, for compatible embeddings** `ι_{n+1} ∘ e = ι_n`. -/
theorem katoKOLA_cor_proj_of_compat
    (h : ∀ x : Kn n, katoGTEmb (n + 1) (katoTowEmb n x) = katoGTEmb n x)
    (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (katoKOBPushPullCongr (katoTowRelFull_comp n M).symm
        ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)).hom ≫
      katoKOBCorSheaf n M ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N) ≫
        (katoGBInducedIsoTower n M).hom.app N =
    (katoGBInducedIsoTower (n + 1) M).hom.app N ≫
      (galoisSheaf (katoGTEtaQ M) katoGTOmega).map ((katoKOBProj n).app N) := by
  rw [katoKOLA_cor_proj_tw, katoKOLATwist_eq_one n h, galCoindTensorTranslate_one,
    NatTrans.id_app, Category.comp_id]

end Tower

end ZInQ.Manuscript.RC.KatoSupport
