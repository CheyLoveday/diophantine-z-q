import ZInQKernel.Contrib.OneProof.KatoEtaleGaloisBridge
import ZInQKernel.Contrib.OneProof.KatoEtaleGaloisUncond

/-! # Compatibilities of the induced-sheaf isomorphism on the cyclotomic tower

Notation: `U = Spec ℤ[1/(2M)]`, `U_n = Spec 𝓞_{K_n}[1/(2M)]`, `π = katoTowPiU n M`,
`G = Gal(Ω/ℚ)`, `G_n = katoTowG n = Gal(K_n/ℚ)`, `q = katoGBQ n : G ↠ G_n` (restriction),
`C = katoTowCoverFull n M` (the Galois cover `U_n ⟶ U`), `galoisSheaf = galoisSheaf η Ω` over `U`.

## Conventions

* `σ ∈ G` acts on geometric points (`Ω`-points) on the left by `σ • t = Spec(σ) ≫ t`
  (`galAction`); `γ ∈ G_n` acts on `U_n` by `act γ = Spec(γ⁻¹)` (`katoTowActFull`).
* `M ⊗ ℤ[G_n]` is `galCoindTensor q`: functions `f : G_n → M` with
  `(σ • f)(x) = σ • f (x * q σ)`; `galCoindTensorTranslate δ` is `f ↦ (x ↦ f (δ * x))`.
* The `γ`-th component of the decomposition `etaleGalDecompApp C` is `etaleGalComponent γ`,
  restriction along the graph `v ↦ (v, act γ v)`; the action `etaleGalSheafAct δ` is restriction
  along `1 ×_U act δ`.

## Route

The field-level isomorphism `katoGBCoindIso` of `KatoEtaleGaloisBridge` comes from uniqueness of
right adjoints, which has no usable section formula. We use instead a concrete isomorphism
`katoGBCCoindIso` (`katoGBCCoindIsoField`): sections of `ε_* E_{K_n}^{-1} N` over `X` are
`Gal(Ω/K_n)`-equivariant maps on the `K_n`-points of `X ×_ℚ K_n`, which are the `ℚ`-points of `X`;
Frobenius reciprocity sends `ψ` to `t ↦ (g ↦ ψ (g • t, x̄_n))`. We also replace the transport
along `η_n ≫ π = ε ≫ η` in `katoGTCompIso` by restriction along the canonical isomorphism of
fibre products (`katoGBCCompIso`). With these, `katoGBCInducedIsoTower` is built exactly as
`katoGBInducedIsoTower` (pullback isomorphism, push-forward, coinduction, `galCoindResIso`).

* `katoGBCInducedIsoTower_apply`: for a section `s` over `V'`, a `ℚ`-point `p` of `V' ×_U Spec ℚ`
  and `x ∈ G_n`, the image of `s` at `p` and `x` is `σ_x⁻¹ • s (katoGBCIndPt p σ_x)`,
  `σ_x = surjInv x`.
* `katoGBC_key`: `Spec(σ⁻¹) ≫ x̄_n ≫ η_n = x̄_n ≫ η_n ≫ act (q σ)` (ring level
  `σ⁻¹ ∘ ι = ι ∘ (q σ)⁻¹`), whence the point identity `katoGBC_point`.

## Results

* **(c)** `katoGBC_component`, `katoGBC_decomp`, `katoGBCDecompIso_eq`: after `π^{-1}` and
  `katoGBPullbackIso`, evaluation at `x` corresponds to the component of the graph of the same
  `x`; the composite isomorphism
  `π^{-1}π_*π^{-1} galoisSheaf M ≅ ⨁_{G_n} π^{-1} galoisSheaf M` (`katoGBCDecompIso`) equals
  `etaleGalDecompApp C`. No permutation or inversion of the index occurs.
* **(a)** `katoGBC_trace`: `(etaleGU_trace C).app (galoisSheaf M) =
  katoGBCInducedIsoTower.hom.app M ≫ galoisSheaf.map ((galCoindSum q _).app M)`.
* **(b)** `katoGBC_action`: `etaleGalSheafAct C δ (galoisSheaf M) ≫ katoGBCInducedIsoTower.hom.app M
  = katoGBCInducedIsoTower.hom.app M ≫ galoisSheaf.map ((galCoindTensorTranslate q _ δ).app M)`,
  with the same `δ`.

## Comparison with the abstract isomorphism

* `katoGBCCompIso_eq`: `katoGBCCompIso = katoGTCompIso`.
* `katoGBCCoindIso_eq`: `katoGBCCoindIso = katoGBCoindIso`. Proof: the transformation
  `katoGBCTheta` built from `katoGBCCoindIso` satisfies the counit identity characterising
  `rightAdjointUniq` (`katoGBCTheta_counit`, checked on sections and germs in `katoGBCStar`;
  the unit of the field-package equivalence is the germ map, `katoGBC_unit_eq`), so it is
  `katoGBRightAdjIso` (`katoGBCRightAdjIso_hom_app`); the triangle identities then give the
  claim.
* `katoGBCInducedIsoTower_eq`: `katoGBCInducedIsoTower = katoGBInducedIsoTower`, hence (a), (b),
  (c) hold for `katoGBInducedIsoTower` itself: `katoGBCTower_component`, `katoGBCTower_decomp`,
  `katoGBCTower_trace`, `katoGBCTower_action`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction

universe u

attribute [local instance] etaleR1HasPullbacksAlong etaleR1IsStableUnderBaseChangeAlong
  etaleR1IsStableUnderComposition etaleR1HasFiniteBiproducts

section FieldCoind

variable {K K' Ω : Type u} [Field K] [Field K'] [Field Ω] [Algebra K K'] [Algebra K' Ω]
  [Algebra K Ω] [IsScalarTower K K' Ω]

/-- The `K'`-point `(t, x̄')` of `X ×_K K'` attached to a `K`-point `t` of `X`. -/
def katoGBCLift (X : (Spec (.of K)).Etale) (t : Fib K Ω X) :
    Fib K' Ω ((etaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap K K')))).obj X) :=
  Over.homMk (pullback.lift t.left (geomPt K' Ω) ((Over.w t).trans (etaleFR_geomPt_comp K K' Ω).symm))
    (pullback.lift_snd _ _ _)

/-- The `K`-point of `X` underlying a `K'`-point of `X ×_K K'`. -/
def katoGBCProj (X : (Spec (.of K)).Etale)
    (t : Fib K' Ω ((etaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap K K')))).obj X)) :
    Fib K Ω X :=
  Over.homMk (t.left ≫ pullback.fst X.hom (Spec.map (CommRingCat.ofHom (algebraMap K K')))) (by
    have h : t.left ≫ pullback.snd X.hom (Spec.map (CommRingCat.ofHom (algebraMap K K'))) =
        geomPt K' Ω := Over.w t
    exact (Category.assoc _ _ _).trans ((congrArg (t.left ≫ ·) pullback.condition).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
        (etaleFR_geomPt_comp K K' Ω)))))

theorem katoGBCLift_left (X : (Spec (.of K)).Etale) (t : Fib K Ω X) :
    (katoGBCLift (K' := K') X t).left = pullback.lift t.left (geomPt K' Ω)
      ((Over.w t).trans (etaleFR_geomPt_comp K K' Ω).symm) := rfl

theorem katoGBCProj_lift (X : (Spec (.of K)).Etale) (t : Fib K Ω X) :
    katoGBCProj X (katoGBCLift (K' := K') X t) = t := by
  apply Over.OverMorphism.ext
  exact pullback.lift_fst _ _ _

theorem katoGBCLift_proj (X : (Spec (.of K)).Etale)
    (t : Fib K' Ω ((etaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap K K')))).obj X)) :
    katoGBCLift X (katoGBCProj X t) = t := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact pullback.lift_fst _ _ _
  · exact (pullback.lift_snd _ _ _).trans (Over.w t).symm

variable [IsSepClosed Ω]

theorem katoGBCLift_smul (X : (Spec (.of K)).Etale) (τ : Ω ≃ₐ[K'] Ω) (t : Fib K Ω X) :
    katoGBCLift X ((galAction K Ω).smul (AlgEquiv.restrictScalarsHom K τ) t) =
      (galAction K' Ω).smul τ (katoGBCLift X t) := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · refine (pullback.lift_fst _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    erw [pullback.lift_fst]
    rfl
  · refine (pullback.lift_snd _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    erw [pullback.lift_snd]
    exact (Over.w (galOver τ)).symm

theorem katoGBCLift_smul' (X : (Spec (.of K)).Etale) (σ : Ω ≃ₐ[K] Ω) (t : Fib K Ω X) :
    katoGBCProj X ((katoGBCLift (K' := K') X ((galAction K Ω).smul σ t))) =
      (galAction K Ω).smul σ t :=
  katoGBCProj_lift X _

theorem katoGBCLift_natural {X Y : (Spec (.of K)).Etale} (f : X ⟶ Y) (t : Fib K Ω X) :
    katoGBCLift Y ((point K Ω).fiber.map f t) =
      (point K' Ω).fiber.map ((etaleBaseChange (Spec.map (CommRingCat.ofHom
        (algebraMap K K')))).map f) (katoGBCLift X t) := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · refine (pullback.lift_fst _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    erw [pullback.lift_fst, pullback.lift_fst_assoc]
    rfl
  · refine (pullback.lift_snd _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    erw [pullback.lift_snd, pullback.lift_snd]

section CoindSections

variable (φ : (Ω ≃ₐ[K'] Ω) →* (Ω ≃ₐ[K] Ω)) (hφ : ∀ τ : Ω ≃ₐ[K'] Ω,
  φ τ = AlgEquiv.restrictScalarsHom K τ)

include hφ in
theorem katoGBCLift_smulφ (X : (Spec (.of K)).Etale) (τ : Ω ≃ₐ[K'] Ω) (t : Fib K Ω X) :
    katoGBCLift X ((galAction K Ω).smul (φ τ) t) =
      (galAction K' Ω).smul τ (katoGBCLift X t) := by
  rw [hφ]
  exact katoGBCLift_smul X τ t

include hφ in
/-- Frobenius reciprocity on sections, forward map: a `Gal(Ω/K')`-equivariant map `ψ` on the
`K'`-points of `X ×_K K'` goes to the `Gal(Ω/K)`-equivariant map
`t ↦ (g ↦ ψ (lift (g • t)))` into the coinduced module. -/
def katoGBCCoindFwd (N : Action AddCommGrpCat.{u} (Ω ≃ₐ[K'] Ω)) (X : (Spec (.of K)).Etale) :
    (galAction K' Ω).equivariantMaps N
        ((etaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap K K')))).obj X) →+
      (galAction K Ω).equivariantMaps (galCoindObj φ N) X where
  toFun ψ := ⟨fun t => ⟨fun g => ψ.1 (katoGBCLift X ((galAction K Ω).smul g t)), fun h g => by
      change ψ.1 (katoGBCLift X ((galAction K Ω).smul (φ h * g) t)) =
        (N.ρ h).asHom.hom (ψ.1 (katoGBCLift X ((galAction K Ω).smul g t)))
      exact (congrArg ψ.1 ((congrArg (katoGBCLift X) ((galAction K Ω).smul_mul _ _ _)).trans
        (katoGBCLift_smulφ φ hφ X h _))).trans (ψ.2 h _)⟩, fun σ t => by
    apply Subtype.ext
    funext g
    change ψ.1 (katoGBCLift X ((galAction K Ω).smul g ((galAction K Ω).smul σ t))) =
      ψ.1 (katoGBCLift X ((galAction K Ω).smul (g * σ) t))
    rw [(galAction K Ω).smul_mul]⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem katoGBCCoindFwd_apply (N : Action AddCommGrpCat.{u} (Ω ≃ₐ[K'] Ω))
    (X : (Spec (.of K)).Etale) (ψ : (galAction K' Ω).equivariantMaps N
        ((etaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap K K')))).obj X))
    (t : Fib K Ω X) (g : Ω ≃ₐ[K] Ω) :
    ((katoGBCCoindFwd φ hφ N X ψ).1 t).1 g = ψ.1 (katoGBCLift X ((galAction K Ω).smul g t)) :=
  rfl

include hφ in
/-- Frobenius reciprocity on sections, inverse map: `F ↦ (t' ↦ F (proj t') 1)`. -/
def katoGBCCoindInv (N : Action AddCommGrpCat.{u} (Ω ≃ₐ[K'] Ω)) (X : (Spec (.of K)).Etale) :
    (galAction K Ω).equivariantMaps (galCoindObj φ N) X →+
      (galAction K' Ω).equivariantMaps N
        ((etaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap K K')))).obj X) where
  toFun F := ⟨fun t' => (F.1 (katoGBCProj X t')).1 1, fun τ t' => by
    have e : katoGBCProj X ((galAction K' Ω).smul τ t') =
        (galAction K Ω).smul (φ τ) (katoGBCProj X t') := by
      apply Over.OverMorphism.ext
      change ((galOver τ).left ≫ t'.left) ≫ pullback.fst _ _ =
        (galOver (φ τ)).left ≫ (t'.left ≫ pullback.fst _ _)
      refine (Category.assoc _ _ _).trans ?_
      congr 1
      rw [hφ]
      rfl
    change (F.1 (katoGBCProj X ((galAction K' Ω).smul τ t'))).1 1 =
      (N.ρ τ).asHom.hom ((F.1 (katoGBCProj X t')).1 1)
    erw [e, F.2 (φ τ)]
    change (F.1 (katoGBCProj X t')).1 (1 * φ τ) = _
    rw [one_mul, ← mul_one (φ τ)]
    exact (F.1 (katoGBCProj X t')).2 τ 1⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Frobenius reciprocity on the sections over `X`. -/
def katoGBCCoindEquiv (N : Action AddCommGrpCat.{u} (Ω ≃ₐ[K'] Ω)) (X : (Spec (.of K)).Etale) :
    (galAction K' Ω).equivariantMaps N
        ((etaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap K K')))).obj X) ≃+
      (galAction K Ω).equivariantMaps (galCoindObj φ N) X where
  toFun := katoGBCCoindFwd φ hφ N X
  invFun := katoGBCCoindInv φ hφ N X
  left_inv ψ := by
    apply Subtype.ext
    funext t'
    change ψ.1 (katoGBCLift X ((galAction K Ω).smul 1 (katoGBCProj X t'))) = ψ.1 t'
    erw [(galAction K Ω).smul_one, katoGBCLift_proj]
  right_inv F := by
    apply Subtype.ext
    funext t
    apply Subtype.ext
    funext g
    change (F.1 (katoGBCProj X (katoGBCLift X ((galAction K Ω).smul g t)))).1 1 = (F.1 t).1 g
    erw [katoGBCProj_lift, F.2 g]
    change (F.1 t).1 (1 * g) = _
    rw [one_mul]
  map_add' := map_add _

end CoindSections

section CoindSheaf

variable [Algebra.IsSeparable K Ω] [Algebra.IsSeparable K' Ω]
  (φ : (Ω ≃ₐ[K'] Ω) →* (Ω ≃ₐ[K] Ω)) (hφ : ∀ τ : Ω ≃ₐ[K'] Ω,
    φ τ = AlgEquiv.restrictScalarsHom K τ) (hφo : IsOpenMap φ) [φ.range.FiniteIndex]

/-- Frobenius reciprocity on sections, as an isomorphism of presheaves. -/
def katoGBCCoindPresheafIso (N : DiscreteGMod (Ω ≃ₐ[K'] Ω)) :
    (((etaleSheafEquiv K' Ω).inverse ⋙
        etaleDirectImage (Spec.map (CommRingCat.ofHom (algebraMap K K'))) AddCommGrpCat.{u}).obj
          N).obj ≅
      ((galCoind φ hφo ⋙ (etaleSheafEquiv K Ω).inverse).obj N).obj :=
  NatIso.ofComponents (fun X => (katoGBCCoindEquiv φ hφ N.obj X.unop).toAddCommGrpIso) (by
    intro X Y f
    ext ψ
    apply Subtype.ext
    funext t
    apply Subtype.ext
    funext g
    have h : katoGBCLift X.unop ((galAction K Ω).smul g ((point K Ω).fiber.map f.unop t)) =
        (point K' Ω).fiber.map ((etaleBaseChange (Spec.map (CommRingCat.ofHom
          (algebraMap K K')))).map f.unop) (katoGBCLift Y.unop ((galAction K Ω).smul g t)) := by
      exact (congrArg (katoGBCLift X.unop) ((galAction K Ω).map_smul f.unop g t).symm).trans
        (katoGBCLift_natural f.unop _)
    exact congrArg (fun t' => (ψ : (galAction K' Ω).equivariantMaps N.obj _).1 t') h.symm)

/-- **Push-forward along `Spec K' ⟶ Spec K` is coinduction, concretely**:
`ε_* ∘ E_{K'}^{-1} ≅ E_K^{-1} ∘ CoInd`. On sections over `X`, a `Gal(Ω/K')`-equivariant map
`ψ` on the `K'`-points of `X ×_K K'` goes to `t ↦ (g ↦ ψ (t_g))`, where `t_g` is the
`K'`-point `(g • t, x̄')` of `X ×_K K'` (`katoGBCCoindIsoField_hom_app_apply`). -/
def katoGBCCoindIsoField :
    (etaleSheafEquiv K' Ω).inverse ⋙
        etaleDirectImage (Spec.map (CommRingCat.ofHom (algebraMap K K'))) AddCommGrpCat.{u} ≅
      galCoind φ hφo ⋙ (etaleSheafEquiv K Ω).inverse :=
  NatIso.ofComponents (fun N => ObjectProperty.isoMk _ (katoGBCCoindPresheafIso φ hφ hφo N)) (by
    intro N N' g
    apply ObjectProperty.hom_ext
    ext X ψ
    apply Subtype.ext
    funext t
    apply Subtype.ext
    funext σ
    rfl)

theorem katoGBCCoindIsoField_hom_app_apply (N : DiscreteGMod (Ω ≃ₐ[K'] Ω))
    (X : (Spec (.of K)).Etale) (ψ : (galAction K' Ω).equivariantMaps N.obj
        ((etaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap K K')))).obj X))
    (t : Fib K Ω X) (g : Ω ≃ₐ[K] Ω) :
    (((((katoGBCCoindIsoField φ hφ hφo).hom.app N).hom.app (op X)).hom ψ :
      (galAction K Ω).equivariantMaps (galCoindObj φ N.obj) X).1 t).1 g =
        ψ.1 (katoGBCLift X ((galAction K Ω).smul g t)) :=
  rfl

end CoindSheaf

end FieldCoind

section Congr

variable {X Y : Scheme.{0}}

/-- For `f = g`, the identification `W ×_{Y,g} X ⟶ W ×_{Y,f} X` of étale `X`-schemes. -/
def katoGBCCongr {f g : X ⟶ Y} (h : f = g) (W : Y.Etale) :
    (etaleBaseChange g).obj W ⟶ (etaleBaseChange f).obj W :=
  eqToHom (by rw [h])

theorem katoGBCCongr_fst {f g : X ⟶ Y} (h : f = g) (W : Y.Etale) :
    (katoGBCCongr h W).left ≫ pullback.fst W.hom f = pullback.fst W.hom g := by
  subst h
  simp only [katoGBCCongr, eqToHom_refl]
  exact Category.id_comp _

theorem katoGBCCongr_snd {f g : X ⟶ Y} (h : f = g) (W : Y.Etale) :
    (katoGBCCongr h W).left ≫ pullback.snd W.hom f = pullback.snd W.hom g := by
  subst h
  simp only [katoGBCCongr, eqToHom_refl]
  exact Category.id_comp _

/-- On sections, `katoGTDirectImageCongr` is restriction along `katoGBCCongr`. -/
theorem katoGBC_directImageCongr_app {f g : X ⟶ Y} (h : f = g) (F : EtaleAb X) (W : Y.Etale) :
    ((katoGTDirectImageCongr h).hom.app F).hom.app (op W) =
      F.obj.map (katoGBCCongr h W).op := by
  subst h
  simp [katoGBCCongr, katoGTDirectImageCongr]

theorem katoGBC_directImageComp_hom_app {Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (F : EtaleAb X)
    (W : Z.Etale) :
    ((etaleDirectImageComp f g AddCommGrpCat.{0}).hom.app F).hom.app (op W) =
      F.obj.map ((etaleBaseChangeComp f g).hom.app W).op := rfl

theorem katoGBC_directImageComp_inv_app {Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (F : EtaleAb X)
    (W : Z.Etale) :
    ((etaleDirectImageComp f g AddCommGrpCat.{0}).inv.app F).hom.app (op W) =
      F.obj.map ((etaleBaseChangeComp f g).inv.app W).op := rfl

theorem katoGBC_lift_lift {A : Scheme.{0}} (a : A ⟶ Y) (f g : X ⟶ Y)
    (w : pullback.fst a f ≫ a = pullback.snd a f ≫ g)
    (w' : pullback.fst a g ≫ a = pullback.snd a g ≫ f) :
    pullback.lift (pullback.fst a f) (pullback.snd a f) w ≫
      pullback.lift (pullback.fst a g) (pullback.snd a g) w' = 𝟙 _ :=
  pullback.hom_ext (by simp) (by simp)

theorem katoGBC_congr_nat {A₁ A₂ : Scheme.{0}} (a₁ : A₁ ⟶ Y) (a₂ : A₂ ⟶ Y) (f g : X ⟶ Y)
    (l : A₁ ⟶ A₂)
    (w₁ : (pullback.fst a₁ f ≫ l) ≫ a₂ = pullback.snd a₁ f ≫ f)
    (w₂ : pullback.fst a₂ f ≫ a₂ = pullback.snd a₂ f ≫ g)
    (w₃ : pullback.fst a₁ f ≫ a₁ = pullback.snd a₁ f ≫ g)
    (w₄ : (pullback.fst a₁ g ≫ l) ≫ a₂ = pullback.snd a₁ g ≫ g) :
    pullback.lift (pullback.fst a₁ f ≫ l) (pullback.snd a₁ f) w₁ ≫
        pullback.lift (pullback.fst a₂ f) (pullback.snd a₂ f) w₂ =
      pullback.lift (pullback.fst a₁ f) (pullback.snd a₁ f) w₃ ≫
        pullback.lift (pullback.fst a₁ g ≫ l) (pullback.snd a₁ g) w₄ :=
  pullback.hom_ext (by simp) (by simp)

/-- For `f = g`, the canonical isomorphism `W ×_{Y,f} X ≅ W ×_{Y,g} X` of étale `X`-schemes
(no transport along the equality). -/
def katoGBCBCCongrApp {f g : X ⟶ Y} (h : f = g) (W : Y.Etale) :
    (etaleBaseChange f).obj W ≅ (etaleBaseChange g).obj W :=
  MorphismProperty.Over.isoMk
    { hom := pullback.lift (pullback.fst W.hom f) (pullback.snd W.hom f)
        (pullback.condition.trans (congrArg (pullback.snd W.hom f ≫ ·) h))
      inv := pullback.lift (pullback.fst W.hom g) (pullback.snd W.hom g)
        (pullback.condition.trans (congrArg (pullback.snd W.hom g ≫ ·) h.symm))
      hom_inv_id := katoGBC_lift_lift W.hom f g _ _
      inv_hom_id := katoGBC_lift_lift W.hom g f _ _ }
    (pullback.lift_snd _ _ _)

theorem katoGBCBCCongrApp_hom_fst {f g : X ⟶ Y} (h : f = g) (W : Y.Etale) :
    (katoGBCBCCongrApp h W).hom.left ≫ pullback.fst W.hom g = pullback.fst W.hom f :=
  pullback.lift_fst _ _ _

theorem katoGBCBCCongrApp_hom_snd {f g : X ⟶ Y} (h : f = g) (W : Y.Etale) :
    (katoGBCBCCongrApp h W).hom.left ≫ pullback.snd W.hom g = pullback.snd W.hom f :=
  pullback.lift_snd _ _ _

theorem katoGBCBCCongrApp_inv_fst {f g : X ⟶ Y} (h : f = g) (W : Y.Etale) :
    (katoGBCBCCongrApp h W).inv.left ≫ pullback.fst W.hom f = pullback.fst W.hom g :=
  pullback.lift_fst _ _ _

theorem katoGBCBCCongrApp_inv_snd {f g : X ⟶ Y} (h : f = g) (W : Y.Etale) :
    (katoGBCBCCongrApp h W).inv.left ≫ pullback.snd W.hom f = pullback.snd W.hom g :=
  pullback.lift_snd _ _ _

/-- For `f = g`, `etaleBaseChange f ≅ etaleBaseChange g`. -/
def katoGBCBCCongr {f g : X ⟶ Y} (h : f = g) : etaleBaseChange f ≅ etaleBaseChange g :=
  NatIso.ofComponents (katoGBCBCCongrApp h) (by
    intro W₁ W₂ a
    apply MorphismProperty.Over.Hom.ext
    exact katoGBC_congr_nat W₁.hom W₂.hom f g a.left _ _ _ _)

end Congr

section BCComp

theorem katoGBC_aux4 {A B C D E : Scheme.{0}} (m : A ⟶ B) (p1 : B ⟶ C) (p2 : B ⟶ D) (c : C ⟶ E)
    (d : D ⟶ E) (s : A ⟶ D) (hc : p1 ≫ c = p2 ≫ d) (hs : m ≫ p2 = s) : m ≫ p1 ≫ c = s ≫ d := by
  rw [hc, ← Category.assoc, hs]

variable {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (W : Z.Etale)

theorem katoGBC_bcComp_hom_fst_fst :
    ((etaleBaseChangeComp f g).hom.app W).left ≫ pullback.fst (pullback.snd W.hom g) f ≫
      pullback.fst W.hom g = pullback.fst W.hom (f ≫ g) :=
  MorphismProperty.Over.pullbackComp_left_fst_fst f g W

theorem katoGBC_bcComp_hom_snd :
    ((etaleBaseChangeComp f g).hom.app W).left ≫ pullback.snd (pullback.snd W.hom g) f =
      pullback.snd W.hom (f ≫ g) :=
  MorphismProperty.Over.w ((etaleBaseChangeComp f g).hom.app W)

theorem katoGBC_bcComp_hom_fst_snd :
    ((etaleBaseChangeComp f g).hom.app W).left ≫ pullback.fst (pullback.snd W.hom g) f ≫
      pullback.snd W.hom g = pullback.snd W.hom (f ≫ g) ≫ f :=
  katoGBC_aux4 _ _ _ _ _ _ pullback.condition (katoGBC_bcComp_hom_snd f g W)

theorem katoGBC_bcComp_inv_hom :
    ((etaleBaseChangeComp f g).inv.app W).left ≫ ((etaleBaseChangeComp f g).hom.app W).left =
      𝟙 _ := by
  have h := congrArg (fun k => k.left) ((etaleBaseChangeComp f g).inv_hom_id_app W)
  exact h

theorem katoGBC_bcComp_inv_fst :
    ((etaleBaseChangeComp f g).inv.app W).left ≫ pullback.fst W.hom (f ≫ g) =
      pullback.fst (pullback.snd W.hom g) f ≫ pullback.fst W.hom g := by
  rw [← katoGBC_bcComp_hom_fst_fst, ← Category.assoc, katoGBC_bcComp_inv_hom, Category.id_comp]
  rfl

theorem katoGBC_bcComp_inv_snd :
    ((etaleBaseChangeComp f g).inv.app W).left ≫ pullback.snd W.hom (f ≫ g) =
      pullback.snd (pullback.snd W.hom g) f :=
  MorphismProperty.Over.w ((etaleBaseChangeComp f g).inv.app W)

end BCComp

section Points

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {Y : Scheme.{0}}
  (e : Spec (.of K) ⟶ Y)

/-- The `W`-component `Spec Ω ⟶ W` of a `K`-point of `W ×_Y Spec K`. -/
def katoGBCFst {W : Y.Etale} (p : Fib K Ω ((etaleBaseChange e).obj W)) : Spec (.of Ω) ⟶ W.left :=
  p.left ≫ pullback.fst W.hom e

theorem katoGBCFst_snd {W : Y.Etale} (p : Fib K Ω ((etaleBaseChange e).obj W)) :
    p.left ≫ pullback.snd W.hom e = geomPt K Ω :=
  Over.w p

theorem katoGBCFst_cond {W : Y.Etale} (p : Fib K Ω ((etaleBaseChange e).obj W)) :
    katoGBCFst e p ≫ W.hom = geomPt K Ω ≫ e :=
  (Category.assoc _ _ _).trans ((congrArg (p.left ≫ ·) pullback.condition).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ e) (katoGBCFst_snd e p))))

/-- A `K`-point of `W ×_Y Spec K` is determined by its `W`-component. -/
theorem katoGBCFst_ext {W : Y.Etale} {p q : Fib K Ω ((etaleBaseChange e).obj W)}
    (h : katoGBCFst e p = katoGBCFst e q) : p = q :=
  Over.OverMorphism.ext (pullback.hom_ext h ((katoGBCFst_snd e p).trans (katoGBCFst_snd e q).symm))

theorem katoGBCFst_smul [IsSepClosed Ω] {W : Y.Etale} (σ : Ω ≃ₐ[K] Ω) (p : Fib K Ω ((etaleBaseChange e).obj W)) :
    katoGBCFst e ((galAction K Ω).smul σ p) = (galOver σ).left ≫ katoGBCFst e p :=
  Category.assoc _ _ _

theorem katoGBCFst_map [IsSepClosed Ω] {W W' : Y.Etale} (g : W ⟶ W') (p : Fib K Ω ((etaleBaseChange e).obj W)) :
    katoGBCFst e ((point K Ω).fiber.map ((etaleBaseChange e).map g) p) = katoGBCFst e p ≫ g.left :=
  (Category.assoc _ _ _).trans ((congrArg (p.left ≫ ·) (pullback.lift_fst _ _ _)).trans
    (Category.assoc _ _ _).symm)

theorem katoGBC_galOver_inv_mul (σ : Ω ≃ₐ[K] Ω) : (galOver σ⁻¹).left ≫ (galOver σ).left = 𝟙 _ := by
  have h := congrArg (fun k => k.left) (galOver_mul σ⁻¹ σ)
  rw [inv_mul_cancel, galOver_one] at h
  exact h.symm

theorem katoGBC_aux5 {S P3 P2 P1 P0 Q PQ Vl : Scheme.{0}} (L : S ⟶ P3) (c3 : P3 ⟶ P2)
    (c2 : P2 ⟶ P1) (c1 : P1 ⟶ P0) (f0 : P0 ⟶ Q) (fQ : Q ⟶ Vl) (f1 : P1 ⟶ Vl) (f2 : P2 ⟶ Vl)
    (f3 : P3 ⟶ PQ) (fPQ : PQ ⟶ Vl) (h1 : c1 ≫ f0 ≫ fQ = f1) (h2 : c2 ≫ f1 = f2)
    (h3 : c3 ≫ f2 = f3 ≫ fPQ) :
    (((L ≫ 𝟙 P3) ≫ ((c3 ≫ c2) ≫ c1)) ≫ f0) ≫ fQ = (L ≫ f3) ≫ fPQ := by
  simp only [Category.comp_id, Category.assoc, h1, h2, h3]

theorem katoGBC_aux6 {S P3 P2 P1 P0 Q Kn Un : Scheme.{0}} (L : S ⟶ P3) (c3 : P3 ⟶ P2)
    (c2 : P2 ⟶ P1) (c1 : P1 ⟶ P0) (f0 : P0 ⟶ Q) (sQ : Q ⟶ Un) (en : Kn ⟶ Un) (s1 : P1 ⟶ Kn)
    (s2 : P2 ⟶ Kn) (s3 : P3 ⟶ Kn) (g : S ⟶ Kn) (h1 : c1 ≫ f0 ≫ sQ = s1 ≫ en)
    (h2 : c2 ≫ s1 = s2) (h3 : c3 ≫ s2 = s3) (h4 : L ≫ s3 = g) :
    (((L ≫ 𝟙 P3) ≫ ((c3 ≫ c2) ≫ c1)) ≫ f0) ≫ sQ = g ≫ en := by
  simp only [Category.comp_id, Category.assoc, h1, reassoc_of% h2, reassoc_of% h3, reassoc_of% h4]

theorem katoGBC_aux7 {S P Vl : Scheme.{0}} (g₁ g₂ : S ⟶ S) (hg : g₁ ≫ g₂ = 𝟙 S) (A : S ⟶ P)
    (f : P ⟶ Vl) (b : S ⟶ Vl) (hA : A ≫ f = g₂ ≫ b) (G : Vl ⟶ P) (hG : G ≫ f = 𝟙 Vl) :
    (g₁ ≫ A) ≫ f = (b ≫ G) ≫ f := by
  rw [Category.assoc, hA, ← Category.assoc, hg, Category.id_comp, Category.assoc, hG,
    Category.comp_id]

theorem katoGBC_aux8 {S P Kn Un Vl : Scheme.{0}} (g₁ : S ⟶ S) (A : S ⟶ P) (sn : P ⟶ Un)
    (x : S ⟶ Kn) (en : Kn ⟶ Un) (act : Un ⟶ Un) (hA : A ≫ sn = x ≫ en)
    (hkey : g₁ ≫ x ≫ en = x ≫ en ≫ act) (b : S ⟶ Vl) (v : Vl ⟶ Un) (hb : b ≫ v = x ≫ en)
    (G : Vl ⟶ P) (hG : G ≫ sn = v ≫ act) :
    (g₁ ≫ A) ≫ sn = (b ≫ G) ≫ sn := by
  rw [Category.assoc, hA, hkey, Category.assoc, hG, reassoc_of% hb]

/-- Evaluation of morphisms of abelian étale sheaves at a section, as an additive map. -/
def katoGBCEvalAt {X : Scheme.{0}} {P Q : EtaleAb X} (V : X.Etale) (a : P.obj.obj (op V)) :
    (P ⟶ Q) →+ Q.obj.obj (op V) where
  toFun f := (f.hom.app (op V)).hom a
  map_zero' := rfl
  map_add' _ _ := rfl

theorem katoGBCEvalAt_apply {X : Scheme.{0}} {P Q : EtaleAb X} (V : X.Etale) (a : P.obj.obj (op V))
    (f : P ⟶ Q) : katoGBCEvalAt V a f = (f.hom.app (op V)).hom a := rfl

end Points

section Tower

variable (n M : ℕ) [NeZero M]

/-- `Gal(Ω/K_n)` has finite index in `Gal(Ω/ℚ)` (local instance). -/
local instance katoGBCFiniteIndex : (katoGBPhi n).range.FiniteIndex :=
  galCoind_range_finiteIndex (katoGBPhi n) (katoGBQ n) (katoGBQ_ker n)

/-- **Field level, concrete:** `ε_* ∘ E_{K_n}^{-1} ≅ E_ℚ^{-1} ∘ CoInd`, Frobenius reciprocity on
sections (`katoGBCCoindIsoField`). -/
def katoGBCCoindIso :
    (etaleSheafEquiv (Kn n) katoGTOmega).inverse ⋙ etaleDirectImage (katoGTEps n) AddCommGrpCat.{0} ≅
      katoGBCoind n (katoGBPhi_isOpenMap n) ⋙ (etaleSheafEquiv ℚ katoGTOmega).inverse :=
  katoGBCCoindIsoField (katoGBPhi n) (fun _ => rfl) (katoGBPhi_isOpenMap n)

/-- The composite `W ↦ W ×_U Spec ℚ ×_ℚ Spec K_n` is continuous (local instance). -/
local instance katoGBCComposite_isContinuous :
    Functor.IsContinuous (etaleBaseChange (katoGTEtaQ M) ⋙ etaleBaseChange (katoGTEps n))
      (katoTowU M).smallEtaleTopology (Spec (.of (Kn n))).smallEtaleTopology :=
  Functor.isContinuous_comp _ _ _ (Spec (.of ℚ)).smallEtaleTopology _

/-- The canonical isomorphism `(W ×_U U_n) ×_{U_n} Spec K_n ≅ (W ×_U Spec ℚ) ×_ℚ Spec K_n`,
natural in the étale `U`-scheme `W`. -/
def katoGBCSiteIso :
    etaleBaseChange (katoTowPiU n M) ⋙ etaleBaseChange (katoGTEtaN n M) ≅
      etaleBaseChange (katoGTEtaQ M) ⋙ etaleBaseChange (katoGTEps n) :=
  (etaleBaseChangeComp (katoGTEtaN n M) (katoTowPiU n M)).symm ≪≫
    katoGBCBCCongr (katoGT_comm n M) ≪≫ etaleBaseChangeComp (katoGTEps n) (katoGTEtaQ M)

/-- `π_* η_{n*} ≅ η_* ε_*`, restriction along `katoGBCSiteIso` (the same isomorphism as
`katoGTCompIso`, written without transport along `η_n ≫ π = ε ≫ η`). -/
def katoGBCCompIso :
    etaleDirectImage (katoGTEtaN n M) AddCommGrpCat.{0} ⋙
        etaleDirectImage (katoTowPiU n M) AddCommGrpCat.{0} ≅
      etaleDirectImage (katoGTEps n) AddCommGrpCat.{0} ⋙
        etaleDirectImage (katoGTEtaQ M) AddCommGrpCat.{0} :=
  Functor.sheafPushforwardContinuousComp' (katoGBCSiteIso n M) AddCommGrpCat.{0} _ _ _ ≪≫
    (Functor.sheafPushforwardContinuousComp' (Iso.refl _) AddCommGrpCat.{0} _ _ _).symm

/-- `π_{n*} (η_{n*} Ñ) ≅ η_* (CoInd N)~`, built as `katoGBPushforwardIso` with the concrete
isomorphisms `katoGBCCompIso` and `katoGBCCoindIso`. -/
def katoGBCPushforwardIso :
    galoisSheaf (katoGTEtaN n M) katoGTOmega ⋙ etaleDirectImage (katoTowPiU n M) AddCommGrpCat.{0} ≅
      katoGBCoind n (katoGBPhi_isOpenMap n) ⋙ galoisSheaf (katoGTEtaQ M) katoGTOmega :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (etaleSheafEquiv (Kn n) katoGTOmega).inverse (katoGBCCompIso n M) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (katoGBCCoindIso n)
      (etaleDirectImage (katoGTEtaQ M) AddCommGrpCat.{0}) ≪≫
    Functor.associator _ _ _

/-- `π_{n*} π_n^{-1} ∘ galoisSheaf_ℚ ≅ galoisSheaf_ℚ ∘ CoInd ∘ Res`, as `katoGBInducedCoindIso`
with `katoGBCPushforwardIso`. -/
def katoGBCInducedCoindIso :
    galoisSheaf (katoGTEtaQ M) katoGTOmega ⋙
        etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0} ⋙
          etaleDirectImage (katoTowPiU n M) AddCommGrpCat.{0} ≅
      (katoGBRes n ⋙ katoGBCoind n (katoGBPhi_isOpenMap n)) ⋙
        galoisSheaf (katoGTEtaQ M) katoGTOmega :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (katoGBPullbackIso n M) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (katoGBCPushforwardIso n M) ≪≫
    (Functor.associator _ _ _).symm

/-- **The induced sheaf on the tower, concrete version**: `π_{n*} π_n^{-1} (galoisSheaf_ℚ M) ≅
galoisSheaf_ℚ (M ⊗ ℤ[G_n])`, built exactly as `katoGBInducedIsoTower` but with the concrete
field-level isomorphism `katoGBCCoindIso` in place of `katoGBCoindIso`. -/
def katoGBCInducedIsoTower :
    galoisSheaf (katoGTEtaQ M) katoGTOmega ⋙
        etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0} ⋙
          etaleDirectImage (katoTowPiU n M) AddCommGrpCat.{0} ≅
      galCoindTensor (katoGBQ n) (katoGBQ_continuous n) ⋙
        galoisSheaf (katoGTEtaQ M) katoGTOmega :=
  katoGBCInducedCoindIso n M ≪≫
    Functor.isoWhiskerRight (galCoindResIso (katoGBPhi n) (katoGBQ n) (katoGBQ_surjective n)
      (katoGBQ_ker n) (katoGBQ_continuous n) (katoGBPhi_continuous n) (katoGBPhi_isOpenMap n)) _

/-- Evaluation at `x ∈ G_n`, `Res (M ⊗ ℤ[G_n]) ⟶ Res M`, `f ↦ f x`: it is
`Gal(Ω/K_n)`-equivariant since `q` kills `Gal(Ω/K_n)`. -/
def katoGBCEval (x : katoTowG n) (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (katoGBRes n).obj ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N) ⟶
      (katoGBRes n).obj N :=
  ObjectProperty.homMk
    { hom := AddCommGrpCat.ofHom (Pi.evalAddMonoidHom (fun _ : katoTowG n => N.obj.V) x)
      comm := fun τ => by
        ext f
        change (N.obj.ρ (katoGBPhi n τ)).asHom.hom (f (x * katoGBQ n (katoGBPhi n τ))) =
          (N.obj.ρ (katoGBPhi n τ)).asHom.hom (f x)
        rw [galCoind_q_phi (katoGBPhi n) (katoGBQ n) (katoGBQ_ker n) τ, mul_one] }

theorem katoGBCEval_apply (x : katoTowG n) (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega))
    (f : katoTowG n → N.obj.V) : (katoGBCEval n x N).hom.hom.hom f = f x := rfl

/-- On sections, `katoGTCompIso` is restriction along the canonical map
`W ×_U Spec ℚ ×_ℚ Spec K_n ⟶ W ×_U Spec K_n ⟶ (W ×_U U_n) ×_{U_n} Spec K_n`. -/
theorem katoGBC_compIso_app (F : EtaleAb (Spec (.of (Kn n)))) (W : (katoTowU M).Etale) :
    ((katoGTCompIso n M).hom.app F).hom.app (op W) =
      F.obj.map ((etaleBaseChangeComp (katoGTEtaN n M) (katoTowPiU n M)).hom.app W).op ≫
        F.obj.map (katoGBCCongr (katoGT_comm n M) W).op ≫
          F.obj.map ((etaleBaseChangeComp (katoGTEps n) (katoGTEtaQ M)).inv.app W).op := by
  simp only [katoGTCompIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    ObjectProperty.FullSubcategory.comp_hom, katoGBC_directImageCongr_app]
  rw [katoGBC_directImageComp_hom_app, katoGBC_directImageComp_inv_app]
  rfl


theorem katoGBC_aux2 {S P Vl Un U Q Kn : Scheme.{0}} (a : S ⟶ P) (f1 : P ⟶ Vl) (f2 : P ⟶ Kn)
    (v : Vl ⟶ Un) (en : Kn ⟶ Un) (pi : Un ⟶ U) (eps : Kn ⟶ Q) (eq : Q ⟶ U) (gK : S ⟶ Kn)
    (gQ : S ⟶ Q) (hc : f1 ≫ v = f2 ≫ en) (comm : en ≫ pi = eps ≫ eq) (h : a ≫ f2 = gK)
    (hg : gK ≫ eps = gQ) : (a ≫ f1) ≫ v ≫ pi = gQ ≫ eq := by
  rw [Category.assoc, reassoc_of% hc, comm, ← Category.assoc, ← Category.assoc, h, hg]

theorem katoGBC_aux3 {S P Kn Q : Scheme.{0}} (a : S ⟶ P) (f2 : P ⟶ Kn) (eps : Kn ⟶ Q)
    (gK : S ⟶ Kn) (gQ : S ⟶ Q) (h : a ≫ f2 = gK) (hg : gK ≫ eps = gQ) :
    a ≫ f2 ≫ eps = gQ := by
  rw [← Category.assoc, h, hg]

theorem katoGBC_aux1 {S P Q R : Scheme.{0}} (a : S ⟶ P) (e : P ⟶ Q) (f1 : Q ⟶ R) (f2 : P ⟶ R)
    (he : e ≫ f1 = f2) : ((a ≫ 𝟙 P) ≫ e) ≫ f1 = a ≫ f2 := by
  rw [Category.comp_id, Category.assoc, he]

theorem katoGBCPt_cond (V : (katoTowUn n M).Etale)
    (t : Fib (Kn n) katoGTOmega ((etaleBaseChange (katoGTEtaN n M)).obj V)) :
    (t.left ≫ pullback.fst V.hom (katoGTEtaN n M)) ≫ V.hom ≫ katoTowPiU n M =
      geomPt ℚ katoGTOmega ≫ katoGTEtaQ M :=
  katoGBC_aux2 _ _ _ _ _ _ _ _ _ _ pullback.condition (katoGT_comm n M) (Over.w t)
    (etaleFR_geomPt_comp _ _ _)

/-- The `ℚ`-point `(v, x̄)` of `V ×_U Spec ℚ` underlying a `K_n`-point `t = (v, x̄_n)` of
`V ×_{U_n} Spec K_n`. -/
def katoGBCPt (V : (katoTowUn n M).Etale)
    (t : Fib (Kn n) katoGTOmega ((etaleBaseChange (katoGTEtaN n M)).obj V)) :
    Fib ℚ katoGTOmega ((etaleBaseChange (katoGTEtaQ M)).obj
      ((etalePostcompose (katoTowPiU n M)).obj V)) :=
  Over.homMk (pullback.lift (t.left ≫ pullback.fst V.hom (katoGTEtaN n M)) (geomPt ℚ katoGTOmega)
    (katoGBCPt_cond n M V t)) (pullback.lift_snd _ _ _)

theorem katoGBCPullbackIso_apply (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega))
    (V : (katoTowUn n M).Etale)
    (φ : (((galoisSheaf (katoGTEtaQ M) katoGTOmega) ⋙
      etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).obj N).obj.obj (op V))
    (t : Fib (Kn n) katoGTOmega ((etaleBaseChange (katoGTEtaN n M)).obj V)) :
    ((((((katoGBPullbackIso n M).hom.app N).hom.app (op V)).hom φ) :
      (galAction (Kn n) katoGTOmega).equivariantMaps ((katoGBRes n).obj N).obj _).1 t) =
      (φ : (galAction ℚ katoGTOmega).equivariantMaps N.obj _).1 (katoGBCPt n M V t) := by
  refine congrArg (φ : (galAction ℚ katoGTOmega).equivariantMaps N.obj _).1 ?_
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact (katoGBC_aux1 _ _ _ _ (IsPullback.isoPullback_hom_fst _)).trans (pullback.lift_fst _ _ _).symm
  · exact (katoGBC_aux1 _ _ _ _ (IsPullback.isoPullback_hom_snd _)).trans
      ((katoGBC_aux3 _ _ _ _ _ (Over.w t) (etaleFR_geomPt_comp _ _ _)).trans (pullback.lift_snd _ _ _).symm)


/-- On sections over `V'`, `katoGBCInducedIsoTower` is the composite of the pullback
isomorphism over `V' ×_U U_n`, `katoGBCCompIso`, Frobenius reciprocity and untwisting. -/
theorem katoGBCInducedIsoTower_apply_chain (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega))
    (V' : (katoTowU M).Etale)
    (s : ((galoisSheaf (katoGTEtaQ M) katoGTOmega ⋙
        etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0} ⋙
          etaleDirectImage (katoTowPiU n M) AddCommGrpCat.{0}).obj N).obj.obj (op V'))
    (p : Fib ℚ katoGTOmega ((etaleBaseChange (katoGTEtaQ M)).obj V')) (x : katoTowG n) :
    (((((katoGBCInducedIsoTower n M).hom.app N).hom.app (op V')).hom s :
      (galAction ℚ katoGTOmega).equivariantMaps
        ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N).obj _).1 p) x =
      (N.obj.ρ (Function.surjInv (katoGBQ_surjective n) x)⁻¹).asHom.hom
        ((((((katoGBCCoindIso n).hom.app ((katoGBRes n).obj N)).hom.app
          (op ((etaleBaseChange (katoGTEtaQ M)).obj V'))).hom
          ((((katoGBCCompIso n M).hom.app ((etaleSheafEquiv (Kn n) katoGTOmega).inverse.obj
            ((katoGBRes n).obj N))).hom.app (op V')).hom
            ((((katoGBPullbackIso n M).hom.app N).hom.app
              (op ((etaleBaseChange (katoTowPiU n M)).obj V'))).hom s)) :
          (galAction ℚ katoGTOmega).equivariantMaps
            (galCoindObj (katoGBPhi n) ((katoGBRes n).obj N).obj) _).1 p).1
          (Function.surjInv (katoGBQ_surjective n) x)) :=
  rfl

/-- The `ℚ`-point of `(V' ×_U U_n) ×_U Spec ℚ` at which `katoGBCInducedIsoTower` evaluates a
section over `V'` at the `ℚ`-point `p` of `V' ×_U Spec ℚ` and at `σ ∈ Gal(Ω/ℚ)`: the image of
`(σ • p, x̄_n)` under `(V' ×_U Spec ℚ) ×_ℚ Spec K_n ≅ (V' ×_U U_n) ×_{U_n} Spec K_n`, viewed
over `ℚ`. -/
def katoGBCIndPt (V' : (katoTowU M).Etale)
    (p : Fib ℚ katoGTOmega ((etaleBaseChange (katoGTEtaQ M)).obj V'))
    (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) :
    Fib ℚ katoGTOmega ((etaleBaseChange (katoGTEtaQ M)).obj ((etalePostcompose (katoTowPiU n M)).obj
      ((etaleBaseChange (katoTowPiU n M)).obj V'))) :=
  katoGBCPt n M ((etaleBaseChange (katoTowPiU n M)).obj V')
    ((point (Kn n) katoGTOmega).fiber.map ((katoGBCSiteIso n M).inv.app V')
      ((point (Kn n) katoGTOmega).fiber.map ((Iso.refl (etaleBaseChange (katoGTEtaQ M) ⋙
          etaleBaseChange (katoGTEps n))).hom.app V')
        (katoGBCLift ((etaleBaseChange (katoGTEtaQ M)).obj V') ((galAction ℚ katoGTOmega).smul σ p))))

/-- **Section formula for `katoGBCInducedIsoTower`.** For a section `s` of
`π_* π^{-1} (galoisSheaf M)` over `V'`, a `ℚ`-point `p` of `V' ×_U Spec ℚ` and `x ∈ G_n`,
`(katoGBCInducedIsoTower s)(p)(x) = σ_x⁻¹ • s(katoGBCIndPt p σ_x)` with `σ_x = surjInv x`. -/
theorem katoGBCInducedIsoTower_apply (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega))
    (V' : (katoTowU M).Etale)
    (s : ((galoisSheaf (katoGTEtaQ M) katoGTOmega ⋙
        etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0} ⋙
          etaleDirectImage (katoTowPiU n M) AddCommGrpCat.{0}).obj N).obj.obj (op V'))
    (p : Fib ℚ katoGTOmega ((etaleBaseChange (katoGTEtaQ M)).obj V')) (x : katoTowG n) :
    (((((katoGBCInducedIsoTower n M).hom.app N).hom.app (op V')).hom s :
      (galAction ℚ katoGTOmega).equivariantMaps
        ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N).obj _).1 p) x =
      (N.obj.ρ (Function.surjInv (katoGBQ_surjective n) x)⁻¹).asHom.hom
        ((s : (galAction ℚ katoGTOmega).equivariantMaps N.obj _).1
          (katoGBCIndPt n M V' p (Function.surjInv (katoGBQ_surjective n) x))) :=
  (katoGBCInducedIsoTower_apply_chain n M N V' s p x).trans (congrArg _
    (katoGBCPullbackIso_apply n M N ((etaleBaseChange (katoTowPiU n M)).obj V') s _))

/-- The geometric generic point of `U_n` is moved by `σ⁻¹ ∈ Gal(Ω/ℚ)` as by the action of
`q σ ∈ G_n` on `U_n`: `Spec(σ⁻¹) ≫ x̄_n ≫ η_n = x̄_n ≫ η_n ≫ act (q σ)` (ring level:
`σ⁻¹ ∘ ι = ι ∘ (q σ)⁻¹` on `K_n`). -/
theorem katoGBC_key (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) :
    (galOver σ⁻¹).left ≫ geomPt (Kn n) katoGTOmega ≫ katoGTEtaN n M =
      geomPt (Kn n) katoGTOmega ≫ katoGTEtaN n M ≫ katoTowActFull n M (katoGBQ n σ) := by
  rw [galOver_left, katoGTEtaN, k16GenericPoint, katoTowActFull, katoTowActOf]
  unfold geomPt
  rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply IsLocalization.ringHom_ext (Submonoid.powers ((2 : NumberField.RingOfIntegers (Kn n)) *
    (M : NumberField.RingOfIntegers (Kn n))))
  ext y
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
    katoTowLocAut_algebraMap, IsLocalization.Away.lift, IsLocalization.lift_eq]
  rw [← map_inv]
  exact ((σ⁻¹).restrictNormal_commutes (Kn n) (y : Kn n)).symm

theorem katoGBCPt_fst (V : (katoTowUn n M).Etale)
    (t : Fib (Kn n) katoGTOmega ((etaleBaseChange (katoGTEtaN n M)).obj V)) :
    katoGBCFst (katoGTEtaQ M) (katoGBCPt n M V t) = katoGBCFst (katoGTEtaN n M) t :=
  pullback.lift_fst _ _ _

theorem katoGBCIndPt_left (V' : (katoTowU M).Etale)
    (p : Fib ℚ katoGTOmega ((etaleBaseChange (katoGTEtaQ M)).obj V'))
    (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) :
    katoGBCFst (katoGTEtaQ M) (katoGBCIndPt n M V' p σ) =
      (((katoGBCLift (K' := Kn n) ((etaleBaseChange (katoGTEtaQ M)).obj V')
          ((galAction ℚ katoGTOmega).smul σ p)).left ≫ 𝟙 _) ≫
        ((((etaleBaseChangeComp (katoGTEps n) (katoGTEtaQ M)).inv.app V').left ≫
          ((katoGBCBCCongr (katoGT_comm n M)).inv.app V').left) ≫
            ((etaleBaseChangeComp (katoGTEtaN n M) (katoTowPiU n M)).hom.app V').left)) ≫
        pullback.fst (pullback.snd V'.hom (katoTowPiU n M)) (katoGTEtaN n M) :=
  (katoGBCPt_fst n M _ _).trans rfl

theorem katoGBCIndPt_fst (V' : (katoTowU M).Etale)
    (p : Fib ℚ katoGTOmega ((etaleBaseChange (katoGTEtaQ M)).obj V'))
    (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) :
    katoGBCFst (katoGTEtaQ M) (katoGBCIndPt n M V' p σ) ≫ pullback.fst V'.hom (katoTowPiU n M) =
      (galOver σ).left ≫ katoGBCFst (katoGTEtaQ M) p := by
  rw [katoGBCIndPt_left]
  exact (katoGBC_aux5 _ _ _ _ _ _ _ _ _ _
    (katoGBC_bcComp_hom_fst_fst (katoGTEtaN n M) (katoTowPiU n M) V')
    (katoGBCBCCongrApp_inv_fst (katoGT_comm n M) V')
    (katoGBC_bcComp_inv_fst (katoGTEps n) (katoGTEtaQ M) V')).trans
    ((congrArg (· ≫ pullback.fst V'.hom (katoGTEtaQ M)) (pullback.lift_fst _ _ _)).trans
      (katoGBCFst_smul _ σ p))

theorem katoGBCIndPt_snd (V' : (katoTowU M).Etale)
    (p : Fib ℚ katoGTOmega ((etaleBaseChange (katoGTEtaQ M)).obj V'))
    (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) :
    katoGBCFst (katoGTEtaQ M) (katoGBCIndPt n M V' p σ) ≫ pullback.snd V'.hom (katoTowPiU n M) =
      geomPt (Kn n) katoGTOmega ≫ katoGTEtaN n M := by
  rw [katoGBCIndPt_left]
  exact katoGBC_aux6 _ _ _ _ _ _ _ _ _ _ _
    (katoGBC_bcComp_hom_fst_snd (katoGTEtaN n M) (katoTowPiU n M) V')
    (katoGBCBCCongrApp_inv_snd (katoGT_comm n M) V')
    (katoGBC_bcComp_inv_snd (katoGTEps n) (katoGTEtaQ M) V') (pullback.lift_snd _ _ _)

/-- **The point identity behind the decomposition compatibility.** For a `K_n`-point `t` of
`V ×_{U_n} Spec K_n` with underlying `ℚ`-point `t̄ = katoGBCPt t` of `V ×_U Spec ℚ`, and
`σ ∈ Gal(Ω/ℚ)`: `σ⁻¹ • katoGBCIndPt t̄ σ` is the image of `t̄` under the graph map
`v ↦ (v, act (q σ) v)` of the Galois cover. -/
theorem katoGBC_point (V : (katoTowUn n M).Etale)
    (t : Fib (Kn n) katoGTOmega ((etaleBaseChange (katoGTEtaN n M)).obj V))
    (σ : katoGTOmega ≃ₐ[ℚ] katoGTOmega) :
    (galAction ℚ katoGTOmega).smul σ⁻¹
        (katoGBCIndPt n M ((etalePostcompose (katoTowPiU n M)).obj V) (katoGBCPt n M V t) σ) =
      (point ℚ katoGTOmega).fiber.map ((etaleBaseChange (katoGTEtaQ M)).map
        ((etaleGalGraph (katoTowCoverFull n M) (katoGBQ n σ)).app V)) (katoGBCPt n M V t) := by
  apply katoGBCFst_ext (katoGTEtaQ M)
  rw [katoGBCFst_smul, katoGBCFst_map]
  apply pullback.hom_ext
  · exact katoGBC_aux7 _ _ (katoGBC_galOver_inv_mul σ) _ _ _ (katoGBCIndPt_fst n M _ _ σ) _
      (etaleGalGraphLeft_fst _ _ _)
  · have hb : katoGBCFst (katoGTEtaQ M) (katoGBCPt n M V t) ≫ V.hom =
        geomPt (Kn n) katoGTOmega ≫ katoGTEtaN n M := by
      rw [katoGBCPt_fst]
      exact katoGBCFst_cond _ t
    exact katoGBC_aux8 _ _ _ _ _ _ (katoGBCIndPt_snd n M _ _ σ) (katoGBC_key n M σ) _ _ hb _
      (etaleGalGraphLeft_snd _ _ _)

/-- **(c), componentwise: compatibility with the decomposition.** After `π_n^{-1}` and the
pullback isomorphism `π_n^{-1} galoisSheaf_ℚ ≅ galoisSheaf_{K_n} ∘ Res`, the evaluation at
`x ∈ G_n` of `katoGBCInducedIsoTower` is the `x`-th component `etaleGalComponent x` of the
decomposition of the Galois cover `U_n ⟶ U` (restriction along the graph
`v ↦ (v, act x v)`), with no permutation or inversion of the index. -/
theorem katoGBC_component (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) (x : katoTowG n) :
    (etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).map
        ((katoGBCInducedIsoTower n M).hom.app N) ≫
      (katoGBPullbackIso n M).hom.app ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N) ≫
        (galoisSheaf (katoGTEtaN n M) katoGTOmega).map (katoGBCEval n x N) =
    etaleGalComponent (katoTowCoverFull n M) x ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N) ≫
      (katoGBPullbackIso n M).hom.app N := by
  ext1
  refine NatTrans.ext (funext fun V => ?_)
  induction V with | op V => ?_
  ext s
  apply Subtype.ext
  funext t
  refine (congrFun (katoGBCPullbackIso_apply n M
    ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N) V
      ((((etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).map
        ((katoGBCInducedIsoTower n M).hom.app N)).hom.app (op V)).hom s) t) x).trans ?_
  refine (katoGBCInducedIsoTower_apply n M N _ s (katoGBCPt n M V t) x).trans ?_
  refine Eq.trans ?_ (katoGBCPullbackIso_apply n M N V
    (((etaleGalComponent (katoTowCoverFull n M) x
      ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)).hom.app (op V)).hom s) t).symm
  refine ((s : (galAction ℚ katoGTOmega).equivariantMaps N.obj _).2 _ _).symm.trans ?_
  exact congrArg (s : (galAction ℚ katoGTOmega).equivariantMaps N.obj _).1
    ((katoGBC_point n M V t _).trans (congrArg (fun γ => (point ℚ katoGTOmega).fiber.map
      ((etaleBaseChange (katoGTEtaQ M)).map ((etaleGalGraph (katoTowCoverFull n M) γ).app V))
        (katoGBCPt n M V t)) (Function.surjInv_eq (katoGBQ_surjective n) x)))

/-- The evaluation maps `galoisSheaf_{K_n}(Res (M ⊗ ℤ[G_n])) ⟶ ⨁_{x ∈ G_n}
galoisSheaf_{K_n}(Res M)`, `x`-th component `galoisSheaf_{K_n}(f ↦ f x)`. -/
def katoGBCEvalLift (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (galoisSheaf (katoGTEtaN n M) katoGTOmega).obj
        ((katoGBRes n).obj ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N)) ⟶
      ⨁ fun _ : katoTowG n =>
        (galoisSheaf (katoGTEtaN n M) katoGTOmega).obj ((katoGBRes n).obj N) :=
  biproduct.lift fun x => (galoisSheaf (katoGTEtaN n M) katoGTOmega).map (katoGBCEval n x N)

/-- **(c), biproduct form.** Under `π_n^{-1}`, `katoGBCInducedIsoTower` followed by the pullback
isomorphism and the evaluation maps is the decomposition `etaleGalDecompApp` of the Galois cover
`U_n ⟶ U` followed by the pullback isomorphisms on each summand; the summand `x` corresponds
to the graph of `x` (identity on the index). -/
theorem katoGBC_decomp (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).map
        ((katoGBCInducedIsoTower n M).hom.app N) ≫
      (katoGBPullbackIso n M).hom.app ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N) ≫
        katoGBCEvalLift n M N =
    (etaleGalDecompApp (katoTowCoverFull n M) ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)).hom ≫
      biproduct.map fun _ => (katoGBPullbackIso n M).hom.app N := by
  apply biproduct.hom_ext
  intro x
  have h1 : (biproduct.map fun _ : katoTowG n => (katoGBPullbackIso n M).hom.app N) ≫
      biproduct.π (fun _ : katoTowG n =>
        (galoisSheaf (katoGTEtaN n M) katoGTOmega).obj ((katoGBRes n).obj N)) x =
      biproduct.π (fun _ : katoTowG n => (etaleOrdinaryRestriction (katoTowPiU n M)
        AddCommGrpCat.{0}).obj ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)) x ≫
        (katoGBPullbackIso n M).hom.app N :=
    biproduct.map_π _ _
  have h2 := etaleGalDecompApp_hom_π (katoTowCoverFull n M) x
    ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)
  have h3 : katoGBCEvalLift n M N ≫ biproduct.π (fun _ : katoTowG n =>
      (galoisSheaf (katoGTEtaN n M) katoGTOmega).obj ((katoGBRes n).obj N)) x =
      (galoisSheaf (katoGTEtaN n M) katoGTOmega).map (katoGBCEval n x N) :=
    biproduct.lift_π _ _
  rw [Category.assoc, Category.assoc, h3, Category.assoc]
  erw [h1]
  exact (katoGBC_component n M N x).trans
    ((congrArg (· ≫ (katoGBPullbackIso n M).hom.app N) h2.symm).trans (Category.assoc _ _ _))

/-- The evaluation maps form an isomorphism (a consequence of `katoGBC_decomp`). -/
theorem katoGBCEvalLift_isIso (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    IsIso (katoGBCEvalLift n M N) := by
  have h := katoGBC_decomp n M N
  rw [← Category.assoc] at h
  have : IsIso (((etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).map
      ((katoGBCInducedIsoTower n M).hom.app N) ≫ (katoGBPullbackIso n M).hom.app
        ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N)) ≫ katoGBCEvalLift n M N) := by
    rw [h]
    exact IsIso.comp_isIso' inferInstance
      (biproduct.mapIso fun _ : katoTowG n => (katoGBPullbackIso n M).app N).isIso_hom
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ (katoGBCEvalLift n M N) _ this

/-- **(c), isomorphism form.** The composite
`π^{-1}π_*π^{-1} galoisSheaf M ≅ π^{-1} galoisSheaf (M ⊗ ℤ[G_n]) ≅
galoisSheaf_{K_n}(Res (M ⊗ ℤ[G_n])) ≅ ⨁_{G_n} galoisSheaf_{K_n}(Res M) ≅
⨁_{G_n} π^{-1} galoisSheaf M`. -/
def katoGBCDecompIso (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).obj
        ((etaleDirectImage (katoTowPiU n M) AddCommGrpCat.{0}).obj
          ((etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).obj
            ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N))) ≅
      ⨁ fun _ : katoTowG n => (etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).obj
        ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N) :=
  (etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).mapIso
      ((katoGBCInducedIsoTower n M).app N) ≪≫
    (katoGBPullbackIso n M).app ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N) ≪≫
    @asIso _ _ _ _ (katoGBCEvalLift n M N) (katoGBCEvalLift_isIso n M N) ≪≫
    biproduct.mapIso fun _ => ((katoGBPullbackIso n M).app N).symm

/-- **(c).** The composite isomorphism `katoGBCDecompIso` is the decomposition
`etaleGalDecompApp` of the Galois cover `U_n ⟶ U`, with summand `x` matching the graph of `x`
(no permutation or inversion of the index). -/
theorem katoGBCDecompIso_eq (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    katoGBCDecompIso n M N =
      etaleGalDecompApp (katoTowCoverFull n M) ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N) := by
  ext1
  have h := katoGBC_decomp n M N
  simp only [katoGBCDecompIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, asIso_hom,
    biproduct.mapIso_hom, Iso.symm_hom]
  rw [← Category.assoc, ← Category.assoc, Category.assoc _ _ (katoGBCEvalLift n M N), h,
    Category.assoc]
  have e : (biproduct.map fun _ : katoTowG n => (katoGBPullbackIso n M).hom.app N) ≫
      (biproduct.map fun _ : katoTowG n => ((katoGBPullbackIso n M).app N).inv) = 𝟙 _ := by
    apply biproduct.hom_ext
    intro y
    simp
  erw [e]
  exact Category.comp_id _

/-- `galoisSheaf_{K_n}` of the restricted augmentation `f ↦ ∑ x, f x` is the sum of the
`galoisSheaf_{K_n}` of the evaluations. -/
theorem katoGBC_sum_eq (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (galoisSheaf (katoGTEtaN n M) katoGTOmega).map
        ((katoGBRes n).map ((galCoindSum (katoGBQ n) (katoGBQ_continuous n)).app N)) =
      ∑ x, (galoisSheaf (katoGTEtaN n M) katoGTOmega).map (katoGBCEval n x N) := by
  ext1
  refine NatTrans.ext (funext fun V => ?_)
  induction V with | op V => ?_
  ext a
  refine Eq.trans ?_ (map_sum (katoGBCEvalAt V a)
    (fun x => (galoisSheaf (katoGTEtaN n M) katoGTOmega).map (katoGBCEval n x N)) Finset.univ).symm
  apply Subtype.ext
  funext t
  refine (finsum_eq_sum_of_fintype _).trans ?_
  erw [AddSubgroup.val_finsetSum, Finset.sum_apply]
  rfl

/-- **(a) Trace.** The trace `π_* π^{-1} ⟶ 𝟭` of the Galois cover `U_n ⟶ U`, at
`galoisSheaf M`, is `galoisSheaf` of the augmentation `M ⊗ ℤ[G_n] ⟶ M`, `f ↦ ∑ x, f x`,
under `katoGBCInducedIsoTower`. -/
theorem katoGBC_trace (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (etaleGU_trace (katoTowCoverFull n M)).app ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N) =
      (katoGBCInducedIsoTower n M).hom.app N ≫ (galoisSheaf (katoGTEtaQ M) katoGTOmega).map
        ((galCoindSum (katoGBQ n) (katoGBQ_continuous n)).app N) := by
  apply etaleGal_restriction_faithful (katoTowPiU n M)
  have h := etaleGU_trace_augmentation (katoTowCoverFull n M)
    ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)
  rw [biproduct.desc_eq, Preadditive.comp_sum] at h
  have nat : (etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).map
        ((galoisSheaf (katoGTEtaQ M) katoGTOmega).map
          ((galCoindSum (katoGBQ n) (katoGBQ_continuous n)).app N)) ≫
        (katoGBPullbackIso n M).hom.app N =
      (katoGBPullbackIso n M).hom.app ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N) ≫
        (galoisSheaf (katoGTEtaN n M) katoGTOmega).map
          ((katoGBRes n).map ((galCoindSum (katoGBQ n) (katoGBQ_continuous n)).app N)) :=
    (katoGBPullbackIso n M).hom.naturality _
  rw [← h, Functor.map_comp, ← cancel_mono ((katoGBPullbackIso n M).hom.app N),
    Preadditive.sum_comp, Category.assoc, nat, katoGBC_sum_eq, Preadditive.comp_sum,
    Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact (congrArg (· ≫ (katoGBPullbackIso n M).hom.app N)
    ((congrArg ((etaleGalDecompApp (katoTowCoverFull n M)
      ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)).hom ≫ ·) (Category.comp_id _)).trans
        (etaleGalDecompApp_hom_π _ x _))).trans (katoGBC_component n M N x).symm

/-- Maps into `galoisSheaf_{K_n}(Res (M ⊗ ℤ[G_n]))` are determined by their composites with the
evaluations at all `x ∈ G_n`. -/
theorem katoGBC_ev_ext (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega))
    {Z : EtaleAb (katoTowUn n M)}
    (f g : Z ⟶ (galoisSheaf (katoGTEtaN n M) katoGTOmega).obj
      ((katoGBRes n).obj ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N)))
    (h : ∀ x, f ≫ (galoisSheaf (katoGTEtaN n M) katoGTOmega).map (katoGBCEval n x N) =
      g ≫ (galoisSheaf (katoGTEtaN n M) katoGTOmega).map (katoGBCEval n x N)) : f = g := by
  have := katoGBCEvalLift_isIso n M N
  rw [← cancel_mono (katoGBCEvalLift n M N)]
  apply biproduct.hom_ext
  intro x
  have h3 : katoGBCEvalLift n M N ≫ biproduct.π (fun _ : katoTowG n =>
      (galoisSheaf (katoGTEtaN n M) katoGTOmega).obj ((katoGBRes n).obj N)) x =
      (galoisSheaf (katoGTEtaN n M) katoGTOmega).map (katoGBCEval n x N) :=
    biproduct.lift_π _ _
  rw [Category.assoc, Category.assoc, h3]
  exact h x

/-- Evaluation at `x` after translation by `δ` is evaluation at `δ * x`. -/
theorem katoGBCEval_translate (δ x : katoTowG n) (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (katoGBRes n).map ((galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) δ).app N) ≫
      katoGBCEval n x N = katoGBCEval n (δ * x) N := by
  ext f
  rfl

/-- **(b) Action.** The action `etaleGalSheafAct δ` of `δ ∈ G_n` on `π_* π^{-1} galoisSheaf M`
(restriction along `1 ×_U act δ`) corresponds under `katoGBCInducedIsoTower` to `galoisSheaf` of
the translation `f ↦ (x ↦ f (δ * x))` by the same `δ` (not `δ⁻¹`). -/
theorem katoGBC_action (δ : katoTowG n) (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    etaleGalSheafAct (katoTowCoverFull n M) δ ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N) ≫
        (katoGBCInducedIsoTower n M).hom.app N =
      (katoGBCInducedIsoTower n M).hom.app N ≫ (galoisSheaf (katoGTEtaQ M) katoGTOmega).map
        ((galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) δ).app N) := by
  apply etaleGal_restriction_faithful (katoTowPiU n M)
  have nat : (etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).map
        ((galoisSheaf (katoGTEtaQ M) katoGTOmega).map
          ((galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) δ).app N)) ≫
        (katoGBPullbackIso n M).hom.app ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N) =
      (katoGBPullbackIso n M).hom.app ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N) ≫
        (galoisSheaf (katoGTEtaN n M) katoGTOmega).map ((katoGBRes n).map
          ((galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) δ).app N)) :=
    (katoGBPullbackIso n M).hom.naturality _
  rw [Functor.map_comp, Functor.map_comp,
    ← cancel_mono ((katoGBPullbackIso n M).hom.app
      ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N))]
  apply katoGBC_ev_ext n M N
  intro x
  rw [Category.assoc, Category.assoc, Category.assoc, katoGBC_component, ← Category.assoc,
    etaleGalSheafAct_component, Category.assoc ((etaleOrdinaryRestriction (katoTowPiU n M)
      AddCommGrpCat.{0}).map ((katoGBCInducedIsoTower n M).hom.app N)), reassoc_of% nat,
    ← Functor.map_comp, katoGBCEval_translate, katoGBC_component]

/-- The transported identification `katoGBCCongr` is the canonical one `katoGBCBCCongrApp`. -/
theorem katoGBCCongr_eq {X Y : Scheme.{0}} {f g : X ⟶ Y} (h : f = g) (W : Y.Etale) :
    katoGBCCongr h W = (katoGBCBCCongrApp h W).inv := by
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · exact (katoGBCCongr_fst h W).trans (katoGBCBCCongrApp_inv_fst h W).symm
  · exact (katoGBCCongr_snd h W).trans (katoGBCBCCongrApp_inv_snd h W).symm

/-- **`katoGBCCompIso` is `katoGTCompIso`.** -/
theorem katoGBCCompIso_eq : katoGBCCompIso n M = katoGTCompIso n M := by
  apply Iso.ext
  refine NatTrans.ext (funext fun F => ?_)
  ext1
  refine NatTrans.ext (funext fun W => ?_)
  induction W with | op W => ?_
  rw [katoGBC_compIso_app, katoGBCCongr_eq]
  change F.obj.map ((katoGBCSiteIso n M).inv.app W).op ≫ F.obj.map (𝟙 _).op = _
  rw [op_id, F.obj.map_id, Category.comp_id]
  change F.obj.map ((((etaleBaseChangeComp (katoGTEps n) (katoGTEtaQ M)).inv.app W ≫
    (katoGBCBCCongrApp (katoGT_comm n M) W).inv) ≫
      (etaleBaseChangeComp (katoGTEtaN n M) (katoTowPiU n M)).hom.app W)).op = _
  rw [op_comp, op_comp, F.obj.map_comp, F.obj.map_comp]

/-- `katoGBCInducedIsoTower` is `katoGBInducedIsoTower` as soon as the two field-level
coinduction isomorphisms agree. -/
theorem katoGBCInducedIsoTower_eq_of
    (h : katoGBCCoindIso n = katoGBCoindIso n (katoGBPhi_isOpenMap n)) :
    katoGBCInducedIsoTower n M = katoGBInducedIsoTower n M := by
  unfold katoGBCInducedIsoTower katoGBCInducedCoindIso katoGBCPushforwardIso
  rw [katoGBCCompIso_eq, h]
  rfl

/-- The transformation `ε_* ∘ E_ℚ ⟶ E_{K_n} ∘ CoInd` attached to `katoGBCCoindIso`. -/
def katoGBCTheta (Y : EtaleAb (Spec (.of (Kn n)))) :
    (etaleSheafEquiv ℚ katoGTOmega).functor.obj ((etaleDirectImage (katoGTEps n) AddCommGrpCat.{0}).obj Y) ⟶
      (katoGBCoind n (katoGBPhi_isOpenMap n)).obj ((etaleSheafEquiv (Kn n) katoGTOmega).functor.obj Y) :=
  (etaleSheafEquiv ℚ katoGTOmega).functor.map ((etaleDirectImage (katoGTEps n) AddCommGrpCat.{0}).map
      ((etaleSheafEquiv (Kn n) katoGTOmega).unitIso.hom.app Y)) ≫
    (etaleSheafEquiv ℚ katoGTOmega).functor.map ((katoGBCCoindIso n).hom.app
      ((etaleSheafEquiv (Kn n) katoGTOmega).functor.obj Y)) ≫
    (etaleSheafEquiv ℚ katoGTOmega).counitIso.hom.app _

/-- The diagonal `V ⟶ V ×_ℚ K_n`, `v ↦ (v, v)`, of an étale `K_n`-scheme. -/
def katoGBCDiag (V : (Spec (.of (Kn n))).Etale) :
    V ⟶ (etaleBaseChange (katoGTEps n)).obj ((etalePostcompose (katoGTEps n)).obj V) :=
  MorphismProperty.Over.homMk (pullback.lift (𝟙 V.left) V.hom (Category.id_comp _))
    (pullback.lift_snd _ _ _)

theorem katoGBCCounit_apply (Y : EtaleAb (Spec (.of (Kn n)))) (V : (Spec (.of (Kn n))).Etale)
    (a : Y.obj.obj (op ((etaleBaseChange (katoGTEps n)).obj ((etalePostcompose (katoGTEps n)).obj V)))) :
    (((katoGTAdjunction n).counit.app Y).hom.app (op V)).hom a =
      Y.obj.map (katoGBCDiag n V).op a := rfl

theorem katoGBC_stalk_map_germ {K : Type} [Field K] [Algebra K katoGTOmega]
    [Algebra.IsSeparable K katoGTOmega]
    {F F' : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{0}} (f : F ⟶ F')
    (X : (Spec (.of K)).Etale) (p : Fib K katoGTOmega X) (a : F.obj.obj (op X)) :
    ((etaleSheafEquiv K katoGTOmega).functor.map f).hom.hom.hom
        (((point K katoGTOmega).toPresheafFiber X p F.obj).hom a) =
      ((point K katoGTOmega).toPresheafFiber X p F'.obj).hom ((f.hom.app (op X)).hom a) :=
  (point K katoGTOmega).toPresheafFiber_naturality_apply f.hom X p a

theorem katoGBC_counit_germ {K : Type} [Field K] [Algebra K katoGTOmega]
    [Algebra.IsSeparable K katoGTOmega] (Z : DiscreteGMod (katoGTOmega ≃ₐ[K] katoGTOmega))
    (X : (Spec (.of K)).Etale) (p : Fib K katoGTOmega X)
    (φ : (galAction K katoGTOmega).equivariantMaps Z.obj X) :
    ((etaleSheafEquiv K katoGTOmega).counitIso.hom.app Z).hom.hom.hom
        (((point K katoGTOmega).toPresheafFiber X p
          ((etaleSheafEquiv K katoGTOmega).inverse.obj Z).obj).hom φ) = φ.1 p :=
  (galAction K katoGTOmega).counitHom_apply Z.obj X p φ

/-- The unit of the field-package equivalence is the germ map `unitApp` (the equivalence is
built with an adjointified unit, which agrees with `unitApp` by the triangle identity). -/
theorem katoGBC_unit_eq {K : Type} [Field K] [Algebra K katoGTOmega]
    [Algebra.IsSeparable K katoGTOmega] (Y : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{0}) :
    (etaleSheafEquiv K katoGTOmega).unitIso.hom.app Y = (galAction K katoGTOmega).unitApp Y := by
  apply (etaleSheafEquiv K katoGTOmega).functor.map_injective
  rw [← cancel_mono ((etaleSheafEquiv K katoGTOmega).counitIso.hom.app _)]
  refine (Equivalence.functor_unit_comp _ Y).trans ?_
  apply ObjectProperty.hom_ext
  apply Action.Hom.ext
  exact ((galAction K katoGTOmega).sheafFiber_map_unitApp_comp_counitHom Y).symm

theorem katoGBCTheta_germ (Y : EtaleAb (Spec (.of (Kn n)))) (X : (Spec (.of ℚ)).Etale)
    (p : Fib ℚ katoGTOmega X) (a : Y.obj.obj (op ((etaleBaseChange (katoGTEps n)).obj X)))
    (g : katoGTOmega ≃ₐ[ℚ] katoGTOmega) :
    (((katoGBCTheta n Y).hom.hom.hom (((point ℚ katoGTOmega).toPresheafFiber X p
      ((etaleDirectImage (katoGTEps n) AddCommGrpCat.{0}).obj Y).obj).hom a)) :
        galCoindSubgroup (katoGBPhi n) ((etaleSheafEquiv (Kn n) katoGTOmega).functor.obj Y).obj).1 g =
      ((point (Kn n) katoGTOmega).toPresheafFiber _ (katoGBCLift X ((galAction ℚ katoGTOmega).smul g p))
        Y.obj).hom a := by
  change ((((etaleSheafEquiv ℚ katoGTOmega).counitIso.hom.app _).hom.hom.hom
    (((etaleSheafEquiv ℚ katoGTOmega).functor.map ((katoGBCCoindIso n).hom.app _)).hom.hom.hom
      (((etaleSheafEquiv ℚ katoGTOmega).functor.map ((etaleDirectImage (katoGTEps n)
        AddCommGrpCat.{0}).map ((etaleSheafEquiv (Kn n) katoGTOmega).unitIso.hom.app Y))).hom.hom.hom
          (((point ℚ katoGTOmega).toPresheafFiber X p
            ((etaleDirectImage (katoGTEps n) AddCommGrpCat.{0}).obj Y).obj).hom a)))) :
      galCoindSubgroup (katoGBPhi n) ((etaleSheafEquiv (Kn n) katoGTOmega).functor.obj Y).obj).1 g = _
  erw [katoGBC_stalk_map_germ, katoGBC_stalk_map_germ, katoGBC_counit_germ]
  rw [katoGBC_unit_eq]
  refine (katoGBCCoindIsoField_hom_app_apply (katoGBPhi n) (fun _ => rfl) (katoGBPhi_isOpenMap n)
    ((etaleSheafEquiv (Kn n) katoGTOmega).functor.obj Y) X
    ((((etaleDirectImage (katoGTEps n) AddCommGrpCat.{0}).map
      ((galAction (Kn n) katoGTOmega).unitApp Y)).hom.app (op X)).hom a) p g).trans ?_
  rfl

theorem katoGBC_diag_pt (V : (Spec (.of (Kn n))).Etale) (t : Fib (Kn n) katoGTOmega V) :
    katoGBCLift (K' := Kn n) ((etalePostcompose (katoGTEps n)).obj V) (etaleFRι V t) =
      (point (Kn n) katoGTOmega).fiber.map (katoGBCDiag n V) t := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact (pullback.lift_fst _ _ _).trans ((Category.assoc _ _ _).trans
      ((congrArg (t.left ≫ ·) (pullback.lift_fst _ _ _)).trans (Category.comp_id _))).symm
  · exact (pullback.lift_snd _ _ _).trans ((Category.assoc _ _ _).trans
      ((congrArg (t.left ≫ ·) (pullback.lift_snd _ _ _)).trans (Over.w t))).symm

theorem katoGBCStar (Y : EtaleAb (Spec (.of (Kn n)))) :
    (etaleOrdinaryRestriction (katoGTEps n) AddCommGrpCat.{0}).map
        ((etaleSheafEquiv ℚ katoGTOmega).unitIso.hom.app
          ((etaleDirectImage (katoGTEps n) AddCommGrpCat.{0}).obj Y)) ≫
      (etaleFRResIso ℚ (Kn n) katoGTOmega).hom.app ((etaleSheafEquiv ℚ katoGTOmega).functor.obj
        ((etaleDirectImage (katoGTEps n) AddCommGrpCat.{0}).obj Y)) ≫
      (etaleSheafEquiv (Kn n) katoGTOmega).inverse.map ((katoGBRes n).map (katoGBCTheta n Y)) ≫
      (etaleSheafEquiv (Kn n) katoGTOmega).inverse.map
        ((galCoindAdj (katoGBPhi n) (katoGBPhi_continuous n) (katoGBPhi_isOpenMap n)).counit.app
          ((etaleSheafEquiv (Kn n) katoGTOmega).functor.obj Y)) =
    (katoGTAdjunction n).counit.app Y ≫ (etaleSheafEquiv (Kn n) katoGTOmega).unitIso.hom.app Y := by
  rw [katoGBC_unit_eq, katoGBC_unit_eq]
  ext1
  refine NatTrans.ext (funext fun V => ?_)
  induction V with | op V => ?_
  ext a
  apply Subtype.ext
  funext t
  refine (katoGBCTheta_germ n Y ((etalePostcompose (katoGTEps n)).obj V) (etaleFRι V t) a 1).trans ?_
  refine Eq.trans ?_ ((point (Kn n) katoGTOmega).toPresheafFiber_w_apply (katoGBCDiag n V) t Y.obj a).symm
  refine congrArg (fun q => ((point (Kn n) katoGTOmega).toPresheafFiber _ q Y.obj).hom a) ?_
  exact (congrArg (katoGBCLift _) ((galAction ℚ katoGTOmega).smul_one _)).trans (katoGBC_diag_pt n V t)

theorem katoGBCTheta_counit (Y : EtaleAb (Spec (.of (Kn n)))) :
    (katoGBRes n ⋙ (etaleSheafEquiv (Kn n) katoGTOmega).inverse).map (katoGBCTheta n Y) ≫
        (katoGBAdjModule n (katoGBPhi_isOpenMap n)).counit.app Y =
      (katoGBAdjSheaf n).counit.app Y := by
  have h := katoGBCStar n Y
  rw [katoGBAdjModule, katoGBAdjSheaf, Adjunction.comp_counit_app]
  change _ = (etaleFRResIso ℚ (Kn n) katoGTOmega).inv.app ((etaleSheafEquiv ℚ katoGTOmega).functor.obj
      ((etaleDirectImage (katoGTEps n) AddCommGrpCat.{0}).obj Y)) ≫
    ((etaleSheafEquiv ℚ katoGTOmega).symm.toAdjunction.comp (katoGTAdjunction n)).counit.app Y
  rw [Adjunction.comp_counit_app]
  change (etaleSheafEquiv (Kn n) katoGTOmega).inverse.map ((katoGBRes n).map (katoGBCTheta n Y)) ≫
      (etaleSheafEquiv (Kn n) katoGTOmega).inverse.map
        ((galCoindAdj (katoGBPhi n) (katoGBPhi_continuous n) (katoGBPhi_isOpenMap n)).counit.app
          ((etaleSheafEquiv (Kn n) katoGTOmega).functor.obj Y)) ≫
        ((etaleSheafEquiv (Kn n) katoGTOmega).unitIso.app Y).inv =
    ((etaleFRResIso ℚ (Kn n) katoGTOmega).app ((etaleSheafEquiv ℚ katoGTOmega).functor.obj
      ((etaleDirectImage (katoGTEps n) AddCommGrpCat.{0}).obj Y))).inv ≫
      ((etaleOrdinaryRestriction (katoGTEps n) AddCommGrpCat.{0}).mapIso
        ((etaleSheafEquiv ℚ katoGTOmega).unitIso.app
          ((etaleDirectImage (katoGTEps n) AddCommGrpCat.{0}).obj Y))).inv ≫
        (katoGTAdjunction n).counit.app Y
  rw [← Category.assoc, Iso.comp_inv_eq]
  exact (Iso.eq_inv_comp ((etaleFRResIso ℚ (Kn n) katoGTOmega).app
    ((etaleSheafEquiv ℚ katoGTOmega).functor.obj
      ((etaleDirectImage (katoGTEps n) AddCommGrpCat.{0}).obj Y)))).mpr
    ((Iso.eq_inv_comp ((etaleOrdinaryRestriction (katoGTEps n) AddCommGrpCat.{0}).mapIso
      ((etaleSheafEquiv ℚ katoGTOmega).unitIso.app
        ((etaleDirectImage (katoGTEps n) AddCommGrpCat.{0}).obj Y)))).mpr h)

theorem katoGBCRightAdjIso_hom_app (Y : EtaleAb (Spec (.of (Kn n)))) :
    (katoGBRightAdjIso n (katoGBPhi_isOpenMap n)).hom.app Y = katoGBCTheta n Y := by
  apply ((katoGBAdjModule n (katoGBPhi_isOpenMap n)).homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, katoGBCTheta_counit]
  exact Adjunction.rightAdjointUniq_hom_app_counit _ _ Y

theorem katoGBCoindIso_hom_app (N : DiscreteGMod (katoGTOmega ≃ₐ[Kn n] katoGTOmega)) :
    (katoGBCoindIso n (katoGBPhi_isOpenMap n)).hom.app N =
      (etaleSheafEquiv ℚ katoGTOmega).unitIso.hom.app _ ≫
        (etaleSheafEquiv ℚ katoGTOmega).inverse.map
          ((katoGBRightAdjIso n (katoGBPhi_isOpenMap n)).hom.app
            ((etaleSheafEquiv (Kn n) katoGTOmega).inverse.obj N)) ≫
        (etaleSheafEquiv ℚ katoGTOmega).inverse.map ((katoGBCoind n (katoGBPhi_isOpenMap n)).map
          ((etaleSheafEquiv (Kn n) katoGTOmega).counitIso.hom.app N)) := by
  simp [katoGBCoindIso]

/-- **The concrete coinduction isomorphism is the abstract one**: `katoGBCCoindIso` (Frobenius
reciprocity on sections) equals `katoGBCoindIso` (uniqueness of right adjoints). -/
theorem katoGBCCoindIso_eq : katoGBCCoindIso n = katoGBCoindIso n (katoGBPhi_isOpenMap n) := by
  apply Iso.ext
  refine NatTrans.ext (funext fun N => ?_)
  rw [katoGBCoindIso_hom_app, katoGBCRightAdjIso_hom_app, katoGBCTheta]
  have hA := (katoGBCCoindIso n).hom.naturality ((etaleSheafEquiv (Kn n) katoGTOmega).counitIso.hom.app N)
  simp only [Functor.comp_obj, Functor.comp_map] at hA
  simp only [Functor.map_comp, Category.assoc]
  erw [Equivalence.unit_naturality_assoc, Equivalence.unit_naturality_assoc,
    Equivalence.unit_inverse_comp_assoc]
  erw [← hA]
  rw [← Functor.map_comp_assoc]
  erw [Equivalence.unit_inverse_comp]
  rw [CategoryTheory.Functor.map_id]
  exact (Category.id_comp _).symm

/-- **`katoGBCInducedIsoTower` is `katoGBInducedIsoTower`.** -/
theorem katoGBCInducedIsoTower_eq : katoGBCInducedIsoTower n M = katoGBInducedIsoTower n M :=
  katoGBCInducedIsoTower_eq_of n M (katoGBCCoindIso_eq n)

/-- **(c) for `katoGBInducedIsoTower`, componentwise**: after `π_n^{-1}` and
`katoGBPullbackIso`, evaluation at `x ∈ G_n` corresponds to `etaleGalComponent x`. -/
theorem katoGBCTower_component (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) (x : katoTowG n) :
    (etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).map
        ((katoGBInducedIsoTower n M).hom.app N) ≫
      (katoGBPullbackIso n M).hom.app ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N) ≫
        (galoisSheaf (katoGTEtaN n M) katoGTOmega).map (katoGBCEval n x N) =
    etaleGalComponent (katoTowCoverFull n M) x ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N) ≫
      (katoGBPullbackIso n M).hom.app N := by
  rw [← katoGBCInducedIsoTower_eq]
  exact katoGBC_component n M N x

/-- **(c) for `katoGBInducedIsoTower`, biproduct form.** -/
theorem katoGBCTower_decomp (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).map
        ((katoGBInducedIsoTower n M).hom.app N) ≫
      (katoGBPullbackIso n M).hom.app ((galCoindTensor (katoGBQ n) (katoGBQ_continuous n)).obj N) ≫
        katoGBCEvalLift n M N =
    (etaleGalDecompApp (katoTowCoverFull n M) ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N)).hom ≫
      biproduct.map fun _ => (katoGBPullbackIso n M).hom.app N := by
  rw [← katoGBCInducedIsoTower_eq]
  exact katoGBC_decomp n M N

/-- **(a) for `katoGBInducedIsoTower`.** -/
theorem katoGBCTower_trace (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (etaleGU_trace (katoTowCoverFull n M)).app ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N) =
      (katoGBInducedIsoTower n M).hom.app N ≫ (galoisSheaf (katoGTEtaQ M) katoGTOmega).map
        ((galCoindSum (katoGBQ n) (katoGBQ_continuous n)).app N) := by
  rw [← katoGBCInducedIsoTower_eq]
  exact katoGBC_trace n M N

/-- **(b) for `katoGBInducedIsoTower`.** -/
theorem katoGBCTower_action (δ : katoTowG n) (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    etaleGalSheafAct (katoTowCoverFull n M) δ ((galoisSheaf (katoGTEtaQ M) katoGTOmega).obj N) ≫
        (katoGBInducedIsoTower n M).hom.app N =
      (katoGBInducedIsoTower n M).hom.app N ≫ (galoisSheaf (katoGTEtaQ M) katoGTOmega).map
        ((galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) δ).app N) := by
  rw [← katoGBCInducedIsoTower_eq]
  exact katoGBC_action n M δ N

end Tower
end ZInQ.Manuscript.RC.KatoSupport
