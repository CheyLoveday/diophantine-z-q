import ZInQKernel.Contrib.OneProof.HeightModelM5.BaseStalk

/-!
# The textbook sheaf of relative differentials `Ω_{X/S}` (Stacks 01UM)

For `f : X ⟶ S = Spec R`, the sheaf `relOmega f` of this directory is the sheafification of
`U ↦ Ω[Γ(X, U)⁄R]`, relative to the constant presheaf `R`. The textbook sheaf `Ω_{X/S}` of
Stacks Tag 01UM is relative to the inverse image `f⁻¹𝒪_S`: it is the sheafification of
`U ↦ Ω[Γ(X, U)⁄(f⁻¹𝒪_S)(U)]`, for the map `f⁻¹𝒪_S → 𝒪_X` adjoint to `f^♯`. This file builds
`Ω_{X/S}` and proves that the two sheaves are isomorphic in `X.Modules`.

## Main definitions

* `invImageRing f`: the inverse image sheaf of rings `f⁻¹𝒪_S`, the sheafification (in
  `CommRingCat`) of the presheaf pullback `TopCat.Presheaf.pullback`. By
  `TopCat.Sheaf.pullbackIso` this is the sheaf pullback `TopCat.Sheaf.pullback` of `𝒪_S`
  (`invImageSheafIso`).
* `invImageHom f : f⁻¹𝒪_S ⟶ 𝒪_X`: the lift through sheafification of the presheaf map adjoint to
  `f^♯` under `TopCat.Presheaf.pullbackPushforwardAdjunction`.
* `constToInvImage f`, with `constToInvImage f ≫ invImageHom f = baseHom f`.
* `stacksPreOmega f`, `stacksOmega f`: the presheaf `U ↦ Ω[Γ(X, U)⁄(f⁻¹𝒪_S)(U)]` and its
  sheafification `Ω_{X/S}`.
* `omegaCompare f : relOmega f ⟶ stacksOmega f`, the sheafification of the map given by the
  universal property of `relOmega`'s presheaf: the universal `f⁻¹𝒪_S`-derivation kills `R`.

## Main results

* `isIso_omegaCompare`: `omegaCompare f` is an isomorphism in `X.Modules`, and
  `relOmegaIsoStacksOmega f : relOmega f ≅ stacksOmega f`.
* `omegaCompare_dSheaf`: the comparison sends `dSheaf f U b` to the Stacks differential of `b`
  (and `omegaInv_dStacks` for the inverse).
* `stalkStacksOmegaEquiv`, `stalkStacksOmegaEquiv_germ_dStacks`: the stalk formula
  `(Ω_{X/S})_x ≃ Ω[𝒪_{X,x}⁄𝒪_{S,f(x)}]`, composed from the main theorem and
  `BS.stalkOmegaBaseEquiv`.

## The proof

The inverse is built from universal properties alone. The differential `d : 𝒪_X → Ω¹_{X/R}`
kills every section of `f⁻¹𝒪_S` (`dSheaf_invImageHom`): `Ω¹_{X/R}` is a sheaf, so it is enough to
check this on stalks, where `(Ω¹_{X/R})_x = Ω[𝒪_{X,x}⁄R]` (`stalkOmegaEquiv`), the stalk map of
`f⁻¹𝒪_S → 𝒪_X` factors through `f^♯ : 𝒪_{S,f(x)} → 𝒪_{X,x}` (`TopCat.Presheaf.stalkPullbackIso`
and the stalks of a sheafification), and `𝒪_{S,f(x)}` is a localization of `R`, so
`Ω[𝒪_{S,f(x)}⁄R] = 0`. Hence `d` is an `f⁻¹𝒪_S`-derivation, which gives a map
`Ω_{X/S} ⟶ Ω¹_{X/R}`; both composites with `omegaCompare` fix the universal derivations, so they
are identities.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

set_option linter.style.haveILetI false

namespace ZInQ.HeightModelM5

namespace SO

/-! ## Generic helpers -/

section Generic

variable {D : Type*} [Category D] {S₁ S₂ A : Dᵒᵖ ⥤ CommRingCat.{u}}
  {M : PresheafOfModulesOfCommRing.{u} A}

/-- A `ψ`-derivation that kills the image of `φ` is a `φ`-derivation. -/
def derivOfKills {ψ : S₁ ⟶ A} (φ : S₂ ⟶ A) (d : M.Derivation' ψ)
    (h : ∀ (X : Dᵒᵖ) (b : S₂.obj X), d.d ((φ.app X).hom b) = 0) : M.Derivation' φ where
  d := d.d
  d_mul := d.d_mul
  d_map := d.d_map
  d_app := h _

lemma derivOfKills_d {ψ : S₁ ⟶ A} (φ : S₂ ⟶ A) (d : M.Derivation' ψ)
    (h : ∀ (X : Dᵒᵖ) (b : S₂.obj X), d.d ((φ.app X).hom b) = 0) {X : Dᵒᵖ} (a : A.obj X) :
    (derivOfKills φ d h).d a = d.d a := rfl

end Generic

/-! ## The inverse image of the structure sheaf -/

section InvImage

variable {R : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec R)

/-- The presheaf inverse image `U ↦ colim_{V ⊇ f(U)} 𝒪_S(V)`. -/
noncomputable abbrev preInvImage : TopCat.Presheaf CommRingCat.{u} X.toPresheafedSpace :=
  (TopCat.Presheaf.pullback CommRingCat.{u} f.base).obj (Spec R).presheaf

/-- The adjunction `f⁻¹ ⊣ f_*` for presheaves of rings. -/
noncomputable abbrev preAdj :=
  TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat.{u} f.base

/-- The inverse image sheaf of rings `f⁻¹𝒪_S`: the sheafification of the presheaf pullback. -/
noncomputable def invImageRing : TopCat.Presheaf CommRingCat.{u} X.toPresheafedSpace :=
  sheafify (Opens.grothendieckTopology X) (preInvImage f)

/-- The unit of sheafification `f⁻¹_{pre}𝒪_S ⟶ f⁻¹𝒪_S`. -/
noncomputable def toInvImage : preInvImage f ⟶ invImageRing f :=
  toSheafify (Opens.grothendieckTopology X) (preInvImage f)

/-- The map `f⁻¹_{pre}𝒪_S ⟶ 𝒪_X` adjoint to `f^♯ : 𝒪_S ⟶ f_*𝒪_X`. -/
noncomputable def preInvImageHom : preInvImage f ⟶ X.presheaf :=
  ((preAdj f).homEquiv _ _).symm f.c

/-- The map `f⁻¹𝒪_S ⟶ 𝒪_X` adjoint to `f^♯`: the lift of `preInvImageHom f` through
sheafification. -/
noncomputable def invImageHom : invImageRing f ⟶ X.presheaf :=
  sheafifyLift (Opens.grothendieckTopology X) (preInvImageHom f) X.sheaf.property

lemma toInvImage_invImageHom : toInvImage f ≫ invImageHom f = preInvImageHom f :=
  toSheafify_sheafifyLift _ _ _

/-- `invImageHom f` is the unique map `f⁻¹𝒪_S ⟶ 𝒪_X` extending `preInvImageHom f`: it is the
adjoint of `f^♯` under the composite adjunction (sheafification after `f⁻¹`) ⊣ `f_*`. -/
lemma invImageHom_unique (g : invImageRing f ⟶ X.presheaf)
    (hg : toInvImage f ≫ g = preInvImageHom f) : g = invImageHom f :=
  sheafify_hom_ext _ _ _ X.sheaf.property (hg.trans (toInvImage_invImageHom f).symm)

lemma unit_preInvImageHom :
    (preAdj f).unit.app (Spec R).presheaf ≫
      (TopCat.Presheaf.pushforward CommRingCat.{u} f.base).map (preInvImageHom f) = f.c :=
  ((preAdj f).homEquiv_unit _ _ (preInvImageHom f)).symm.trans (Equiv.apply_symm_apply _ _)

lemma unit_preInvImageHom_app (W : (Spec R).Opens) :
    ((preAdj f).unit.app (Spec R).presheaf).app (op W) ≫
      (preInvImageHom f).app (op ((Opens.map f.base).obj W)) = f.c.app (op W) :=
  NatTrans.congr_app (unit_preInvImageHom f) (op W)

/-- `invImageRing f` is the sheaf pullback `TopCat.Sheaf.pullback` of `𝒪_S`. -/
noncomputable def invImageSheafIso :
    ((TopCat.Sheaf.pullback CommRingCat.{u} f.base).obj (Spec R).sheaf).obj ≅ invImageRing f :=
  (sheafToPresheaf _ _).mapIso ((TopCat.Sheaf.pullbackIso CommRingCat.{u} f.base).app
    (Spec R).sheaf)

/-- The structure map `R ⟶ (f⁻¹𝒪_S)(U)`, as a morphism from the constant presheaf. -/
noncomputable def constToInvImage :
    (Functor.const (Opens X)ᵒᵖ).obj R ⟶ invImageRing f where
  app U := (Scheme.ΓSpecIso R).inv ≫ ((preAdj f).unit.app (Spec R).presheaf).app (op ⊤) ≫
    (toInvImage f).app (op ((Opens.map f.base).obj ⊤)) ≫
      (invImageRing f).map (homOfLE (le_top.trans_eq (Opens.map_top f.base).symm :
        U.unop ≤ (Opens.map f.base).obj ⊤)).op
  naturality U V i := by
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp, Category.assoc,
      ← Functor.map_comp]
    rfl

/-- `R ⟶ f⁻¹𝒪_S ⟶ 𝒪_X` is the structure map `baseHom f`. -/
theorem constToInvImage_comp_invImageHom : constToInvImage f ≫ invImageHom f = baseHom f := by
  refine NatTrans.ext (funext fun U ↦ ?_)
  have h₁ := (invImageHom f).naturality
    (homOfLE (le_top.trans_eq (Opens.map_top f.base).symm :
      U.unop ≤ (Opens.map f.base).obj ⊤)).op
  have h₂ : (toInvImage f).app (op ((Opens.map f.base).obj ⊤)) ≫
      (invImageHom f).app (op ((Opens.map f.base).obj ⊤)) =
        (preInvImageHom f).app (op ((Opens.map f.base).obj ⊤)) :=
    NatTrans.congr_app (toInvImage_invImageHom f) (op ((Opens.map f.base).obj ⊤))
  have h₃ := unit_preInvImageHom_app f ⊤
  simp only [constToInvImage, baseHom, NatTrans.comp_app, Category.assoc, h₁]
  rw [reassoc_of% h₂, reassoc_of% h₃]
  rfl

end InvImage

/-! ## Stalks of the inverse image -/

section Stalks

variable {R : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec R) (x : X)

/-- The map `𝒪_{S,f(x)} ⟶ (f⁻¹𝒪_S)_x`, an isomorphism. -/
noncomputable def theta :
    (Spec R).presheaf.stalk (f x) ⟶ (invImageRing f).stalk x :=
  TopCat.Presheaf.stalkPullbackHom CommRingCat.{u} f.base (Spec R).presheaf x ≫
    (TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map (toInvImage f)

instance isIso_theta : IsIso (theta f x) := by
  have h₁ : IsIso (TopCat.Presheaf.stalkPullbackHom CommRingCat.{u} f.base
      (Spec R).presheaf x) :=
    (TopCat.Presheaf.stalkPullbackIso CommRingCat.{u} f.base (Spec R).presheaf x).isIso_hom
  have h₂ := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x CommRingCat.{u}
    (preInvImage f)
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h₁ h₂

/-- The stalk map of `f⁻¹𝒪_S ⟶ 𝒪_X`. -/
noncomputable abbrev invImageStalkMap : (invImageRing f).stalk x ⟶ X.presheaf.stalk x :=
  (TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map (invImageHom f)

/-- `𝒪_{S,f(x)} ⟶ (f⁻¹_{pre}𝒪_S)_x ⟶ 𝒪_{X,x}` is `f^♯_x`. -/
lemma stalkPullbackHom_comp_pre :
    TopCat.Presheaf.stalkPullbackHom CommRingCat.{u} f.base (Spec R).presheaf x ≫
      (TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map (preInvImageHom f) =
        f.stalkMap x := by
  refine TopCat.Presheaf.stalk_hom_ext _ fun W hW ↦ ?_
  have e₁ := TopCat.Presheaf.germ_stalkPullbackHom CommRingCat.{u} f.base (Spec R).presheaf x
    W hW
  have e₂ := TopCat.Presheaf.stalkFunctor_map_germ ((Opens.map f.base).obj W) x hW
    (preInvImageHom f)
  have e₃ := unit_preInvImageHom_app f W
  have e₄ := Scheme.Hom.germ_stalkMap f W x hW
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e₁).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e₂).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e₃).trans e₄.symm)))))

/-- `𝒪_{S,f(x)} ⟶ (f⁻¹𝒪_S)_x ⟶ 𝒪_{X,x}` is `f^♯_x`. -/
theorem theta_comp_invImageStalkMap : theta f x ≫ invImageStalkMap f x = f.stalkMap x := by
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (stalkPullbackHom_comp_pre f x))
  exact congrArg (_ ≫ ·) (((TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map_comp _ _).symm.trans
    (congrArg _ (toInvImage_invImageHom f)))

theorem invImageStalkMap_eq : invImageStalkMap f x = inv (theta f x) ≫ f.stalkMap x := by
  rw [← theta_comp_invImageStalkMap, IsIso.inv_hom_id_assoc]

/-- `d (f^♯ c) = 0` in `Ω[𝒪_{X,x}⁄R]`, since `𝒪_{S,f(x)}` is a localization of `R`. -/
lemma D_stalkMap_eq_zero (c : (Spec R).presheaf.stalk (f x)) :
    letI := stalkAlgebra f x
    KaehlerDifferential.D R (X.presheaf.stalk x) ((f.stalkMap x).hom c) = 0 := by
  letI := stalkAlgebra f x
  letI := BS.algBaseStalk f x
  apply (BS.kaehlerBaseStalkEquiv f x).injective
  rw [BS.kaehlerBaseStalkEquiv_D, map_zero]
  exact (KaehlerDifferential.D _ _).map_algebraMap c

/-- The germ of a section of `f⁻¹𝒪_S` has zero differential in `Ω[𝒪_{X,x}⁄R]`. -/
lemma D_germ_invImageHom (U : X.Opens) (hx : x ∈ U) (b : (invImageRing f).obj (op U)) :
    letI := stalkAlgebra f x
    KaehlerDifferential.D R (X.presheaf.stalk x)
      ((X.presheaf.germ U x hx).hom ((invImageHom f).app (op U) b)) = 0 := by
  letI := stalkAlgebra f x
  have e : (X.presheaf.germ U x hx).hom ((invImageHom f).app (op U) b) =
      (f.stalkMap x).hom ((inv (theta f x)).hom ((invImageRing f).germ U x hx b)) := by
    have e₁ := TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx (invImageHom f) b
    rw [← e₁]
    exact ConcreteCategory.congr_hom (invImageStalkMap_eq f x) _
  rw [e]
  exact D_stalkMap_eq_zero f x _

end Stalks

/-! ## `d` kills `f⁻¹𝒪_S` -/

section Kills

variable {R : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec R)

/-- A section of `Ω¹_{X/R}` all of whose germs vanish is zero. -/
lemma relOmega_eq_zero_of_germ (U : X.Opens) (s : (relOmega f).val.presheaf.obj (op U))
    (h : ∀ (x : X) (hx : x ∈ U), (TopCat.Presheaf.germ (C := Ab) (X := X.toPresheafedSpace)
      (relOmega f).val.presheaf U x hx).hom s = 0) : s = 0 := by
  let F : TopCat.Sheaf Ab.{u} X.toPresheafedSpace := ⟨(relOmega f).val.presheaf,
    (relOmega f).isSheaf⟩
  refine TopCat.Presheaf.section_ext F U s 0 fun x hx ↦ ?_
  exact (h x hx).trans (map_zero _).symm

/-- **`d` kills `f⁻¹𝒪_S`**: `d (f^♯ b) = 0` in `Ω¹_{X/R}` for every section `b` of `f⁻¹𝒪_S`. -/
theorem dSheaf_invImageHom (U : X.Opens) (b : (invImageRing f).obj (op U)) :
    dSheaf f U ((invImageHom f).app (op U) b) = 0 := by
  refine relOmega_eq_zero_of_germ f U _ fun x hx ↦ ?_
  letI := stalkAlgebra f x
  apply (stalkOmegaEquiv f x).injective
  rw [stalkOmegaEquiv_germ_dSheaf, map_zero]
  exact D_germ_invImageHom f x U hx b

end Kills

end SO

open SO

/-! ## The Stacks sheaf of differentials and the comparison -/

section Stacks

variable {R : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec R)

/-- The inverse image sheaf of rings `f⁻¹𝒪_S` on `X`. -/
noncomputable abbrev invImageRing : TopCat.Presheaf CommRingCat.{u} X.toPresheafedSpace :=
  SO.invImageRing f

/-- The map `f⁻¹𝒪_S ⟶ 𝒪_X` adjoint to `f^♯`. -/
noncomputable abbrev invImageHom : invImageRing f ⟶ X.presheaf := SO.invImageHom f

/-- The structure map from the constant presheaf `R` to `f⁻¹𝒪_S`. -/
noncomputable abbrev constToInvImage : (Functor.const (Opens X)ᵒᵖ).obj R ⟶ invImageRing f :=
  SO.constToInvImage f

theorem constToInvImage_comp : constToInvImage f ≫ invImageHom f = baseHom f :=
  SO.constToInvImage_comp_invImageHom f

/-- The presheaf `U ↦ Ω[Γ(X, U)⁄(f⁻¹𝒪_S)(U)]`. -/
noncomputable def stacksPreOmega : PresheafOfModulesOfCommRing X.presheaf :=
  PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' (invImageHom f)

/-- **The sheaf of relative differentials `Ω_{X/S}` of Stacks Tag 01UM**: the sheaf of
differentials of `f⁻¹𝒪_S → 𝒪_X`, the sheafification of `U ↦ Ω[Γ(X, U)⁄(f⁻¹𝒪_S)(U)]`. -/
noncomputable def stacksOmega : X.Modules :=
  (PresheafOfModules.sheafification (R := X.ringCatSheaf) (𝟙 _)).obj (stacksPreOmega f)

/-- The universal derivation of `stacksPreOmega f`. -/
noncomputable abbrev SO.dStacksPre :=
  PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation' (invImageHom f)

/-- The forgetful functor from `X.Modules` back to presheaves of modules. -/
noncomputable abbrev SO.forgetMod :=
  SheafOfModules.forget X.ringCatSheaf ⋙ PresheafOfModules.restrictScalars (𝟙 X.ringCatSheaf.obj)

/-- The sheafification adjunction for presheaves of modules over `𝒪_X`. -/
noncomputable abbrev SO.sheafAdj :=
  PresheafOfModules.sheafificationAdjunction (R := X.ringCatSheaf) (𝟙 _)

/-- The unit of sheafification for `stacksPreOmega f`. -/
noncomputable def SO.unitStacks : stacksPreOmega f ⟶ (forgetMod (X := X)).obj (stacksOmega f) :=
  (sheafAdj (X := X)).unit.app (stacksPreOmega f)

/-- The Stacks differential `d : Γ(X, U) → Γ(U, Ω_{X/S})`. -/
noncomputable def dStacks (U : X.Opens) (b : Γ(X, U)) :
    ((stacksOmega f).val.presheaf.obj (op U) : Type u) :=
  ((unitStacks f).app (op U)).hom ((dStacksPre f).d b)

/-- The universal `f⁻¹𝒪_S`-derivation, as an `R`-derivation. -/
noncomputable def SO.dStacksBase : (stacksPreOmega f).Derivation' (baseHom f) :=
  derivOfKills (baseHom f) (dStacksPre f) fun X r ↦ by
    have e := NatTrans.congr_app (constToInvImage_comp f) X
    have e' : ((baseHom f).app X).hom r =
        ((invImageHom f).app X).hom (((constToInvImage f).app X).hom r) := by
      rw [← e]
      rfl
    rw [e']
    exact (dStacksPre f).d_app _

/-- The comparison `U ↦ (Ω[Γ(X, U)⁄R] → Ω[Γ(X, U)⁄(f⁻¹𝒪_S)(U)])`. -/
noncomputable def SO.preCompare : preOmega f ⟶ stacksPreOmega f :=
  (PresheafOfModulesOfCommRing.DifferentialsConstruction.isUniversal' (baseHom f)).desc
    (dStacksBase f)

lemma SO.preCompare_d {U : (Opens X)ᵒᵖ} (b : X.presheaf.obj U) :
    ((preCompare f).app U).hom ((dPre f).d b) = (dStacksPre f).d b := by
  have h := (PresheafOfModulesOfCommRing.DifferentialsConstruction.isUniversal'
    (baseHom f)).fac (dStacksBase f)
  have h' := congrArg (fun δ : (stacksPreOmega f).Derivation' (baseHom f) ↦ δ.d b) h
  exact ((PresheafOfModulesOfCommRing.Derivation.postcomp_d_apply _ _ b).symm.trans h')

/-- **The comparison map** `Ω¹_{X/R} ⟶ Ω_{X/S}`. -/
noncomputable def omegaCompare : relOmega f ⟶ stacksOmega f :=
  (PresheafOfModules.sheafification (R := X.ringCatSheaf) (𝟙 _)).map (preCompare f)

lemma SO.unit_omegaCompare :
    unitOmega f ≫ (forgetMod (X := X)).map (omegaCompare f) = preCompare f ≫ unitStacks f :=
  (sheafAdj (X := X)).unit_naturality (preCompare f)

/-- **Compatibility**: `omegaCompare` sends `dSheaf f U b` to the Stacks differential of `b`. -/
theorem omegaCompare_dSheaf (U : X.Opens) (b : Γ(X, U)) :
    ((omegaCompare f).val.app (op U)).hom (dSheaf f U b) = dStacks f U b := by
  have h := congrArg (fun φ ↦ (φ.app (op U)).hom ((dPre f).d b)) (unit_omegaCompare f)
  exact h.trans (congrArg _ (preCompare_d f b))

/-! ## The inverse -/

/-- `Ω¹_{X/R}` as a presheaf of modules over the structure presheaf of commutative rings. -/
noncomputable abbrev SO.relOmegaC : PresheafOfModulesOfCommRing X.presheaf :=
  (forgetMod (X := X)).obj (relOmega f)

/-- `d : 𝒪_X → Ω¹_{X/R}`, as an `R`-derivation into the presheaf underlying `Ω¹_{X/R}`. -/
noncomputable def SO.dRel : (relOmegaC f).Derivation' (baseHom f) :=
  (dPre f).postcomp (unitOmega f)

/-- `d : 𝒪_X → Ω¹_{X/R}`, as an `f⁻¹𝒪_S`-derivation. -/
noncomputable def SO.dRelStacks : (relOmegaC f).Derivation' (invImageHom f) :=
  derivOfKills (invImageHom f) (dRel f) fun U b ↦ dSheaf_invImageHom f U.unop b

/-- The map `U ↦ (Ω[Γ(X, U)⁄(f⁻¹𝒪_S)(U)] → Γ(U, Ω¹_{X/R}))`. -/
noncomputable def SO.preInv : stacksPreOmega f ⟶ relOmegaC f :=
  (PresheafOfModulesOfCommRing.DifferentialsConstruction.isUniversal' (invImageHom f)).desc
    (dRelStacks f)

lemma SO.preInv_d {U : (Opens X)ᵒᵖ} (b : X.presheaf.obj U) :
    ((preInv f).app U).hom ((dStacksPre f).d b) = ((unitOmega f).app U).hom ((dPre f).d b) := by
  have h := (PresheafOfModulesOfCommRing.DifferentialsConstruction.isUniversal'
    (invImageHom f)).fac (dRelStacks f)
  have h' := congrArg (fun δ : (relOmegaC f).Derivation' (invImageHom f) ↦ δ.d b) h
  exact ((PresheafOfModulesOfCommRing.Derivation.postcomp_d_apply _ _ b).symm.trans h')

/-- The inverse comparison `Ω_{X/S} ⟶ Ω¹_{X/R}`. -/
noncomputable def omegaInv : stacksOmega f ⟶ relOmega f :=
  ((sheafAdj (X := X)).homEquiv _ _).symm (preInv f)

lemma SO.preCompare_preInv : preCompare f ≫ preInv f = unitOmega f := by
  refine (PresheafOfModulesOfCommRing.DifferentialsConstruction.isUniversal'
    (baseHom f)).postcomp_injective _ _ (PresheafOfModulesOfCommRing.Derivation.ext ?_)
  funext U
  refine AddMonoidHom.ext fun b ↦ ?_
  refine (PresheafOfModulesOfCommRing.Derivation.postcomp_d_apply _ _ b).trans ?_
  refine Eq.trans ?_ (PresheafOfModulesOfCommRing.Derivation.postcomp_d_apply _ _ b).symm
  exact (congrArg ((preInv f).app U).hom (preCompare_d f b)).trans (preInv_d f b)

lemma SO.preInv_omegaCompare :
    preInv f ≫ (forgetMod (X := X)).map (omegaCompare f) = unitStacks f := by
  refine (PresheafOfModulesOfCommRing.DifferentialsConstruction.isUniversal'
    (invImageHom f)).postcomp_injective _ _ (PresheafOfModulesOfCommRing.Derivation.ext ?_)
  funext U
  refine AddMonoidHom.ext fun b ↦ ?_
  refine (PresheafOfModulesOfCommRing.Derivation.postcomp_d_apply _ _ b).trans ?_
  refine Eq.trans ?_ (PresheafOfModulesOfCommRing.Derivation.postcomp_d_apply _ _ b).symm
  have h := congrArg (fun φ ↦ (φ.app U).hom ((dPre f).d b)) (unit_omegaCompare f)
  exact (congrArg _ (preInv_d f b)).trans (h.trans (congrArg _ (preCompare_d f b)))

theorem omegaCompare_omegaInv : omegaCompare f ≫ omegaInv f = 𝟙 _ := by
  apply ((sheafAdj (X := X)).homEquiv _ _).injective
  refine ((sheafAdj (X := X)).homEquiv_naturality_left (preCompare f) (omegaInv f)).trans ?_
  refine (congrArg (preCompare f ≫ ·) (Equiv.apply_symm_apply _ (preInv f))).trans ?_
  exact (preCompare_preInv f).trans ((sheafAdj (X := X)).homEquiv_id (preOmega f)).symm

theorem omegaInv_omegaCompare : omegaInv f ≫ omegaCompare f = 𝟙 _ := by
  apply ((sheafAdj (X := X)).homEquiv _ _).injective
  refine ((sheafAdj (X := X)).homEquiv_naturality_right
    (((sheafAdj (X := X)).homEquiv _ _).symm (preInv f)) (omegaCompare f)).trans ?_
  refine (congrArg (· ≫ (forgetMod (X := X)).map (omegaCompare f))
    (Equiv.apply_symm_apply _ (preInv f))).trans ?_
  exact (preInv_omegaCompare f).trans ((sheafAdj (X := X)).homEquiv_id (stacksPreOmega f)).symm

/-- **Main theorem**: the comparison `Ω¹_{X/R} ⟶ Ω_{X/S}` is an isomorphism in `X.Modules`. -/
theorem isIso_omegaCompare : IsIso (omegaCompare f) :=
  ⟨⟨omegaInv f, omegaCompare_omegaInv f, omegaInv_omegaCompare f⟩⟩

/-- **The sheaf `relOmega f` is the textbook `Ω_{X/S}`** (Stacks 01UM), as sheaves of
`𝒪_X`-modules. -/
noncomputable def relOmegaIsoStacksOmega : relOmega f ≅ stacksOmega f where
  hom := omegaCompare f
  inv := omegaInv f
  hom_inv_id := omegaCompare_omegaInv f
  inv_hom_id := omegaInv_omegaCompare f

/-- The inverse comparison sends the Stacks differential of `b` to `dSheaf f U b`. -/
theorem omegaInv_dStacks (U : X.Opens) (b : Γ(X, U)) :
    ((omegaInv f).val.app (op U)).hom (dStacks f U b) = dSheaf f U b := by
  have h := congrArg (fun φ : relOmega f ⟶ relOmega f ↦ (φ.val.app (op U)).hom (dSheaf f U b))
    (omegaCompare_omegaInv f)
  exact (congrArg ((omegaInv f).val.app (op U)).hom (omegaCompare_dSheaf f U b)).symm.trans h

/-! ## The stalks of `Ω_{X/S}` -/

/-- The stalk of `Ω_{X/S}` at a point. -/
noncomputable abbrev stalkStacksOmega (x : X) : Type u :=
  ↑(TopCat.Presheaf.stalk (C := Ab) (X := X.toPresheafedSpace) (stacksOmega f).val.presheaf x)

/-- The isomorphism `Ω¹_{X/R} ≅ Ω_{X/S}` on the underlying presheaves of abelian groups. -/
noncomputable def SO.relOmegaIsoStacksOmegaAb :
    (relOmega f).val.presheaf ≅ (stacksOmega f).val.presheaf :=
  (PresheafOfModules.toPresheaf _).mapIso ((SheafOfModules.forget _).mapIso
    (relOmegaIsoStacksOmega f))

/-- The stalk map of the inverse comparison, `(Ω_{X/S})_x ≃ (Ω¹_{X/R})_x`. -/
noncomputable def SO.stalkStacksToRel (x : X) : stalkStacksOmega f x ≃+ stalkOmega f x :=
  ((TopCat.Presheaf.stalkFunctor Ab.{u} x).mapIso
    (relOmegaIsoStacksOmegaAb f)).symm.addCommGroupIsoToAddEquiv

lemma SO.stalkStacksToRel_germ (x : X) (U : X.Opens) (hx : x ∈ U)
    (s : (stacksOmega f).val.presheaf.obj (op U)) :
    stalkStacksToRel f x ((TopCat.Presheaf.germ (C := Ab) (X := X.toPresheafedSpace)
        (stacksOmega f).val.presheaf U x hx).hom s) =
      (TopCat.Presheaf.germ (C := Ab) (X := X.toPresheafedSpace) (relOmega f).val.presheaf
        U x hx).hom (((omegaInv f).val.app (op U)).hom s) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx (relOmegaIsoStacksOmegaAb f).inv s

/-- **The stalk formula for `Ω_{X/S}`**: `(Ω_{X/S})_x ≃ Ω[𝒪_{X,x}⁄𝒪_{S,f(x)}]`, additively. -/
noncomputable def stalkStacksOmegaEquiv (x : X) :
    letI := BS.algBaseStalk f x
    stalkStacksOmega f x ≃+ Ω[X.presheaf.stalk x⁄(Spec R).presheaf.stalk (f x)] :=
  letI := BS.algBaseStalk f x
  (stalkStacksToRel f x).trans (BS.stalkOmegaBaseEquiv f x).toAddEquiv

/-- The stalk formula sends the germ of the Stacks differential of `b` to `D` of the germ. -/
theorem stalkStacksOmegaEquiv_germ_dStacks (x : X) (U : X.Opens) (hx : x ∈ U) (b : Γ(X, U)) :
    letI := BS.algBaseStalk f x
    stalkStacksOmegaEquiv f x ((TopCat.Presheaf.germ (C := Ab) (X := X.toPresheafedSpace)
        (stacksOmega f).val.presheaf U x hx).hom (dStacks f U b)) =
      KaehlerDifferential.D ((Spec R).presheaf.stalk (f x)) (X.presheaf.stalk x)
        ((X.presheaf.germ U x hx).hom b) := by
  letI := BS.algBaseStalk f x
  have e := (stalkStacksToRel_germ f x U hx (dStacks f U b)).trans
    (congrArg _ (omegaInv_dStacks f U b))
  exact (congrArg (BS.stalkOmegaBaseEquiv f x) e).trans
    (BS.stalkOmegaBaseEquiv_germ_dSheaf f x U hx b)

end Stacks

end ZInQ.HeightModelM5
