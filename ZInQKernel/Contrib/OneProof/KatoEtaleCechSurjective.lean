module

public import ZInQKernel.Contrib.OneProof.KatoEtaleCechDefs

/-! Surjectivity step of Cartan's criterion (Stacks 03F7): for a short exact sequence
`0 → F₁ → F₂ → F₃ → 0` of abelian sheaves on the small étale site whose first term has exact
Čech complexes on finite affine families over affines, the map `F₂(W) → F₃(W)` is surjective
for every affine étale `W`. The proof lifts a section locally on a finite affine covering family
and corrects the lift by a Čech chase in degrees `0` and `1`. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace ZInQ.Manuscript.RC.KatoSupport

universe u' u

/-! ### Generic Čech complex computations -/

section Generic

variable {C : Type u'} [Category.{u} C] [HasFiniteProducts C] {ι : Type u} (U : ι → C)

/-- The differential of the Čech complex is the alternating sum of the coface maps. -/
theorem cechSurj_d_eq (P : Cᵒᵖ ⥤ AddCommGrpCat.{u}) (n : ℕ) :
    ((cechComplexFunctor U).obj P).d n (n + 1) =
      AlgebraicTopology.AlternatingCofaceMapComplex.objD
        ((FormalCoproduct.cosimplicialObjectFunctor (FormalCoproduct.mk _ U).cech).obj P) n := by
  show (AlgebraicTopology.AlternatingCofaceMapComplex.obj
      ((FormalCoproduct.cosimplicialObjectFunctor (FormalCoproduct.mk _ U).cech).obj P)).d n (n + 1) = _
  delta AlgebraicTopology.AlternatingCofaceMapComplex.obj
  dsimp only [CochainComplex.of]
  rw [CochainComplex.of_d]

theorem cechSurj_aug_δ (P : Cᵒᵖ ⥤ AddCommGrpCat.{u}) {T : C} (hT : IsTerminal T) (i : Fin 2) :
    (cechAugmentation U P hT : P.obj (op T) ⟶
        ((FormalCoproduct.cosimplicialObjectFunctor (FormalCoproduct.mk _ U).cech).obj P).obj
          (SimplexCategory.mk 0)) ≫
      ((FormalCoproduct.cosimplicialObjectFunctor (FormalCoproduct.mk _ U).cech).obj P).δ i =
    Pi.lift (fun _ => P.map (hT.from _).op) := by
  apply Pi.hom_ext
  intro j
  simp only [cechAugmentation, CosimplicialObject.δ, FormalCoproduct.cosimplicialObjectFunctor_obj_map]
  erw [Category.assoc, limit.lift_π, limit.lift_π]
  erw [limit.lift_π_assoc]
  dsimp
  rw [← P.map_comp, ← op_comp]
  congr 2
  apply hT.hom_ext

theorem cechSurj_objD_zero {A : AddCommGrpCat.{u}} (X : CosimplicialObject AddCommGrpCat.{u})
    (a : A ⟶ X.obj (SimplexCategory.mk 0)) (M : A ⟶ X.obj (SimplexCategory.mk (0 + 1)))
    (h : ∀ i : Fin 2, a ≫ X.δ i = M) :
    a ≫ AlgebraicTopology.AlternatingCofaceMapComplex.objD X 0 = 0 := by
  simp only [AlgebraicTopology.AlternatingCofaceMapComplex.objD]
  rw [Preadditive.comp_sum]
  simp only [Preadditive.comp_zsmul, h]
  rw [← Finset.sum_smul]
  simp [Fin.sum_univ_succ]

/-- The augmentation composed with the first Čech differential vanishes. -/
theorem cechSurj_aug_d (P : Cᵒᵖ ⥤ AddCommGrpCat.{u}) {T : C} (hT : IsTerminal T) :
    cechAugmentation U P hT ≫ ((cechComplexFunctor U).obj P).d 0 1 = 0 := by
  rw [cechSurj_d_eq]
  exact cechSurj_objD_zero ((FormalCoproduct.cosimplicialObjectFunctor (FormalCoproduct.mk _ U).cech).obj P)
    (cechAugmentation U P hT) _ (fun i => by exact cechSurj_aug_δ U P hT i)

/-- The factors of the degree `n` Čech cochains. -/
abbrev cechSurj_fam (P : Cᵒᵖ ⥤ AddCommGrpCat.{u}) (n : ℕ) : (Fin (n + 1) → ι) → AddCommGrpCat.{u} :=
  fun i => P.obj (op (∏ᶜ (U ∘ i)))

set_option backward.isDefEq.respectTransparency false in
theorem cechSurj_ext {P : Cᵒᵖ ⥤ AddCommGrpCat.{u}} {n : ℕ} (x y : ((cechComplexFunctor U).obj P).X n)
    (h : ∀ i, Pi.π (cechSurj_fam U P n) i x = Pi.π (cechSurj_fam U P n) i y) : x = y :=
  (Concrete.productEquiv (cechSurj_fam U P n)).injective (funext fun i => by
    rw [Concrete.productEquiv_apply_apply, Concrete.productEquiv_apply_apply]
    exact h i)

set_option backward.isDefEq.respectTransparency false in
theorem cechSurj_π_map {P P' : Cᵒᵖ ⥤ AddCommGrpCat.{u}} (φ : P ⟶ P') (n : ℕ) (i : Fin (n + 1) → ι)
    (x : ((cechComplexFunctor U).obj P).X n) :
    Pi.π (cechSurj_fam U P' n) i (((cechComplexFunctor U).map φ).f n x) =
      φ.app _ (Pi.π (cechSurj_fam U P n) i x) := by
  have h : ((cechComplexFunctor U).map φ).f n ≫ Pi.π (cechSurj_fam U P' n) i =
      Pi.π (cechSurj_fam U P n) i ≫ φ.app _ := by
    exact Pi.map_π (fun i : Fin (n + 1) → ι => φ.app (op (∏ᶜ (U ∘ i)))) i
  exact ConcreteCategory.congr_hom h x

set_option backward.isDefEq.respectTransparency false in
theorem cechSurj_aug_π (P : Cᵒᵖ ⥤ AddCommGrpCat.{u}) {T : C} (hT : IsTerminal T) (i : Fin 1 → ι)
    (s : P.obj (op T)) :
    Pi.π (cechSurj_fam U P 0) i (cechAugmentation U P hT s) = P.map (hT.from _).op s := by
  have h : cechAugmentation U P hT ≫ Pi.π (cechSurj_fam U P 0) i = P.map (hT.from _).op := by
    exact limit.lift_π _ _
  exact ConcreteCategory.congr_hom h s

set_option backward.isDefEq.respectTransparency false in
theorem cechSurj_aug_naturality {P P' : Cᵒᵖ ⥤ AddCommGrpCat.{u}} (φ : P ⟶ P') {T : C}
    (hT : IsTerminal T) (s : P.obj (op T)) :
    ((cechComplexFunctor U).map φ).f 0 (cechAugmentation U P hT s) =
      cechAugmentation U P' hT (φ.app _ s) := by
  refine cechSurj_ext U _ _ (fun i => ?_)
  rw [cechSurj_π_map, cechSurj_aug_π, cechSurj_aug_π]
  exact NatTrans.naturality_apply φ (hT.from (∏ᶜ (U ∘ i))).op s

set_option backward.isDefEq.respectTransparency false in
theorem cechSurj_map_injective {P P' : Cᵒᵖ ⥤ AddCommGrpCat.{u}} (φ : P ⟶ P')
    (h : ∀ V, Function.Injective (φ.app V)) (n : ℕ) :
    Function.Injective (((cechComplexFunctor U).map φ).f n) := fun x y hxy =>
  cechSurj_ext U x y (fun i => h _ (by rw [← cechSurj_π_map, ← cechSurj_π_map, hxy]))

set_option backward.isDefEq.respectTransparency false in
theorem cechSurj_map_exact {P₁ P₂ P₃ : Cᵒᵖ ⥤ AddCommGrpCat.{u}} (φ : P₁ ⟶ P₂) (ψ : P₂ ⟶ P₃)
    (h : ∀ V x, ψ.app V x = 0 → ∃ y, φ.app V y = x) (n : ℕ)
    (x : ((cechComplexFunctor U).obj P₂).X n) (hx : ((cechComplexFunctor U).map ψ).f n x = 0) :
    ∃ y, ((cechComplexFunctor U).map φ).f n y = x := by
  choose y hy using fun i => h _ (Pi.π (cechSurj_fam U P₂ n) i x)
    (by rw [← cechSurj_π_map, hx, map_zero])
  refine ⟨(Concrete.productEquiv (cechSurj_fam U P₁ n)).symm y, cechSurj_ext U _ _ fun i => ?_⟩
  rw [cechSurj_π_map, Concrete.productEquiv_symm_apply_π, hy]

set_option backward.isDefEq.respectTransparency false in
theorem cechSurj_map_comp_zero {P₁ P₂ P₃ : Cᵒᵖ ⥤ AddCommGrpCat.{u}} (φ : P₁ ⟶ P₂) (ψ : P₂ ⟶ P₃)
    (h : ∀ V x, ψ.app V (φ.app V x) = 0) (n : ℕ) (x : ((cechComplexFunctor U).obj P₁).X n) :
    ((cechComplexFunctor U).map ψ).f n (((cechComplexFunctor U).map φ).f n x) = 0 :=
  cechSurj_ext U _ _ fun i => by rw [cechSurj_π_map, cechSurj_π_map, h, map_zero]

set_option backward.isDefEq.respectTransparency false in
/-- Local lifts on the members of the family assemble to a degree `0` cochain lifting the
augmentation of the section. -/
theorem cechSurj_exists_lift {P₂ P₃ : Cᵒᵖ ⥤ AddCommGrpCat.{u}} (ψ : P₂ ⟶ P₃) {T : C}
    (hT : IsTerminal T) (s : P₃.obj (op T)) (t : ∀ a, P₂.obj (op (U a)))
    (ht : ∀ a, ψ.app _ (t a) = P₃.map (hT.from (U a)).op s) :
    ∃ x : ((cechComplexFunctor U).obj P₂).X 0,
      ((cechComplexFunctor U).map ψ).f 0 x = cechAugmentation U P₃ hT s := by
  refine ⟨(Concrete.productEquiv (cechSurj_fam U P₂ 0)).symm
    (fun i => P₂.map (Pi.π (U ∘ i) 0).op (t (i 0))), cechSurj_ext U _ _ fun i => ?_⟩
  rw [cechSurj_π_map, Concrete.productEquiv_symm_apply_π, cechSurj_aug_π,
    NatTrans.naturality_apply]
  erw [ht (i 0)]
  have e : P₃.map (hT.from (∏ᶜ (U ∘ i))).op =
      P₃.map (hT.from (U (i 0))).op ≫ P₃.map (Pi.π (U ∘ i) 0).op := by
    rw [← P₃.map_comp, ← op_comp]
    congr 2
    apply hT.hom_ext
  rw [e]
  rfl

end Generic

/-! ### The abstract chase -/

theorem cechSurj_chase {K₁ K₂ K₃ : CochainComplex AddCommGrpCat.{u} ℕ} (α : K₁ ⟶ K₂) (β : K₂ ⟶ K₃)
    {A₂ A₃ : AddCommGrpCat.{u}} (aug₂ : A₂ ⟶ K₂.X 0) (aug₃ : A₃ ⟶ K₃.X 0) (γ : A₂ ⟶ A₃)
    (hnat : ∀ r, β.f 0 (aug₂ r) = aug₃ (γ r))
    (haug₃d : ∀ s, K₃.d 0 1 (aug₃ s) = 0)
    (hinj : Function.Injective (α.f 2))
    (hex : ∀ x, β.f 1 x = 0 → ∃ y, α.f 1 y = x)
    (hzero : ∀ x, β.f 0 (α.f 0 x) = 0)
    (h₁ : K₁.ExactAt 1)
    (haug₂ : ∀ x, K₂.d 0 1 x = 0 → ∃ y, aug₂ y = x)
    (hmono₃ : Function.Injective aug₃)
    (s : A₃) (t : K₂.X 0) (ht : β.f 0 t = aug₃ s) : ∃ r, γ r = s := by
  have e₁ : β.f 1 (K₂.d 0 1 t) = 0 := by
    rw [← ConcreteCategory.comp_apply, ← β.comm, ConcreteCategory.comp_apply, ht, haug₃d]
  obtain ⟨x, hx⟩ := hex _ e₁
  have e₂ : K₁.d 1 2 x = 0 := hinj (by
    rw [map_zero, ← ConcreteCategory.comp_apply, ← α.comm, ConcreteCategory.comp_apply, hx,
      ← ConcreteCategory.comp_apply, K₂.d_comp_d]
    rfl)
  obtain ⟨g, hg⟩ := (ShortComplex.ab_exact_iff _).1
    ((K₁.exactAt_iff' 0 1 2 (by simp) (by simp)).1 h₁) x e₂
  have hg' : K₁.d 0 1 g = x := hg
  have e₃ : K₂.d 0 1 (t - α.f 0 g) = 0 := by
    rw [map_sub, ← ConcreteCategory.comp_apply (α.f 0), α.comm, ConcreteCategory.comp_apply, hg',
      hx, sub_self]
  obtain ⟨r, hr⟩ := haug₂ _ e₃
  refine ⟨r, hmono₃ ?_⟩
  rw [← hnat, hr, map_sub, ht, hzero, sub_zero]

/-! ### Sections of a short exact sequence of sheaves are left exact -/

theorem cechSurj_sections_zero {Y : Scheme.{u}}
    (S : ShortComplex (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})) (V : Y.Etale) (x) :
    S.g.hom.app (op V) (S.f.hom.app (op V) x) = 0 := by
  let F := sheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{u} ⋙
    (evaluation _ AddCommGrpCat.{u}).obj (op V)
  have h := ConcreteCategory.congr_hom (S.map F).zero x
  exact h

theorem cechSurj_sections_exact {Y : Scheme.{u}}
    {S : ShortComplex (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})} (hS : S.ShortExact)
    (V : Y.Etale) :
    Function.Injective (S.f.hom.app (op V)) ∧
      ∀ x, S.g.hom.app (op V) x = 0 → ∃ y, S.f.hom.app (op V) y = x := by
  let F := sheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{u} ⋙
    (evaluation _ AddCommGrpCat.{u}).obj (op V)
  have hmono : Mono S.f := hS.mono_f
  have hex := hS.exact.map_of_mono_of_preservesKernel F hmono inferInstance
  have hm : Mono (F.map S.f) := inferInstance
  exact ⟨(AddCommGrpCat.mono_iff_injective _).1 hm, (ShortComplex.ab_exact_iff _).1 hex⟩

/-! ### Comparison maps to `W` -/

section Etale

variable {Y : Scheme.{u}} (W : Y.Etale)

/-- An étale `W.left`-scheme, viewed over `Y`, maps to `W` by its structure morphism. -/
def cechSurj_ρ (V : W.left.Etale) : (etalePostcompose W.hom).obj V ⟶ W :=
  MorphismProperty.Over.homMk V.hom rfl trivial

theorem cechSurj_ρ_comp {V V' : W.left.Etale} (h : V ⟶ V') :
    (etalePostcompose W.hom).map h ≫ cechSurj_ρ W V' = cechSurj_ρ W V := by
  apply MorphismProperty.Over.Hom.ext
  exact MorphismProperty.Over.w h

theorem cechSurj_σ_w₀ :
    (terminal.from (Scheme.Etale.mk (𝟙 W.left))).left ≫ (⊤_ W.left.Etale).hom = 𝟙 W.left :=
  MorphismProperty.Over.w (terminal.from (Scheme.Etale.mk (𝟙 W.left)))

set_option backward.isDefEq.respectTransparency false in
theorem cechSurj_σ_w :
    (terminal.from (Scheme.Etale.mk (𝟙 W.left))).left ≫
      ((etalePostcompose W.hom).obj (⊤_ W.left.Etale)).hom = W.hom := by
  have e : ((etalePostcompose W.hom).obj (⊤_ W.left.Etale)).hom = (⊤_ W.left.Etale).hom ≫ W.hom := rfl
  rw [e, ← Category.assoc, cechSurj_σ_w₀]
  exact Category.id_comp _

/-- A section of the comparison map for the terminal object of `W.left.Etale`. -/
def cechSurj_σ : W ⟶ (etalePostcompose W.hom).obj (⊤_ W.left.Etale) :=
  MorphismProperty.Over.homMk (terminal.from (Scheme.Etale.mk (𝟙 W.left))).left (cechSurj_σ_w W) trivial

theorem cechSurj_σ_ρ : cechSurj_σ W ≫ cechSurj_ρ W (⊤_ W.left.Etale) = 𝟙 W := by
  apply MorphismProperty.Over.Hom.ext
  exact cechSurj_σ_w₀ W

end Etale

/-! ### The surjectivity step -/

theorem etale_surjective_of_cechAcyclic {Y : Scheme.{u}}
    {S : ShortComplex (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})} (hS : S.ShortExact)
    (h₁ : EtaleCechAcyclic S.X₁)
    (hrefine : ∀ (W : Y.Etale) [IsAffine W.left] (S : Sieve W) (_ : S ∈ Y.smallEtaleTopology W),
      ∃ (ι : Type u) (_ : Finite ι) (U : ι → W.left.Etale),
      (∀ a, IsAffine (U a).left) ∧
      Sieve.ofArrows U (fun a => terminal.from (U a)) ∈ W.left.smallEtaleTopology (⊤_ W.left.Etale) ∧
      ∀ a, S.arrows (MorphismProperty.Over.homMk (U a).hom rfl trivial :
        (etalePostcompose W.hom).obj (U a) ⟶ W))
    (haug : ∀ (W : Y.Etale) {ι : Type u} (U : ι → W.left.Etale)
      (_hU : Sieve.ofArrows U (fun a => terminal.from (U a)) ∈
        W.left.smallEtaleTopology (⊤_ W.left.Etale))
      (F : Sheaf W.left.smallEtaleTopology AddCommGrpCat.{u}),
      Mono (cechAugmentation U F.obj terminalIsTerminal) ∧
      ∀ x : ((cechComplexFunctor U).obj F.obj).X 0, ((cechComplexFunctor U).obj F.obj).d 0 1 x = 0 →
        ∃ y, cechAugmentation U F.obj terminalIsTerminal y = x) :
    ∀ W : Y.Etale, IsAffine W.left → Function.Surjective (S.g.hom.app (op W)) := by
  intro W hW s
  have hepi : Epi S.g := hS.epi_g
  have hls : Presheaf.IsLocallySurjective Y.smallEtaleTopology S.g.hom :=
    (Sheaf.isLocallySurjective_iff_epi' (φ := S.g)).2 hepi
  have hmem := Presheaf.imageSieve_mem Y.smallEtaleTopology S.g.hom s
  have : IsAffine W.left := hW
  obtain ⟨ι, hfin, U, hUaff, hUcov, hUarr⟩ := hrefine W _ hmem
  choose t ht using hUarr
  let R := etaleOrdinaryRestriction W.hom AddCommGrpCat.{u}
  let T := ⊤_ W.left.Etale
  let s₀ : (R.obj S.X₃).obj.obj (op T) := S.X₃.obj.map (cechSurj_ρ W T).op s
  have hlift : ∀ a, (R.map S.g).hom.app (op (U a)) (t a) =
      (R.obj S.X₃).obj.map (terminalIsTerminal.from (U a)).op s₀ := by
    intro a
    have h1 : (R.map S.g).hom.app (op (U a)) (t a) = S.X₃.obj.map (cechSurj_ρ W (U a)).op s :=
      ht a
    rw [h1]
    show _ = S.X₃.obj.map ((etalePostcompose W.hom).map (terminalIsTerminal.from (U a))).op
      (S.X₃.obj.map (cechSurj_ρ W T).op s)
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, cechSurj_ρ_comp]
  obtain ⟨x, hx⟩ := cechSurj_exists_lift U (R.map S.g).hom terminalIsTerminal s₀ t hlift
  have hsec := fun V : W.left.Etale => cechSurj_sections_exact hS ((etalePostcompose W.hom).obj V)
  obtain ⟨r, hr⟩ := cechSurj_chase ((cechComplexFunctor U).map (R.map S.f).hom)
    ((cechComplexFunctor U).map (R.map S.g).hom)
    (cechAugmentation U (R.obj S.X₂).obj terminalIsTerminal)
    (cechAugmentation U (R.obj S.X₃).obj terminalIsTerminal)
    ((R.map S.g).hom.app (op T))
    (cechSurj_aug_naturality U _ _)
    (fun s => by rw [← ConcreteCategory.comp_apply, cechSurj_aug_d]; rfl)
    (cechSurj_map_injective U _ (fun V => (hsec V.unop).1) 2)
    (cechSurj_map_exact U _ _ (fun V => (hsec V.unop).2) 1)
    (cechSurj_map_comp_zero U _ _
      (fun V x => cechSurj_sections_zero S ((etalePostcompose W.hom).obj V.unop) x) 0)
    (h₁ W hW ι U hUaff 1 le_rfl)
    ((haug W U hUcov (R.obj S.X₂)).2)
    ((AddCommGrpCat.mono_iff_injective _).1 (haug W U hUcov (R.obj S.X₃)).1)
    s₀ x hx
  refine ⟨S.X₂.obj.map (cechSurj_σ W).op r, ?_⟩
  refine (NatTrans.naturality_apply S.g.hom (cechSurj_σ W).op r).trans ?_
  have hr' : S.g.hom.app _ r = S.X₃.obj.map (cechSurj_ρ W T).op s := hr
  have e : S.X₃.obj.map (cechSurj_ρ W T).op ≫ S.X₃.obj.map (cechSurj_σ W).op = 𝟙 _ := by
    rw [← Functor.map_comp, ← op_comp, cechSurj_σ_ρ, op_id]
    exact S.X₃.obj.map_id _
  refine (congrArg (S.X₃.obj.map (cechSurj_σ W).op) hr').trans ?_
  exact ConcreteCategory.congr_hom e s

end ZInQ.Manuscript.RC.KatoSupport
