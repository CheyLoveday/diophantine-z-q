module

public import ZInQKernel.Contrib.OneProof.KatoEtaleCechDefs
public import Mathlib.Algebra.Category.Grp.Zero

/-! Čech complexes of injective abelian presheaves are exact in positive degrees
(in the style of Stacks 03AZ), and the underlying presheaf of an injective abelian sheaf is
injective.

Let `U : ι → C` be a family of objects of a category with finite products and `P` an injective
abelian presheaf. Writing `K_m` for the free abelian presheaf on
`W ↦ Σ (i : Fin (m+1) → ι), (W ⟶ ∏ U ∘ i)`, the Čech complex of `P` is `Hom(K_•, P)`, where
`K_•` is the alternating face complex of a simplicial abelian presheaf. Evaluated at `W`, this
simplicial object is the free abelian group on the Čech nerve of the set
`S_W = Σ a, (W ⟶ U a)`, which has an extra degeneracy when `S_W` is nonempty and vanishes
otherwise; hence `K_•` is exact in positive degrees, and `Hom(-, P)` preserves this exactness
because `P` is injective.

For the second statement, the inclusion of sheaves into presheaves is right adjoint to
sheafification, which is left exact and hence preserves monomorphisms. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace ZInQ.Manuscript.RC.KatoSupport

universe w v u' u

/-- The simplicial set `[n] ↦ (Fin (n+1) → S)`. -/
def cechInj_powerObj (S : Type v) : SimplicialObject (Type v) where
  obj n := ToType n.unop → S
  map f := TypeCat.ofHom fun x => x ∘ f.unop.toOrderHom

def cechInj_powerAug (S : Type v) : SimplicialObject.Augmented (Type v) :=
  (cechInj_powerObj S).augmentOfIsTerminal Types.isTerminalPUnit

set_option backward.isDefEq.respectTransparency false in
def cechInj_powerExtraDegeneracy (S : Type v) (s₀ : S) :
    (cechInj_powerAug S).ExtraDegeneracy where
  s' := TypeCat.ofHom fun _ _ => s₀
  s n := TypeCat.ofHom fun (x : Fin (n + 1) → S) => (Matrix.vecCons s₀ x : Fin (n + 2) → S)
  s'_comp_ε := Types.isTerminalPUnit.hom_ext _ _
  s₀_comp_δ₁ := by
    refine ConcreteCategory.hom_ext _ _ fun (x : Fin 1 → S) => ?_
    change Matrix.vecCons s₀ x ∘ (SimplexCategory.δ (1 : Fin 2)).toOrderHom = fun _ => s₀
    funext j
    fin_cases j
    rfl
  s_comp_δ₀ n := by
    refine ConcreteCategory.hom_ext _ _ fun (x : Fin (n + 1) → S) => ?_
    change Matrix.vecCons s₀ x ∘ (SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom = x
    funext j
    simp [SimplexCategory.δ]
  s_comp_δ n i := by
    refine ConcreteCategory.hom_ext _ _ fun (x : Fin (n + 2) → S) => ?_
    change Matrix.vecCons s₀ x ∘ (SimplexCategory.δ i.succ).toOrderHom =
      Matrix.vecCons s₀ (x ∘ (SimplexCategory.δ i).toOrderHom)
    funext j
    cases j using Fin.cases <;> simp [SimplexCategory.δ]
  s_comp_σ n i := by
    refine ConcreteCategory.hom_ext _ _ fun (x : Fin (n + 1) → S) => ?_
    change Matrix.vecCons s₀ x ∘ (SimplexCategory.σ i.succ).toOrderHom =
      Matrix.vecCons s₀ (x ∘ (SimplexCategory.σ i).toOrderHom)
    funext j
    cases j using Fin.cases <;> simp [SimplexCategory.σ]


section
variable {C : Type u'} [Category.{v} C] [HasFiniteProducts C] {ι : Type v} (U : ι → C)

abbrev cechInj_E : SimplicialObject (FormalCoproduct.{v} C) := (FormalCoproduct.mk _ U).cech

abbrev cechInj_Z (W : C) : SimplicialObject (Type v) :=
  cechInj_E U ⋙ coyoneda.obj (op ((FormalCoproduct.incl C).obj W))

def cechInj_S (W : C) : Type v := Σ a : ι, (W ⟶ U a)

def cechInj_ZEquiv (W : C) (n : SimplexCategoryᵒᵖ) :
    ((FormalCoproduct.incl C).obj W ⟶ (cechInj_E U).obj n) ≃ (ToType n.unop → cechInj_S U W) where
  toFun g k := ⟨g.f PUnit.unit k, g.φ PUnit.unit ≫ Pi.π _ k⟩
  invFun x := FormalCoproduct.Hom.fromIncl (fun k => (x k).1) (Pi.lift fun k => (x k).2)
  left_inv g := by
    conv_rhs => rw [← g.fromIncl_asSigma]
    change FormalCoproduct.Hom.fromIncl _ _ =
      FormalCoproduct.Hom.fromIncl (g.f PUnit.unit) (g.φ PUnit.unit)
    congr 1
    exact Pi.hom_ext _ _ (fun k => Pi.lift_comp_π _ _)
  right_inv x := funext fun k => Sigma.ext rfl (heq_of_eq (Pi.lift_comp_π (fun k => (x k).2) k))

def cechInj_ZIso (W : C) : cechInj_Z U W ≅ cechInj_powerObj (cechInj_S U W) :=
  NatIso.ofComponents (fun n => (cechInj_ZEquiv U W n).toIso) (fun f => by
    refine ConcreteCategory.hom_ext _ _ fun g => ?_
    funext k
    refine Sigma.ext rfl (heq_of_eq ?_)
    change (g.φ PUnit.unit ≫ Pi.lift (fun b => Pi.π _ (f.unop.toOrderHom b))) ≫ Pi.π _ k =
      g.φ PUnit.unit ≫ Pi.π _ (f.unop.toOrderHom k)
    rw [Category.assoc]
    exact congrArg _ (Pi.lift_comp_π _ _))

def cechInj_ZAugIso (W : C) :
    (cechInj_Z U W).augmentOfIsTerminal Types.isTerminalPUnit ≅
      cechInj_powerAug (cechInj_S U W) :=
  Comma.isoMk (cechInj_ZIso U W) (Iso.refl _)
    (NatTrans.ext (funext fun _ => Types.isTerminalPUnit.hom_ext _ _))

theorem cechInj_ZFree_exactAt (W : C) (m : ℕ) :
    ((AlgebraicTopology.alternatingFaceMapComplex AddCommGrpCat.{v}).obj
      (cechInj_Z U W ⋙ AddCommGrpCat.free)).ExactAt (m + 1) := by
  by_cases h : Nonempty (cechInj_S U W)
  · obtain ⟨s₀⟩ := h
    let ed := ((cechInj_powerExtraDegeneracy _ s₀).ofIso (cechInj_ZAugIso U W).symm).map
      AddCommGrpCat.free
    exact (exactAt_iff_of_quasiIsoAt ed.homotopyEquiv.hom (m + 1)).2
      (HomologicalComplex.exactAt_single_obj _ _ _ _ (by omega))
  · rw [not_nonempty_iff] at h
    rw [HomologicalComplex.exactAt_iff]
    apply ShortComplex.exact_of_isZero_X₂
    have : IsEmpty ((FormalCoproduct.incl C).obj W ⟶ (cechInj_E U).obj (op (SimplexCategory.mk (m + 1)))) :=
      ⟨fun g => h.elim (cechInj_ZEquiv U W _ g 0)⟩
    have : Subsingleton (FreeAbelianGroup
        ((FormalCoproduct.incl C).obj W ⟶ (cechInj_E U).obj (op (SimplexCategory.mk (m + 1))))) := by
      refine ⟨fun x y => ?_⟩
      have h0 : ∀ z : FreeAbelianGroup
          ((FormalCoproduct.incl C).obj W ⟶ (cechInj_E U).obj (op (SimplexCategory.mk (m + 1)))), z = 0 := fun z =>
        FreeAbelianGroup.induction_on z rfl (fun a => isEmptyElim a) (fun a => isEmptyElim a)
          (fun _ _ h1 h2 => by rw [h1, h2, add_zero])
      rw [h0 x, h0 y]
    exact @AddCommGrpCat.isZero_of_subsingleton _ this

end


section
variable {C : Type u'} [Category.{v} C]

/-- The free abelian presheaf on `W ↦ (incl W ⟶ X)`, functorial in the formal coproduct `X`. -/
def cechInj_K₀ : FormalCoproduct.{v} C ⥤ (Cᵒᵖ ⥤ AddCommGrpCat.{v}) :=
  yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj (FormalCoproduct.incl C).op ⋙
    (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free

lemma cechInj_K₀_map_of {X Y : FormalCoproduct.{v} C} (h : X ⟶ Y) (W : Cᵒᵖ)
    (g : (FormalCoproduct.incl C).obj (unop W) ⟶ X) :
    (cechInj_K₀.map h).app W (FreeAbelianGroup.of g) = FreeAbelianGroup.of (g ≫ h) :=
  FreeAbelianGroup.map_of_apply _

lemma cechInj_K₀_obj_map_of (X : FormalCoproduct.{v} C) {W W' : Cᵒᵖ} (h : W ⟶ W')
    (g : (FormalCoproduct.incl C).obj (unop W) ⟶ X) :
    (cechInj_K₀.obj X).map h (FreeAbelianGroup.of g) =
      FreeAbelianGroup.of ((FormalCoproduct.incl C).map h.unop ≫ g) :=
  FreeAbelianGroup.map_of_apply _

lemma cechInj_free_hom_ext {T : Type v} {B : AddCommGrpCat.{v}}
    {f g : AddCommGrpCat.free.obj T ⟶ B}
    (h : ∀ t, f (FreeAbelianGroup.of t) = g (FreeAbelianGroup.of t)) : f = g :=
  AddCommGrpCat.hom_ext (FreeAbelianGroup.lift_ext _ _ h)

lemma cechInj_K₀_hom_ext {X : FormalCoproduct.{v} C} {W : Cᵒᵖ} {B : AddCommGrpCat.{v}}
    {f f' : (cechInj_K₀.obj X).obj W ⟶ B}
    (h : ∀ g : (FormalCoproduct.incl C).obj (unop W) ⟶ X,
      f (FreeAbelianGroup.of g) = f' (FreeAbelianGroup.of g)) : f = f' :=
  cechInj_free_hom_ext h

theorem cechInj_exact_of_evaluation {S : ShortComplex (Cᵒᵖ ⥤ AddCommGrpCat.{v})}
    (h : ∀ W : C, (S.map ((evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op W))).Exact) : S.Exact := by
  rw [ShortComplex.exact_iff_isZero_homology]
  refine Functor.isZero _ (fun W => ?_)
  exact ((ShortComplex.exact_iff_isZero_homology _).1 (h (unop W))).of_iso (S.mapHomologyIso ((evaluation _ _).obj W)).symm

/-- The element of a product of abelian groups given by a family of elements. -/
def cechInj_toProd {J : Type v} (Z : J → AddCommGrpCat.{v}) :
    AddCommGrpCat.of (∀ j, Z j) ⟶ ∏ᶜ Z :=
  Pi.lift fun j => AddCommGrpCat.ofHom (Pi.evalAddMonoidHom (fun j => Z j) j)

lemma cechInj_π_toProd {J : Type v} (Z : J → AddCommGrpCat.{v}) (x : ∀ j, Z j) (j : J) :
    Pi.π Z j (cechInj_toProd Z x) = x j := by
  simp [cechInj_toProd]

lemma cechInj_prod_ext {J : Type v} (Z : J → AddCommGrpCat.{v}) (x y : ↑(∏ᶜ Z))
    (h : ∀ j, Pi.π Z j x = Pi.π Z j y) : x = y :=
  Concrete.limit_ext _ x y (fun ⟨j⟩ => h j)

variable (P : Cᵒᵖ ⥤ AddCommGrpCat.{v})

/-- Components of `cechInj_alphaFun`. -/
def cechInj_alphaApp (X : FormalCoproduct.{v} C)
    (c : ↑(((FormalCoproduct.evalOp C AddCommGrpCat.{v}).obj P).obj (op X))) (W : Cᵒᵖ) :
    (cechInj_K₀.obj X).obj W ⟶ P.obj W :=
  AddCommGrpCat.ofHom (FreeAbelianGroup.lift
    fun g : (FormalCoproduct.incl C).obj (unop W) ⟶ X =>
      P.map (g.φ PUnit.unit).op (Pi.π (fun i => P.obj (op (X.obj i))) (g.f PUnit.unit) c))

lemma cechInj_alphaApp_of (X : FormalCoproduct.{v} C)
    (c : ↑(((FormalCoproduct.evalOp C AddCommGrpCat.{v}).obj P).obj (op X))) (W : Cᵒᵖ)
    (g : (FormalCoproduct.incl C).obj (unop W) ⟶ X) :
    cechInj_alphaApp P X c W (FreeAbelianGroup.of g) =
      P.map (g.φ PUnit.unit).op (Pi.π (fun i => P.obj (op (X.obj i))) (g.f PUnit.unit) c) :=
  FreeAbelianGroup.lift_apply_of _ _

set_option backward.isDefEq.respectTransparency false in
/-- A family of sections over the components of `X` gives a morphism from the free abelian
presheaf of `X` to `P`. -/
def cechInj_alphaFun (X : FormalCoproduct.{v} C)
    (c : ↑(((FormalCoproduct.evalOp C AddCommGrpCat.{v}).obj P).obj (op X))) :
    cechInj_K₀.obj X ⟶ P where
  app W := cechInj_alphaApp P X c W
  naturality W W' h := by
    refine cechInj_free_hom_ext (fun g => ?_)
    rw [AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply]
    erw [cechInj_K₀_obj_map_of, cechInj_alphaApp_of, cechInj_alphaApp_of]
    change P.map (h.unop ≫ g.φ PUnit.unit).op _ = _
    rw [op_comp, Functor.map_comp, AddCommGrpCat.comp_apply]
    rfl

lemma cechInj_incl_comp_fromIncl {W : C} {X : FormalCoproduct.{v} C}
    (g : (FormalCoproduct.incl C).obj W ⟶ X) :
    (FormalCoproduct.incl C).map (g.φ PUnit.unit) ≫
      FormalCoproduct.Hom.fromIncl (g.f PUnit.unit) (𝟙 _) = g := by
  conv_rhs => rw [← g.fromIncl_asSigma]
  change FormalCoproduct.Hom.fromIncl (g.f PUnit.unit) (g.φ PUnit.unit ≫ 𝟙 _) =
    FormalCoproduct.Hom.fromIncl (g.f PUnit.unit) (g.φ PUnit.unit)
  rw [Category.comp_id]

/-- Inverse of `cechInj_alphaFun`. -/
def cechInj_alphaInv (X : FormalCoproduct.{v} C) (β : cechInj_K₀.obj X ⟶ P) :
    ↑(((FormalCoproduct.evalOp C AddCommGrpCat.{v}).obj P).obj (op X)) :=
  cechInj_toProd _ (fun i => β.app (op (X.obj i))
    (FreeAbelianGroup.of (FormalCoproduct.Hom.fromIncl i (𝟙 _))))

set_option backward.isDefEq.respectTransparency false in
/-- Sections of `P` over a formal coproduct are morphisms from its free abelian presheaf. -/
def cechInj_alpha (X : FormalCoproduct.{v} C) :
    ↑(((FormalCoproduct.evalOp C AddCommGrpCat.{v}).obj P).obj (op X)) ≃+
      (cechInj_K₀.obj X ⟶ P) where
  toFun := cechInj_alphaFun P X
  invFun := cechInj_alphaInv P X
  left_inv c := cechInj_prod_ext _ _ _ (fun i => by
    rw [cechInj_alphaInv, cechInj_π_toProd]
    change cechInj_alphaApp P X c _ _ = _
    rw [cechInj_alphaApp_of]
    change P.map (𝟙 _).op _ = _
    rw [op_id, P.map_id]
    rfl)
  right_inv β := by
    ext W : 2
    refine cechInj_free_hom_ext (fun g => ?_)
    change cechInj_alphaApp P X _ W _ = _
    rw [cechInj_alphaApp_of, cechInj_alphaInv, cechInj_π_toProd, ← AddCommGrpCat.comp_apply,
      ← β.naturality, AddCommGrpCat.comp_apply]
    erw [cechInj_K₀_obj_map_of]
    congr 2
    exact cechInj_incl_comp_fromIncl g
  map_add' c d := by
    ext W : 2
    refine cechInj_free_hom_ext (fun g => ?_)
    rw [NatTrans.app_add, AddCommGrpCat.hom_add_apply]
    change cechInj_alphaApp P X _ W _ = cechInj_alphaApp P X _ W _ + cechInj_alphaApp P X _ W _
    rw [cechInj_alphaApp_of, cechInj_alphaApp_of, cechInj_alphaApp_of, map_add, map_add]

lemma cechInj_evalOp_map_π {X Y : FormalCoproduct.{v} C} (h : X ⟶ Y)
    (y : ↑(((FormalCoproduct.evalOp C AddCommGrpCat.{v}).obj P).obj (op Y))) (i : X.I) :
    Pi.π (fun i => P.obj (op (X.obj i))) i
      (((FormalCoproduct.evalOp C AddCommGrpCat.{v}).obj P).map h.op y) =
      P.map (h.φ i).op (Pi.π (fun j => P.obj (op (Y.obj j))) (h.f i) y) := by
  exact ConcreteCategory.congr_hom
    (Pi.lift_comp_π (fun j => Pi.π (fun j => P.obj (op (Y.obj j))) (h.f j) ≫ P.map (h.φ j).op) i) y

lemma cechInj_alpha_naturality {X Y : FormalCoproduct.{v} C} (h : X ⟶ Y)
    (y : ↑(((FormalCoproduct.evalOp C AddCommGrpCat.{v}).obj P).obj (op Y))) :
    cechInj_alpha P X (((FormalCoproduct.evalOp C AddCommGrpCat.{v}).obj P).map h.op y) =
      cechInj_K₀.map h ≫ cechInj_alpha P Y y := by
  ext W : 2
  refine cechInj_K₀_hom_ext (fun g => ?_)
  change cechInj_alphaApp P X _ W (FreeAbelianGroup.of g) =
    cechInj_alphaApp P Y y W ((cechInj_K₀.map h).app W (FreeAbelianGroup.of g))
  rw [cechInj_K₀_map_of, cechInj_alphaApp_of, cechInj_alphaApp_of, cechInj_evalOp_map_π]
  exact (ConcreteCategory.congr_hom
    (P.map_comp (h.φ (g.f PUnit.unit)).op (g.φ PUnit.unit).op) _).symm

end


section
variable {C : Type u'} [Category.{v} C] [HasFiniteProducts C] {ι : Type v} (U : ι → C)

/-- The simplicial abelian presheaf whose alternating face complex computes the Čech complex by
applying `Hom(-, P)`. -/
abbrev cechInj_K : SimplicialObject (Cᵒᵖ ⥤ AddCommGrpCat.{v}) := cechInj_E U ⋙ cechInj_K₀

theorem cechInj_K_exact (m : ℕ) :
    (((AlgebraicTopology.alternatingFaceMapComplex _).obj (cechInj_K U)).sc'
      (m + 2) (m + 1) m).Exact := by
  apply cechInj_exact_of_evaluation
  intro W
  have h := cechInj_ZFree_exactAt U W m
  rw [HomologicalComplex.exactAt_iff' _ (m + 2) (m + 1) m (by simp) (by simp)] at h
  have e := Functor.congr_obj (AlgebraicTopology.map_alternatingFaceMapComplex
    ((evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op W))) (cechInj_K U)
  simp only [Functor.comp_obj] at e
  change ((((evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op W)).mapHomologicalComplex _).obj
    ((AlgebraicTopology.alternatingFaceMapComplex _).obj (cechInj_K U))).sc'
      (m + 2) (m + 1) m |>.Exact
  rw [e]
  exact h

/-- Evaluation at an element, as an additive map on morphisms. -/
def cechInj_evalAt {M N : AddCommGrpCat.{v}} (x : M) : (M ⟶ N) →+ N where
  toFun f := f x
  map_zero' := rfl
  map_add' _ _ := rfl

lemma cechInj_sum_apply {M N : AddCommGrpCat.{v}} {J : Type} (s : Finset J) (f : J → (M ⟶ N))
    (x : M) : (∑ j ∈ s, f j) x = ∑ j ∈ s, f j x :=
  map_sum (cechInj_evalAt x) f s

lemma cechInj_zsmul_apply {M N : AddCommGrpCat.{v}} (k : ℤ) (f : M ⟶ N) (x : M) :
    (k • f) x = k • f x :=
  map_zsmul (cechInj_evalAt x) k f

variable (P : Cᵒᵖ ⥤ AddCommGrpCat.{v})

lemma cechInj_d_compat (n : ℕ)
    (y : ↑(((FormalCoproduct.evalOp C AddCommGrpCat.{v}).obj P).obj
      (op ((cechInj_E U).obj (op (SimplexCategory.mk n)))))) :
    cechInj_alpha P ((cechInj_E U).obj (op (SimplexCategory.mk (n + 1))))
      (((cechComplexFunctor U).obj P).d n (n + 1) y) =
    ((AlgebraicTopology.alternatingFaceMapComplex _).obj (cechInj_K U)).d (n + 1) n ≫
      cechInj_alpha P ((cechInj_E U).obj (op (SimplexCategory.mk n))) y := by
  have h0 : ((cechComplexFunctor U).obj P).d n (n + 1) = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
      ((FormalCoproduct.evalOp C AddCommGrpCat.{v}).obj P).map ((cechInj_E U).δ i).op := by
    change (AlgebraicTopology.AlternatingCofaceMapComplex.obj _).d n (n + 1) = _
    exact (CochainComplex.of_d (α := ℕ) _ (AlgebraicTopology.AlternatingCofaceMapComplex.objD _) n).trans rfl
  have hd : ((cechComplexFunctor U).obj P).d n (n + 1) y = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
      ((FormalCoproduct.evalOp C AddCommGrpCat.{v}).obj P).map ((cechInj_E U).δ i).op y := by
    rw [h0]
    exact (map_sum (cechInj_evalAt (N := ((FormalCoproduct.evalOp C AddCommGrpCat.{v}).obj P).obj
      (op ((cechInj_E U).obj (op (SimplexCategory.mk (n + 1)))))) y) _ _).trans
      (Finset.sum_congr rfl fun i _ => map_zsmul (cechInj_evalAt y) _ _)
  have hd' : ((AlgebraicTopology.alternatingFaceMapComplex _).obj (cechInj_K U)).d (n + 1) n =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • cechInj_K₀.map ((cechInj_E U).δ i) := by
    rw [AlgebraicTopology.alternatingFaceMapComplex_obj_d,
      AlgebraicTopology.AlternatingFaceMapComplex.objD]
    rfl
  rw [hd, hd', Preadditive.sum_comp, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_zsmul, Preadditive.zsmul_comp, cechInj_alpha_naturality]

end

theorem cechComplex_exactAt_of_injective {C : Type u'} [Category.{v} C] [HasFiniteProducts C]
    {ι : Type v} (U : ι → C) (P : Cᵒᵖ ⥤ AddCommGrpCat.{v}) [Injective P] (n : ℕ) (hn : 1 ≤ n) :
    ((cechComplexFunctor U).obj P).ExactAt n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [HomologicalComplex.exactAt_iff' _ m (m + 1) (m + 2) (by simp) (by simp),
    ShortComplex.ab_exact_iff]
  intro x hx
  have hex := cechInj_K_exact U m
  have ha : ((AlgebraicTopology.alternatingFaceMapComplex _).obj (cechInj_K U)).d (m + 1 + 1)
      (m + 1) ≫ cechInj_alpha P ((cechInj_E U).obj (op (SimplexCategory.mk (m + 1)))) x = 0 := by
    rw [← cechInj_d_compat U P (m + 1) x]
    erw [hx]
    exact map_zero _
  refine ⟨(cechInj_alpha P ((cechInj_E U).obj (op (SimplexCategory.mk m)))).symm
    (hex.descToInjective _ ha), (cechInj_alpha P _).injective ?_⟩
  erw [cechInj_d_compat U P m]
  rw [AddEquiv.apply_symm_apply]
  exact hex.comp_descToInjective _ ha

theorem injective_sheaf_obj {C : Type u'} [Category.{v} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{v}] (I : Sheaf J AddCommGrpCat.{v}) [Injective I] :
    Injective I.obj :=
  Injective.injective_of_adjoint (sheafificationAdjunction J AddCommGrpCat.{v}) I

end ZInQ.Manuscript.RC.KatoSupport
