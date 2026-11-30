module

public import ZInQKernel.Contrib.OneProof.KatoEtaleCechDefs

/-! # The augmented Čech complex in degrees `0 → 1` (lane CECH0)

Let `C` be a category with finite products and a terminal object `T`, and `U : ι → C` a family.
The Čech complex `Č(U, P) = (cechComplexFunctor U).obj P` of a presheaf `P` of abelian groups has
`Č⁰(U, P) = ∏_{i : Fin 1 → ι} P(∏ᶜ (U ∘ i))` and `Č¹(U, P) = ∏_{k : Fin 2 → ι} P(∏ᶜ (U ∘ k))`, and
`d⁰ = δ₀ - δ₁` is the alternating sum of the two coface maps. On the factor `k`, the coface `δ₀`
restricts the factor `k ∘ Fin.succ` along the projection `∏ᶜ (U ∘ k) ⟶ ∏ᶜ (U ∘ (k ∘ Fin.succ))`,
and `δ₁` restricts the factor `k ∘ Fin.castSucc` along `∏ᶜ (U ∘ k) ⟶ ∏ᶜ (U ∘ (k ∘ Fin.castSucc))`
(`cechComplex_d_zero_one_π`).

Main results:
* `cechAugmentation_comp_d`: the augmentation `P(T) ⟶ Č⁰(U, P)` composes to zero with `d⁰`,
  since both cofaces composed with the augmentation are restrictions along maps to `T`.
* `cechAugmentation_exact`: for a sheaf `F` for a topology `J` in which the family `U i ⟶ T`
  generates a covering sieve, `0 ⟶ F(T) ⟶ Č⁰(U, F) ⟶ Č¹(U, F)` is exact. The proof applies the
  sheaf condition to the family `∏ᶜ (U ∘ i) ⟶ T` (`i : Fin 1 → ι`), which generates a larger,
  hence covering, sieve; compatibility on a pair of factors `a, b` is the vanishing of `d⁰ x` on
  the factor `k` with `k ∘ Fin.castSucc = a` and `k ∘ Fin.succ = b`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace ZInQ.Manuscript.RC.KatoSupport

universe w v u' u

section

variable {C : Type u'} [Category.{v} C] [HasFiniteProducts C] {ι : Type v}
    (U : ι → C) (P : Cᵒᵖ ⥤ AddCommGrpCat.{v})

set_option backward.isDefEq.respectTransparency false in
/-- The `j`-th coface `Č⁰(U, P) ⟶ Č¹(U, P)` on the factor `k : Fin 2 → ι`: restriction of the
factor `k ∘ j.succAbove` along the projection `∏ᶜ (U ∘ k) ⟶ ∏ᶜ (U ∘ (k ∘ j.succAbove))`. -/
theorem cechAug_δ_π (j : Fin 2) (k : Fin 2 → ι) :
    ((FormalCoproduct.cosimplicialObjectFunctor (FormalCoproduct.mk _ U).cech).obj P).δ j ≫
      Pi.π (fun i : Fin 2 → ι => P.obj (op (∏ᶜ (U ∘ i)))) k =
      Pi.π (fun i : Fin 1 → ι => P.obj (op (∏ᶜ (U ∘ i)))) (k ∘ j.succAbove) ≫
        P.map (Pi.lift fun a => Pi.π (U ∘ k) (j.succAbove a)).op :=
  Pi.lift_comp_π _ _

set_option backward.isDefEq.respectTransparency false in
/-- The first Čech differential is `δ₀ - δ₁`. -/
theorem cechAug_d_zero_one :
    ((cechComplexFunctor U).obj P).d 0 1 =
      ((FormalCoproduct.cosimplicialObjectFunctor (FormalCoproduct.mk _ U).cech).obj P).δ 0 -
      ((FormalCoproduct.cosimplicialObjectFunctor (FormalCoproduct.mk _ U).cech).obj P).δ 1 := by
  refine (CochainComplex.of_d _ (AlgebraicTopology.AlternatingCofaceMapComplex.objD
    ((FormalCoproduct.cosimplicialObjectFunctor (FormalCoproduct.mk _ U).cech).obj P)) 0).trans ?_
  simp [Fin.sum_univ_two, sub_eq_add_neg]

set_option backward.isDefEq.respectTransparency false in
/-- The component of `d⁰` at `k : Fin 2 → ι`, with the cofaces written via `Fin.succAbove`. -/
theorem cechAug_d_zero_one_π_succAbove (k : Fin 2 → ι) :
    ((cechComplexFunctor U).obj P).d 0 1 ≫
      Pi.π (fun i : Fin 2 → ι => P.obj (op (∏ᶜ (U ∘ i)))) k =
      Pi.π (fun i : Fin 1 → ι => P.obj (op (∏ᶜ (U ∘ i)))) (k ∘ (0 : Fin 2).succAbove) ≫
        P.map (Pi.lift fun a => Pi.π (U ∘ k) ((0 : Fin 2).succAbove a)).op -
      Pi.π (fun i : Fin 1 → ι => P.obj (op (∏ᶜ (U ∘ i)))) (k ∘ (1 : Fin 2).succAbove) ≫
        P.map (Pi.lift fun a => Pi.π (U ∘ k) ((1 : Fin 2).succAbove a)).op := by
  rw [← cechAug_δ_π, ← cechAug_δ_π, ← Preadditive.sub_comp, cechAug_d_zero_one]

set_option backward.isDefEq.respectTransparency false in
/-- The component of the first Čech differential `d⁰ : Č⁰(U, P) ⟶ Č¹(U, P)` at the factor
`k : Fin 2 → ι`: the difference of the restrictions of the factors `k ∘ Fin.succ` and
`k ∘ Fin.castSucc` along the projections `∏ᶜ (U ∘ k) ⟶ ∏ᶜ (U ∘ (k ∘ Fin.succ))` and
`∏ᶜ (U ∘ k) ⟶ ∏ᶜ (U ∘ (k ∘ Fin.castSucc))`. -/
theorem cechComplex_d_zero_one_π (k : Fin 2 → ι) :
    ((cechComplexFunctor U).obj P).d 0 1 ≫
      Pi.π (fun i : Fin 2 → ι => P.obj (op (∏ᶜ (U ∘ i)))) k =
      Pi.π (fun i : Fin 1 → ι => P.obj (op (∏ᶜ (U ∘ i)))) (k ∘ Fin.succ) ≫
        P.map (Pi.lift fun a : Fin 1 => Pi.π (U ∘ k) a.succ).op -
      Pi.π (fun i : Fin 1 → ι => P.obj (op (∏ᶜ (U ∘ i)))) (k ∘ Fin.castSucc) ≫
        P.map (Pi.lift fun a : Fin 1 => Pi.π (U ∘ k) a.castSucc).op := by
  have key : ∀ (s₀ s₁ : Fin 1 → Fin 2), (0 : Fin 2).succAbove = s₀ → (1 : Fin 2).succAbove = s₁ →
      ((cechComplexFunctor U).obj P).d 0 1 ≫
        Pi.π (fun i : Fin 2 → ι => P.obj (op (∏ᶜ (U ∘ i)))) k =
        Pi.π (fun i : Fin 1 → ι => P.obj (op (∏ᶜ (U ∘ i)))) (k ∘ s₀) ≫
          P.map (Pi.lift fun a => Pi.π (U ∘ k) (s₀ a)).op -
        Pi.π (fun i : Fin 1 → ι => P.obj (op (∏ᶜ (U ∘ i)))) (k ∘ s₁) ≫
          P.map (Pi.lift fun a => Pi.π (U ∘ k) (s₁ a)).op := by
    rintro _ _ rfl rfl
    exact cechAug_d_zero_one_π_succAbove U P k
  exact key _ _ Fin.succAbove_zero Fin.succAbove_last

set_option backward.isDefEq.respectTransparency false in
/-- The component of the augmentation `P(T) ⟶ Č⁰(U, P)` at `i : Fin 1 → ι` is the restriction
along `∏ᶜ (U ∘ i) ⟶ T`. -/
theorem cechAugmentation_π {T : C} (hT : IsTerminal T) (i : Fin 1 → ι) :
    cechAugmentation U P hT ≫ Pi.π (fun i : Fin 1 → ι => P.obj (op (∏ᶜ (U ∘ i)))) i =
      P.map (hT.from _).op :=
  Pi.lift_comp_π _ _

set_option backward.isDefEq.respectTransparency false in
/-- Elementwise form of `cechAugmentation_π`. -/
theorem cechAug_augmentation_π_apply {T : C} (hT : IsTerminal T) (y : ToType (P.obj (op T)))
    (i : Fin 1 → ι) :
    Pi.π (fun i : Fin 1 → ι => P.obj (op (∏ᶜ (U ∘ i)))) i (cechAugmentation U P hT y) =
      P.map (hT.from _).op y :=
  ConcreteCategory.congr_hom (cechAugmentation_π U P hT i) y

set_option backward.isDefEq.respectTransparency false in
/-- Elementwise form of `cechComplex_d_zero_one_π`. -/
theorem cechAug_d_zero_one_π_apply (x : ToType (((cechComplexFunctor U).obj P).X 0))
    (k : Fin 2 → ι) :
    Pi.π (fun i : Fin 2 → ι => P.obj (op (∏ᶜ (U ∘ i)))) k
        (((cechComplexFunctor U).obj P).d 0 1 x) =
      P.map (Pi.lift fun a : Fin 1 => Pi.π (U ∘ k) a.succ).op
          (Pi.π (fun i : Fin 1 → ι => P.obj (op (∏ᶜ (U ∘ i)))) (k ∘ Fin.succ) x) -
        P.map (Pi.lift fun a : Fin 1 => Pi.π (U ∘ k) a.castSucc).op
          (Pi.π (fun i : Fin 1 → ι => P.obj (op (∏ᶜ (U ∘ i)))) (k ∘ Fin.castSucc) x) :=
  ConcreteCategory.congr_hom (cechComplex_d_zero_one_π U P k) x

omit [HasFiniteProducts C] in
/-- The sieve generated by the family `U i ⟶ T` is contained in the sieve generated by the
family `∏ᶜ (U ∘ i) ⟶ T`, `i : Fin 1 → ι`. -/
theorem cechAug_le_sieve {T : C} (hT : IsTerminal T) :
    Sieve.ofArrows U (fun i => hT.from (U i)) ≤
      Sieve.ofArrows (fun i : Fin 1 → ι => ∏ᶜ (U ∘ i)) (fun _ => hT.from _) := by
  rintro Y f ⟨Z, h, g, hg, rfl⟩
  obtain ⟨i⟩ := hg
  exact ⟨_, h ≫ Pi.lift (f := U ∘ fun _ : Fin 1 => i) (fun _ => 𝟙 (U i)), hT.from _,
    Presieve.ofArrows.mk (fun _ => i), hT.hom_ext _ _⟩

omit [HasFiniteProducts C] in
/-- The sheaf condition of the underlying presheaf of sets of `F` for the family
`∏ᶜ (U ∘ i) ⟶ T`, `i : Fin 1 → ι`. -/
theorem cechAug_isSheafFor {J : GrothendieckTopology C} {T : C} (hT : IsTerminal T)
    (hU : Sieve.ofArrows U (fun i => hT.from (U i)) ∈ J T) (F : Sheaf J AddCommGrpCat.{v}) :
    Presieve.IsSheafFor (F.obj ⋙ forget AddCommGrpCat.{v})
      (Presieve.ofArrows (fun i : Fin 1 → ι => ∏ᶜ (U ∘ i)) (fun _ => hT.from _)) := by
  have hS := J.superset_covering (cechAug_le_sieve U hT) hU
  have h := (isSheaf_iff_isSheaf_of_type J _).mp
    (Presheaf.isSheaf_comp_of_isSheaf J F.obj (forget AddCommGrpCat.{v}) F.property)
  exact (Presieve.isSheafFor_iff_generate _).mpr (h _ hS)

end

set_option backward.isDefEq.respectTransparency false in
/-- The augmentation `P(T) ⟶ Č⁰(U, P)` composes to zero with the first Čech differential. -/
theorem cechAugmentation_comp_d {C : Type u'} [Category.{v} C] [HasFiniteProducts C] {ι : Type v}
    (U : ι → C) (P : Cᵒᵖ ⥤ AddCommGrpCat.{v}) {T : C} (hT : IsTerminal T) :
    cechAugmentation U P hT ≫ ((cechComplexFunctor U).obj P).d 0 1 = 0 := by
  refine Pi.hom_ext (f := fun i : Fin 2 → ι => P.obj (op (∏ᶜ (U ∘ i)))) _ _ (fun k => ?_)
  rw [Category.assoc, cechComplex_d_zero_one_π, Preadditive.comp_sub, zero_comp]
  erw [reassoc_of% cechAugmentation_π, reassoc_of% cechAugmentation_π]
  rw [← P.map_comp, ← P.map_comp, ← op_comp, ← op_comp, sub_eq_zero]
  congr 2
  exact hT.hom_ext _ _

set_option backward.isDefEq.respectTransparency false in
/-- For a sheaf `F` and a family `U i ⟶ T` generating a covering sieve of the terminal object,
`0 ⟶ F(T) ⟶ Č⁰(U, F) ⟶ Č¹(U, F)` is exact: the augmentation is a monomorphism and every
cocycle of degree `0` is the augmentation of a global section. -/
theorem cechAugmentation_exact {C : Type u'} [Category.{v} C] [HasFiniteProducts C]
    {J : GrothendieckTopology C} {ι : Type v} (U : ι → C) {T : C} (hT : IsTerminal T)
    (hU : Sieve.ofArrows U (fun i => hT.from (U i)) ∈ J T) (F : Sheaf J AddCommGrpCat.{v}) :
    Mono (cechAugmentation U F.obj hT) ∧
    ∀ x : ((cechComplexFunctor U).obj F.obj).X 0, ((cechComplexFunctor U).obj F.obj).d 0 1 x = 0 →
      ∃ y, cechAugmentation U F.obj hT y = x := by
  have hF := (Presieve.isSheafFor_arrows_iff _ _).mp (cechAug_isSheafFor U hT hU F)
  have hcompat : ∀ y : ToType (F.obj.obj (op T)), Presieve.Arrows.Compatible
      (F.obj ⋙ forget AddCommGrpCat.{v}) (fun i : Fin 1 → ι => hT.from (∏ᶜ (U ∘ i)))
      (fun i => F.obj.map (hT.from (∏ᶜ (U ∘ i))).op y) := by
    intro y a b Z ga gb _
    change F.obj.map ga.op (F.obj.map _ y) = F.obj.map gb.op (F.obj.map _ y)
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← F.obj.map_comp,
      ← F.obj.map_comp, ← op_comp, ← op_comp, hT.hom_ext (ga ≫ _) (gb ≫ _)]
  refine ⟨?_, fun x hx => ?_⟩
  · rw [AddCommGrpCat.mono_iff_injective]
    intro y₁ y₂ h
    obtain ⟨t, -, ht⟩ := hF _ (hcompat y₁)
    refine (ht y₁ (fun i => rfl)).trans (ht y₂ (fun i => ?_)).symm
    change F.obj.map _ y₂ = F.obj.map _ y₁
    rw [← cechAug_augmentation_π_apply, ← cechAug_augmentation_π_apply, h]
  · have hc : Presieve.Arrows.Compatible (F.obj ⋙ forget AddCommGrpCat.{v})
        (fun i : Fin 1 → ι => hT.from (∏ᶜ (U ∘ i)))
        (fun i => Pi.π (fun i : Fin 1 → ι => F.obj.obj (op (∏ᶜ (U ∘ i)))) i x) := by
      intro a b Z ga gb _
      change F.obj.map ga.op (Pi.π (fun i : Fin 1 → ι => F.obj.obj (op (∏ᶜ (U ∘ i)))) a x) =
        F.obj.map gb.op (Pi.π (fun i : Fin 1 → ι => F.obj.obj (op (∏ᶜ (U ∘ i)))) b x)
      obtain ⟨k, rfl, rfl⟩ : ∃ k : Fin 2 → ι, k ∘ Fin.castSucc = a ∧ k ∘ Fin.succ = b :=
        ⟨![a 0, b 0], funext fun c => by fin_cases c; rfl, funext fun c => by fin_cases c; rfl⟩
      let q : Z ⟶ ∏ᶜ (U ∘ k) := Pi.lift (Fin.cases (motive := fun e => Z ⟶ (U ∘ k) e)
        (ga ≫ Pi.π _ 0) (fun e => gb ≫ Pi.π _ e))
      have h1 : ga = q ≫ Pi.lift fun c : Fin 1 => Pi.π (U ∘ k) c.castSucc := by
        refine Pi.hom_ext _ _ (fun c => ?_)
        obtain rfl := Subsingleton.elim c 0
        simp only [q, Category.assoc]
        erw [Pi.lift_comp_π, Pi.lift_comp_π]
        rfl
      have h2 : gb = q ≫ Pi.lift fun c : Fin 1 => Pi.π (U ∘ k) c.succ := by
        refine Pi.hom_ext _ _ (fun c => ?_)
        simp only [q, Category.assoc]
        erw [Pi.lift_comp_π, Pi.lift_comp_π]
        rfl
      have hk := congrArg (Pi.π (fun i : Fin 2 → ι => F.obj.obj (op (∏ᶜ (U ∘ i)))) k) hx
      rw [cechAug_d_zero_one_π_apply, map_zero, sub_eq_zero] at hk
      rw [h1, h2, op_comp, op_comp, F.obj.map_comp, F.obj.map_comp, ConcreteCategory.comp_apply,
        ConcreteCategory.comp_apply]
      exact congrArg _ hk.symm
    obtain ⟨t, ht, -⟩ := hF _ hc
    refine ⟨t, (Concrete.productEquiv
      (fun i : Fin 1 → ι => F.obj.obj (op (∏ᶜ (U ∘ i))))).injective (funext fun i => ?_)⟩
    rw [Concrete.productEquiv_apply_apply, Concrete.productEquiv_apply_apply]
    exact (cechAug_augmentation_π_apply U F.obj hT t i).trans (ht i)


end ZInQ.Manuscript.RC.KatoSupport
