import ZInQKernel.Contrib.CloudW07JacobiansCurves.Jacobian.AlgebraicGeometry.Picard.DescentCocycle
import ZInQKernel.Contrib.CloudW07JacobiansCurves.Jacobian.AlgebraicGeometry.Modules.DescentIsomorphism

/-! LP6–LP7. The scalar of the actual chosen pullback isomorphism. Uncompiled. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits Opposite AlgebraicGeometry Pseudofunctor
open Pseudofunctor.LocallyDiscreteOpToCat
open AlgebraicGeometry.Scheme

namespace ZInQ.PazukiGlobalDescent

variable {X S : Scheme.{0}} (f : X ⟶ S)

abbrev singletonFamily : PUnit.{1} → (X ⟶ S) := fun _ => f
abbrev comparison := modulesPseudofunctor.toDescentData (singletonFamily f)

/-- The scalar of a singleton cocycle evaluated on a pair of maps. -/
abbrev value (c : DescentCocycle (singletonFamily f)) {Y : Scheme.{0}} (q : Y ⟶ S)
    (a b : Y ⟶ X) (ha : a ≫ f = q) (hb : b ≫ f = q) : Γ(Y, ⊤) :=
  c.c q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b ha hb

theorem value_square_of_swap (c : DescentCocycle (singletonFamily f))
    {W : Scheme.{0}} (p₁ p₂ : W ⟶ X) (h : p₁ ≫ f = p₂ ≫ f)
    (s : W ⟶ W) (hs₁ : s ≫ p₁ = p₂) (hs₂ : s ≫ p₂ = p₁)
    (hfixed : ∀ a : Γ(W, ⊤), s.appTop a = a) :
    value f c (p₁ ≫ f) p₁ p₂ rfl h.symm * value f c (p₁ ≫ f) p₁ p₂ rfl h.symm = 1 := by
  have hq : s ≫ (p₁ ≫ f) = p₁ ≫ f := by rw [← Category.assoc, hs₁, ← h]
  have hr := c.appTop_c s (p₁ ≫ f) (p₁ ≫ f) hq
    (i₁ := PUnit.unit) (i₂ := PUnit.unit) p₁ p₂ rfl h.symm p₂ p₁ hs₁ hs₂
  have hm := c.c_mul (p₁ ≫ f) (i₁ := PUnit.unit) (i₂ := PUnit.unit) (i₃ := PUnit.unit)
    p₁ p₂ p₁ rfl h.symm rfl
  rw [c.c_self, ← hr, hfixed] at hm
  exact hm

private theorem value_eq_one_of_overlap (c : DescentCocycle (singletonFamily f))
    {W : Scheme.{0}} {p₁ p₂ : W ⟶ X} (h : IsPullback p₁ p₂ f f)
    (hc : value f c (p₁ ≫ f) p₁ p₂ rfl h.w.symm = 1)
    {Y : Scheme.{0}} (q : Y ⟶ S) (a b : Y ⟶ X)
    (ha : a ≫ f = q) (hb : b ≫ f = q) : value f c q a b ha hb = 1 := by
  let g := h.lift a b (ha.trans hb.symm)
  have h₁ : g ≫ p₁ = a := h.lift_fst _ _ _
  have h₂ : g ≫ p₂ = b := h.lift_snd _ _ _
  have hq : g ≫ (p₁ ≫ f) = q := by rw [← Category.assoc, h₁, ha]
  have he : g.appTop (value f c (p₁ ≫ f) p₁ p₂ rfl h.w.symm) =
      value f c q a b ha hb :=
    c.appTop_c g (p₁ ≫ f) q hq (i₁ := PUnit.unit) (i₂ := PUnit.unit)
      p₁ p₂ rfl h.w.symm a b h₁ h₂
  rw [hc, map_one] at he
  exact he.symm

variable {M N : S.Modules} [N.IsInvertible]

/-- Compare the canonical data via the given isomorphism over the cover. -/
def trivializationCocycle
    (e : (Modules.pullback f).obj M ≅ (Modules.pullback f).obj N) :
    DescentCocycle (singletonFamily f) := by
  haveI (i : PUnit.{1}) : (((comparison f).obj N).obj i).IsInvertible :=
    inferInstanceAs ((Modules.pullback f).obj N).IsInvertible
  exact DescentCocycle.ratioCocycle
    (D₁ := (comparison f).obj M) (D₂ := (comparison f).obj N) (fun _ => e)

/-- On a cover with only base scalars, any comparison of a datum with its
scalar twist forces the scalar to be one. -/
private theorem value_eq_one_of_twist_iso
    (c : DescentCocycle (singletonFamily f)) (D : modulesPseudofunctor.DescentData (singletonFamily f))
    [hD : (D.obj PUnit.unit).IsInvertible] (e : D ≅ c.twist D)
    (hconstants : ∀ ⦃Y : Scheme.{0}⦄ (a b : Y ⟶ X), a ≫ f = b ≫ f →
      ∀ s : Γ(X, ⊤), a.appTop s = b.appTop s)
    {Y : Scheme.{0}} (q : Y ⟶ S) (a b : Y ⟶ X) (ha : a ≫ f = q) (hb : b ≫ f = q) :
    value f c q a b ha hb = 1 := by
  let component : D.obj PUnit.unit ≅ D.obj PUnit.unit :=
    { hom := e.hom.hom PUnit.unit
      inv := e.inv.hom PUnit.unit
      hom_inv_id := by rw [← DescentData.comp_hom, e.hom_inv_id, DescentData.id_hom]
      inv_hom_id := by rw [← DescentData.comp_hom, e.inv_hom_id, DescentData.id_hom] }
  let L : X.Modules := D.obj PUnit.unit
  obtain ⟨r, hr⟩ := exists_eq_pseudofunctorSmulHom (D.obj PUnit.unit) component.hom
  let fa := Modules.pullback a
  let fb := Modules.pullback b
  have hs (g : Y ⟶ X) : (Modules.pullback g).map component.hom =
      pseudofunctorSmulHom ((Modules.pullback g).obj L) (g.appTop r) := by
    rw [hr]
    exact Modules.pullback_map_smulHom g L r
  haveI : IsIso (pseudofunctorSmulHom (fb.obj L) (b.appTop r)) := by
    rw [← hs b]
    infer_instance
  haveI : (fb.obj L).IsInvertible :=
    inferInstanceAs ((Modules.pullback b).obj (D.obj PUnit.unit)).IsInvertible
  let transition := D.hom q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b ha hb
  haveI : IsIso transition :=
    inferInstanceAs (IsIso (D.hom q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b ha hb))
  have hc := e.hom.comm q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b ha hb
  change fa.map component.hom ≫ transition ≫
      pseudofunctorSmulHom (fb.obj L) (value f c q a b ha hb) =
    transition ≫ fb.map component.hom at hc
  rw [hs a, hs b, pseudofunctorSmulHom_naturality_assoc, hconstants a b (ha.trans hb.symm)] at hc
  apply eq_of_pseudofunctorSmulHom_eq (fb.obj L)
  rw [pseudofunctorSmulHom_one]
  apply (cancel_epi (transition ≫ pseudofunctorSmulHom (fb.obj L) (b.appTop r))).1
  simpa only [Category.assoc, Category.comp_id] using hc

/-- Restrict the actual cocycle across a commutative square. A trivialization
on the target of the special cover kills the restricted ratio because all
scalars on its source pull back equally along the two projections. -/
theorem specialized_value_eq_one
    {X₀ S₀ : Scheme.{0}} (f₀ : X₀ ⟶ S₀) (j : X₀ ⟶ X) (i : S₀ ⟶ S)
    (w : j ≫ f = f₀ ≫ i)
    (e : (Modules.pullback f).obj M ≅ (Modules.pullback f).obj N)
    (e₀ : (Modules.pullback i).obj M ≅ (Modules.pullback i).obj N)
    (hconstants : ∀ ⦃Y : Scheme.{0}⦄ (a b : Y ⟶ X₀), a ≫ f₀ = b ≫ f₀ →
      ∀ s : Γ(X₀, ⊤), a.appTop s = b.appTop s)
    {Y : Scheme.{0}} (q : Y ⟶ S₀) (a b : Y ⟶ X₀)
    (ha : a ≫ f₀ = q) (hb : b ≫ f₀ = q) :
    value f (trivializationCocycle f e) (q ≫ i) (a ≫ j) (b ≫ j)
      (by rw [Category.assoc, w, ← Category.assoc, ha])
      (by rw [Category.assoc, w, ← Category.assoc, hb]) = 1 := by
  let w' : ∀ u : PUnit.{1}, j ≫ singletonFamily f (id u) = singletonFamily f₀ u ≫ i :=
    fun _ => w
  let F := DescentData.pullFunctor modulesPseudofunctor (p' := fun _ => j) (α := id) w'
  let c := trivializationCocycle f e
  let c₀ := c.pull (p' := fun _ => j) (α := id) w'
  let Δ := DescentData.toDescentDataCompPullFunctorIso modulesPseudofunctor
    (p' := fun _ => j) (α := id) w'
  let D₁ := (comparison f).obj M
  let D₂ := (comparison f).obj N
  haveI (u : PUnit.{1}) : (D₂.obj u).IsInvertible :=
    inferInstanceAs ((Modules.pullback f).obj N).IsInvertible
  let E : D₁ ≅ c.twist D₂ :=
    DescentCocycle.isoTwistRatioCocycle (fun _ => e)
  let B : F.obj D₁ ≅ F.obj D₂ :=
    Δ.app M ≪≫ (comparison f₀).mapIso e₀ ≪≫ (Δ.app N).symm
  let E₀ : F.obj D₂ ≅ c₀.twist (F.obj D₂) :=
    B.symm ≪≫ F.mapIso E ≪≫ eqToIso (c.pullFunctor_obj_twist w' D₂)
  haveI : ((F.obj D₂).obj PUnit.unit).IsInvertible :=
    inferInstanceAs ((Modules.pullback j).obj ((Modules.pullback f).obj N)).IsInvertible
  exact value_eq_one_of_twist_iso f₀ c₀ (F.obj D₂) E₀ hconstants q a b ha hb

/-- When the ratio is one on the actual overlap, fpqc full faithfulness lifts
the chosen isomorphism, with its pullback equality. -/
theorem lift_trivialization [M.IsQuasicoherent]
    (hf : Sieve.ofArrows (fun _ : PUnit.{1} => X) (singletonFamily f) ∈ Scheme.fpqcTopology S)
    (e : (Modules.pullback f).obj M ≅ (Modules.pullback f).obj N)
    {W : Scheme.{0}} {p₁ p₂ : W ⟶ X} (h : IsPullback p₁ p₂ f f)
    (hc : value f (trivializationCocycle f e) (p₁ ≫ f) p₁ p₂ rfl h.w.symm = 1) :
    ∃ E : M ≅ N, (Modules.pullback f).mapIso E = e := by
  let D₁ := (comparison f).obj M
  let D₂ := (comparison f).obj N
  haveI (u : PUnit.{1}) : (D₂.obj u).IsInvertible :=
    inferInstanceAs ((Modules.pullback f).obj N).IsInvertible
  let c := trivializationCocycle f e
  let E : D₁ ≅ D₂ := DescentData.isoMk (fun _ => e) (by
    intro Y q u v a b ha hb
    cases u
    cases v
    have hs := value_eq_one_of_overlap f c h hc q a b ha hb
    have hm := DescentCocycle.map_hom_comp_twist_hom
      (D₁ := D₁) (D₂ := D₂) (fun _ => e)
      q (i₁ := PUnit.unit) (i₂ := PUnit.unit) a b ha hb
    change value f c q a b ha hb = 1 at hs
    change _ ≫ _ ≫ pseudofunctorSmulHom _ (value f c q a b ha hb) = _ at hm
    rw [hs, pseudofunctorSmulHom_one, Category.comp_id] at hm
    exact hm)
  have hM : M.IsQuasicoherent := inferInstance
  have hN : N.IsQuasicoherent := inferInstance
  obtain ⟨φ, hφ⟩ := (bijective_toDescentData_map_of_mem_fpqcTopology
    (singletonFamily f) hf M N hM hN).2 E.hom
  obtain ⟨ψ, hψ⟩ := (bijective_toDescentData_map_of_mem_fpqcTopology
    (singletonFamily f) hf N M hN hM).2 E.inv
  let Eglobal : M ≅ N :=
    { hom := φ
      inv := ψ
      hom_inv_id := (bijective_toDescentData_map_of_mem_fpqcTopology
        (singletonFamily f) hf M M hM hM).1 (by rw [Functor.map_comp, hφ, hψ, E.hom_inv_id,
          Functor.map_id])
      inv_hom_id := (bijective_toDescentData_map_of_mem_fpqcTopology
        (singletonFamily f) hf N N hN hN).1 (by rw [Functor.map_comp, hφ, hψ, E.inv_hom_id,
          Functor.map_id]) }
  refine ⟨Eglobal, Iso.ext ?_⟩
  exact congrArg (fun (u : D₁ ⟶ D₂) => u.hom PUnit.unit) hφ

end ZInQ.PazukiGlobalDescent
