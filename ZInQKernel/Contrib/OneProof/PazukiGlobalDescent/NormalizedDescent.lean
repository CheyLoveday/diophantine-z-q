import ZInQKernel.Contrib.OneProof.PazukiGlobalDescent.OverlapFunctions
import ZInQKernel.Contrib.OneProof.PazukiGlobalDescent.Cocycle

/-!
The whole-overlap replacement for the normalized Pazuki descent step.
Source candidate on the historical Lean and Mathlib pins. Uncompiled.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.Scheme
open scoped TensorProduct

namespace ZInQ.PazukiGlobalDescent

variable {k R : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing R] [IsDomain R] [Algebra k R] (A : PkgI3.AbVar k)

private theorem constants_pull_back_equally ⦃Y : Scheme.{0}⦄
    (a b : Y ⟶ A.X.left) (h : a ≫ (doubling A).left = b ≫ (doubling A).left)
    (r : Γ(A.X.left, ⊤)) : a.appTop r = b.appTop r := by
  have hel : a ≫ A.X.hom = b ≫ A.X.hom := by
    have he := congrArg (fun z => z ≫ A.X.hom) h
    simpa only [Category.assoc, Over.w (doubling A)] using he
  obtain ⟨s, rfl⟩ := (bijective_appTop_of_isProper_of_geometricallyIntegral A.X.hom).2 r
  change (A.X.hom.appTop ≫ a.appTop) s = (A.X.hom.appTop ≫ b.appTop) s
  rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, hel]

/-- A chosen trivialization over the doubling cover descends if the original
invertible sheaf is trivial on the specified k-valued fibre. The conclusion
retains the chosen isomorphism by its pullback equality. -/
theorem descend_trivialization (t₀ : R →ₐ[k] k)
    (N : (A.X ⊗ affineParameter k R).left.Modules) [N.IsInvertible]
    (e : (Modules.pullback (cover A (affineParameter k R)).left).obj N ≅
      (Modules.pullback (cover A (affineParameter k R)).left).obj
        (𝟙_ (A.X ⊗ affineParameter k R).left.Modules))
    (e₀ : (Modules.pullback (specialFiber A t₀).left).obj N ≅ 𝟙_ A.X.left.Modules) :
    ∃ E : N ≅ 𝟙_ (A.X ⊗ affineParameter k R).left.Modules,
      (Modules.pullback (cover A (affineParameter k R)).left).mapIso E = e := by
  classical
  let T := affineParameter k R
  let f := (cover A T).left
  let i := (specialFiber A t₀).left
  let f₀ := (doubling A).left
  let O := 𝟙_ (A.X ⊗ T).left.Modules
  let p₁ := (firstProjection A T).left
  let p₂ := (secondProjection A T).left
  let q := p₁ ≫ f
  let pb : IsPullback p₁ p₂ f f := overlap_isPullback_scheme A T
  let c := trivializationCocycle f e
  let r := value f c q p₁ p₂ rfl pb.w.symm

  -- Swap fixes the actual global functions of the parameter of the kernel.
  let s := (swap A T).left
  have hs₁ : s ≫ p₁ = p₂ :=
    congrArg (fun g => g.left) (swap_first A T)
  have hs₂ : s ≫ p₂ = p₁ :=
    congrArg (fun g => g.left) (swap_second A T)
  have hs (x : Γ((overlap A T).left, ⊤)) : s.appTop x = x := by
    obtain ⟨y, rfl⟩ := (bijective_family_appTop A (T ⊗ kernel A)).2 x
    change ((toKernelParameter A T).left.appTop ≫ s.appTop) y = _
    rw [← Scheme.Hom.comp_appTop, ← Over.comp_left, swap_toKernelParameter]
  have hr : r * r = 1 := value_square_of_swap f c p₁ p₂ pb.w s hs₁ hs₂ hs

  -- The specialized ratio is trivial over the whole special overlap.
  let j := (overlapSpecialization A t₀).left
  let a₀ := (specialFirst A).left
  let b₀ := (specialSecond A).left
  let q₀ := a₀ ≫ f₀
  have h₀ : b₀ ≫ f₀ = q₀ :=
    congrArg (fun g => g.left) (special_overlap_condition A).symm
  have hw : i ≫ f = f₀ ≫ i :=
    congrArg (fun g => g.left) (specialFiber_commutes A t₀)
  have hj₁ : j ≫ p₁ = a₀ ≫ i :=
    congrArg (fun g => g.left) (overlapSpecialization_first A t₀)
  have hj₂ : j ≫ p₂ = b₀ ≫ i :=
    congrArg (fun g => g.left) (overlapSpecialization_second A t₀)
  have hjq : j ≫ q = q₀ ≫ i := by
    change j ≫ (p₁ ≫ f) = (a₀ ≫ f₀) ≫ i
    rw [← Category.assoc, hj₁, Category.assoc, hw, Category.assoc]
  have e₀' : (Modules.pullback i).obj N ≅ (Modules.pullback i).obj O :=
    e₀ ≪≫ (Modules.pullbackObjUnitIso i).symm
  have hspecial := specialized_value_eq_one f f₀ i i hw e e₀'
    (constants_pull_back_equally A) q₀ a₀ b₀ rfl h₀
  have hsp : j.appTop r = 1 :=
    (c.appTop_c j q (q₀ ≫ i) hjq (i₁ := PUnit.unit) (i₂ := PUnit.unit)
      p₁ p₂ rfl pb.w.symm (a₀ ≫ i) (b₀ ≫ i) hj₁ hj₂).trans hspecial

  -- Transport both conditions through the same affine chart and specialization.
  let eΓ := overlapFunctions A R
  let z := eΓ.symm r
  have hz : eΓ z = r := eΓ.apply_symm_apply r
  have hzz : z * z = 1 := by
    apply eΓ.injective
    rw [map_mul, hz, map_one, hr]
  have hz₀ : specialize t₀ z = 1 := by
    apply (bijective_family_appTop A (kernel A)).1
    rw [← overlapFunctions_specialize A t₀ z]
    change j.appTop (eΓ z) = _
    rw [hz, hsp, map_one]
  haveI := kernelRing_finite A
  have hOne : z = 1 := tensor_sign_eq_one (Module.finBasis k (kernelRing A)) t₀ z
    (isUnit_iff_ne_zero.mpr (by norm_num : (2 : k) ≠ 0)) hzz hz₀
  have hc : r = 1 := by rw [← hz, hOne, map_one]
  exact lift_trivialization f (cover_fpqc A T) e pb hc

/-- Picard-class form of the normalized-bundle step. Both pullbacks are of the
same class, using the actual doubling cover and the specified k-valued fibre. -/
theorem normalized_class_eq_one (t₀ : R →ₐ[k] k)
    (L : (A.X ⊗ affineParameter k R).left.Pic)
    (hcover : Pic.map (cover A (affineParameter k R)).left L = 1)
    (hfiber : Pic.map (specialFiber A t₀).left L = 1) : L = 1 := by
  let N := (fromSkeleton _).obj L.val
  haveI : N.IsInvertible := L.isInvertible
  let f := (cover A (affineParameter k R)).left
  let i := (specialFiber A t₀).left
  obtain ⟨ef⟩ := Pic.nonempty_iso_unit_of_map_eq_one f hcover
  obtain ⟨ei⟩ := Pic.nonempty_iso_unit_of_map_eq_one i hfiber
  obtain ⟨E, _⟩ := descend_trivialization A t₀ N
    (ef ≪≫ (Modules.pullbackObjUnitIso f).symm) ei
  exact Pic.eq_iff_nonempty_iso.2 ⟨E ≪≫ Pic.oneIso.symm⟩

end ZInQ.PazukiGlobalDescent
