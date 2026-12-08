import ZInQKernel.Contrib.OneProof.PazukiGlobalDescent.OverlapFunctions
import ZInQKernel.Contrib.OneProof.PazukiGlobalDescent.Cocycle

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.Scheme
open ZInQ.PazukiGlobalDescent
open scoped TensorProduct

namespace PazukiFocused

section Functions

variable {k : Type} [Field k] (A : PkgI3.AbVar k) [CharZero k]
  {R : Type} [CommRing R] [Algebra k R]

axiom overlap_specialization (t₀ : R →ₐ[k] k) (x : R ⊗[k] kernelRing A) :
    (overlapSpecialization A t₀).left.appTop (overlapFunctions A R x) =
      (snd A.X (kernel A)).left.appTop (specialize t₀ x)

example (t₀ : R →ₐ[k] k) (x : R ⊗[k] kernelRing A) (hx : specialize t₀ x = 1) :
    (overlapSpecialization A t₀).left.appTop (overlapFunctions A R x) = 1 := by
  rw [overlapFunctions_specialize, hx, map_one]

end Functions

section Cocycle

variable {X S : Scheme.{0}} (f : X ⟶ S)

axiom swap_sign (c : DescentCocycle (singletonFamily f))
    {W : Scheme.{0}} (p₁ p₂ : W ⟶ X) (h : p₁ ≫ f = p₂ ≫ f)
    (s : W ⟶ W) (hs₁ : s ≫ p₁ = p₂) (hs₂ : s ≫ p₂ = p₁)
    (hfixed : ∀ a : Γ(W, ⊤), s.appTop a = a) :
    value f c (p₁ ≫ f) p₁ p₂ rfl h.symm * value f c (p₁ ≫ f) p₁ p₂ rfl h.symm = 1

variable {M N : S.Modules} [N.IsInvertible]

axiom restricted_ratio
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
      (by rw [Category.assoc, w, ← Category.assoc, hb]) = 1

end Cocycle

end PazukiFocused
