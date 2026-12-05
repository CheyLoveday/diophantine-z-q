import ZInQKernel.Contrib.OneProof.MumfordRigidity
import ZInQKernel.Contrib.OneProof.Y3FullThreeRepZ30.ActionMulCompat
import ZInQKernel.Contrib.TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral

/-!
# `milneZeroPreservingHomLN` from `𝒪_S ≅ p_*𝒪_X`: the product reduction

`Y3Buzzard.ZeroPreservingIsHomLN` (row `milneZeroPreservingHomLN`): over a locally noetherian `S`, a morphism
`f : A.F ⟶ A'.F` of two FECs with `f(1) = 1` is a monoid homomorphism.

The kernel proves this for **endomorphisms** of a group object `F` over `S` (proper, smooth, geometrically connected,
with geometrically integral field fibres) from `PushforwardStructureSheaf`
(`ZInQ.Contrib.MumfordRigidity.isMonHom_of_pushforward`). This file reduces the two-object case to it, on the product
`F = A.F ⊗ A'.F` (the fibre product over `S`) with the endomorphism `g = (fst, fst ≫ f)`:

* `g` fixes the identity, since `f` does;
* `F → S` is proper, smooth and geometrically connected (a base change of `A'.F → S` followed by `A.F → S`; both are
  smooth, so universally open, and Mathlib's `GeometricallyConnected.comp` applies), and its field fibres are
  geometrically integral (smooth and geometrically connected, Tau Ceti's `Smooth.geometricallyIntegral`);
* `f = (𝟙, 1) ≫ g ≫ snd`, a composite of monoid homomorphisms once `g` is one.

Main result: `zeroPreservingIsHomLN_of_pushforward : PushforwardStructureSheaf → ZeroPreservingIsHomLN`.
-/

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

namespace Y3Buzzard.ZeroPreservingLN

attribute [local instance] Y3Buzzard.FEC.grp

variable {S : Scheme.{0}}

/-- If `g = (fst, fst ≫ f)` on `A ⊗ A'` is a monoid homomorphism, so is `f = (𝟙, 1) ≫ g ≫ snd`. -/
theorem isMonHom_of_isMonHom_lift {A A' : Over S} [GrpObj A] [GrpObj A'] (f : A ⟶ A')
    (h : IsMonHom (lift (fst A A') (fst A A' ≫ f))) : IsMonHom f := by
  have e : f = lift (𝟙 A) (toUnit A ≫ η[A']) ≫ lift (fst A A') (fst A A' ≫ f) ≫ snd A A' := by
    simp
  rw [e]
  infer_instance

/-- **`milneZeroPreservingHomLN` from `𝒪_S ≅ p_*𝒪_X`**, through the product `A.F ⊗ A'.F`. -/
theorem zeroPreservingIsHomLN_of_pushforward
    (hP : ZInQ.Contrib.MumfordRigidity.PushforwardStructureSheaf) : Y3Buzzard.ZeroPreservingIsHomLN := by
  intro S _ A A' f hf
  have := A.proper
  have := A'.proper
  have := A.geomConn
  have := A'.geomConn
  have := A.smooth
  have := A'.smooth
  have : Smooth A.F.hom := SmoothOfRelativeDimension.smooth 2 _
  have : Smooth A'.F.hom := SmoothOfRelativeDimension.smooth 2 _
  have : UniversallyOpen A.F.hom := UniversallyOpen.of_flat _
  have hF : (A.F ⊗ A'.F).hom = pullback.fst A.F.hom A'.F.hom ≫ A.F.hom := Over.tensorObj_hom _ _
  have : UniversallyOpen (pullback.fst A.F.hom A'.F.hom) := UniversallyOpen.of_flat _
  have : IsProper (A.F ⊗ A'.F).hom := by rw [hF]; infer_instance
  have : Smooth (A.F ⊗ A'.F).hom := by rw [hF]; infer_instance
  have : GeometricallyConnected (A.F ⊗ A'.F).hom := by
    rw [hF]
    exact GeometricallyConnected.comp _ _
  have hGI : ∀ (K : Type) [Field K] (s : Spec (CommRingCat.of K) ⟶ S),
      GeometricallyIntegral (pullback.snd (A.F ⊗ A'.F).hom s) := fun K _ s =>
    TauCeti.AlgebraicGeometry.Smooth.geometricallyIntegral _
  have hg : η[A.F ⊗ A'.F] ≫ lift (fst A.F A'.F) (fst A.F A'.F ≫ f) = η[A.F ⊗ A'.F] := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [hf]
  exact isMonHom_of_isMonHom_lift f
    (ZInQ.Contrib.MumfordRigidity.isMonHom_of_pushforward (A.F ⊗ A'.F) hP hGI hg)

end Y3Buzzard.ZeroPreservingLN
