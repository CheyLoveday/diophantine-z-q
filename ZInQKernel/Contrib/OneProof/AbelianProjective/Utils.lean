import ZInQKernel.Contrib.OneProof.SmoothNormal.Raynaud

/-!
# Shared utilities for the abelian-projectivity program

* Tensor powers (in the `tensorPowFLT` convention `L ^ (n + 1) = L ^ n ⊗ L`): `L ^ (a + b)` is
  isomorphic to `L ^ a ⊗ L ^ b`, and `(L ^ a) ^ b` to `L ^ (a * b)`.
* Pullback commutes with tensor powers (a chosen isomorphism).
* Projective presentations transport along isomorphisms of sheaves of modules, with the same map
  to projective space.
* The local rings of `Spec ℤ[1/30]` and of the moduli scheme of `B1′` are regular.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory

namespace Y3Buzzard.AbProj

universe u

/-! ## 1. Tensor powers -/

/-- `L ^ (a + b) ≅ L ^ a ⊗ L ^ b`. -/
def tensorPowFLTAddIso {X : Scheme.{u}} (L : X.Modules) (a : ℕ) :
    ∀ b : ℕ, L.tensorPowFLT (a + b) ≅ L.tensorPowFLT a ⊗ L.tensorPowFLT b
  | 0 => (ρ_ (L.tensorPowFLT a)).symm ≪≫
      whiskerLeftIso _ (eqToIso (Scheme.Modules.tensorPow_zeroFLT L).symm)
  | b + 1 => eqToIso (Scheme.Modules.tensorPow_succFLT L (a + b)) ≪≫
      whiskerRightIso (tensorPowFLTAddIso L a b) L ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (eqToIso (Scheme.Modules.tensorPow_succFLT L b).symm)

/-- `(L ^ a) ^ b ≅ L ^ (a * b)`. -/
def tensorPowFLTMulIso {X : Scheme.{u}} (L : X.Modules) (a : ℕ) :
    ∀ b : ℕ, (L.tensorPowFLT a).tensorPowFLT b ≅ L.tensorPowFLT (a * b)
  | 0 => eqToIso ((Scheme.Modules.tensorPow_zeroFLT _).trans
      (Scheme.Modules.tensorPow_zeroFLT L).symm)
  | b + 1 => eqToIso (Scheme.Modules.tensorPow_succFLT _ b) ≪≫
      whiskerRightIso (tensorPowFLTMulIso L a b) _ ≪≫ (tensorPowFLTAddIso L (a * b) a).symm

/-- Pullback commutes with tensor powers: a chosen isomorphism (no compatibility with sections is
recorded). -/
def pullbackTensorPowFLTIso {X Y : Scheme.{u}} (g : Y ⟶ X) (L : X.Modules) (n : ℕ) :
    (Scheme.Modules.pullback g).obj (L.tensorPowFLT n) ≅
      ((Scheme.Modules.pullback g).obj L).tensorPowFLT n :=
  (Scheme.Modules.nonempty_pullback_tensorPow_iso g L n).some

/-! ## 2. Projective presentations along isomorphisms -/

/-- A projective presentation of `M` gives one of `M'` for an isomorphism `e : M ≅ M'`: the same
map to projective space, with sections transported by `e`. -/
def ProjPresentation.ofIso {R : Type u} [CommRing R] {X : Scheme.{u}} {M M' : X.Modules}
    {f : X ⟶ Spec (CommRingCat.of R)} {N : ℕ} (e : M ≅ M') (P : M.ProjPresentation f N) :
    M'.ProjPresentation f N where
  σ i := e.hom.app ⊤ (P.σ i)
  toProj := P.toProj
  toProj_π := P.toProj_π
  frame i V hV :=
    Scheme.Modules.IsFrameOn.map_iso (fun ⦃W⦄ _ hW => P.frame i W hW) e (le_top : V ≤ ⊤) hV
  app_ratio_smul i j := by
    rw [← Scheme.Modules.Hom.app_presheaf_map, ← Scheme.Modules.Hom.app_presheaf_map,
      ← Scheme.Modules.Hom.app_smul, P.app_ratio_smul]

@[simp]
theorem ProjPresentation.ofIso_toProj {R : Type u} [CommRing R] {X : Scheme.{u}}
    {M M' : X.Modules} {f : X ⟶ Spec (CommRingCat.of R)} {N : ℕ} (e : M ≅ M')
    (P : M.ProjPresentation f N) : (ProjPresentation.ofIso e P).toProj = P.toProj :=
  rfl

@[simp]
theorem ProjPresentation.ofIso_σ {R : Type u} [CommRing R] {X : Scheme.{u}}
    {M M' : X.Modules} {f : X ⟶ Spec (CommRingCat.of R)} {N : ℕ} (e : M ≅ M')
    (P : M.ProjPresentation f N) (i : Fin (N + 1)) :
    (ProjPresentation.ofIso e P).σ i = e.hom.app ⊤ (P.σ i) :=
  rfl

/-! ## 3. Regular local rings -/

/-- The local rings of `Spec ℤ[1/30]` are regular local rings (`ℤ[1/30]` is a regular ring). -/
theorem z30Base_isRegularLocalRing_stalk (y : Z30Base) :
    IsRegularLocalRing (Z30Base.presheaf.stalk y) :=
  TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_Spec (CommRingCat.of Y3RouteA.Z30) y

/-- The local rings of the moduli scheme of `B1′` are regular local rings: it is smooth over
`Spec ℤ[1/30]`. -/
theorem x1_isRegularLocalRing_stalk (hB1 : BuzzardThm21Cor23V15') (x : (leafD hB1).X.left) :
    IsRegularLocalRing ((leafD hB1).X.left.presheaf.stalk x) := by
  have := SmoothNormal.smooth_leafD hB1
  have : ∀ y : Z30Base, IsRegularLocalRing (Z30Base.presheaf.stalk y) :=
    z30Base_isRegularLocalRing_stalk
  exact TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth (leafD hB1).X.hom x

end Y3Buzzard.AbProj
