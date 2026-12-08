import ZInQKernel.Contrib.OneProof.PazukiGlobalDescent.NormalizedDescent
import ZInQKernel.Contrib.CloudW07JacobiansCurves.Jacobian.AlgebraicGeometry.Picard.Field

/-! Recovery of the given class on the original field fibre. Uncompiled. -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.Scheme

namespace ZInQ.PazukiGlobalDescent

variable {k R F : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing R] [IsDomain R] [Algebra k R] [Field F] [Algebra k F] (A : PkgI3.AbVar k)

private def fieldPoint (ρ : R →ₐ[k] F) : affineParameter k F ⟶ affineParameter k R :=
  Over.homMk (Spec.map (CommRingCat.ofHom ρ.toRingHom)) (by
    change Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k R)) = Spec.map (CommRingCat.ofHom (algebraMap k F))
    rw [← Spec.map_comp]
    congr 1
    ext a
    exact ρ.commutes a)

/-- The fibre for the original map R → F, kept distinct from the chosen
k-valued specialization used in scalar rigidity. -/
def fieldFiber (ρ : R →ₐ[k] F) :
    A.X ⊗ affineParameter k F ⟶ A.X ⊗ affineParameter k R :=
  𝟙 A.X ⊗ₘ fieldPoint ρ

abbrev specialClass (t₀ : R →ₐ[k] k) (L : (A.X ⊗ affineParameter k R).left.Pic) :
    A.X.left.Pic := Pic.map (specialFiber A t₀).left L

/-- The difference from the constant special class, allowing a normalization
factor pulled back from the parameter. -/
abbrev normalizedDifference (t₀ : R →ₐ[k] k)
    (L : (A.X ⊗ affineParameter k R).left.Pic) (P : (affineParameter k R).left.Pic) :
    (A.X ⊗ affineParameter k R).left.Pic :=
  L * (Pic.map (fst A.X (affineParameter k R)).left (specialClass A t₀ L) *
    Pic.map (snd A.X (affineParameter k R)).left P)⁻¹

private theorem normalizedDifference_special (t₀ : R →ₐ[k] k)
    (L : (A.X ⊗ affineParameter k R).left.Pic) (P : (affineParameter k R).left.Pic) :
    Pic.map (specialFiber A t₀).left (normalizedDifference A t₀ L P) = 1 := by
  let i := (specialFiber A t₀).left
  let p := (fst A.X (affineParameter k R)).left
  let q := (snd A.X (affineParameter k R)).left
  have hp : i ≫ p = 𝟙 A.X.left :=
    congrArg (fun g => g.left) (lift_fst (𝟙 A.X) (toUnit _ ≫ parameterPoint t₀))
  have hq : i ≫ q = A.X.hom ≫ (parameterPoint t₀).left :=
    congrArg (fun g => g.left) (lift_snd (𝟙 A.X) (toUnit _ ≫ parameterPoint t₀))
  have hzero : Pic.map (parameterPoint t₀).left P = 1 :=
    Subsingleton.elim (α := (Spec (.of k)).Pic) _ _
  change Pic.mapHom i (L * (Pic.map p (Pic.map i L) * Pic.map q P)⁻¹) = 1
  simp only [map_mul, map_inv, Pic.mapHom_apply]
  rw [← Pic.map_comp i p, hp, Pic.map_id, ← Pic.map_comp i q, hq, Pic.map_comp,
    hzero, Pic.map_one, mul_one, mul_inv_cancel]

/-- Recover the prescribed field fibre using the special class over k, with
the relative doubling identity as the input from the spread argument. -/
theorem recover_class_on_field_fiber (t₀ : R →ₐ[k] k) (ρ : R →ₐ[k] F)
    (L : (A.X ⊗ affineParameter k R).left.Pic) (P : (affineParameter k R).left.Pic)
    (hdouble : Pic.map (cover A (affineParameter k R)).left
      (normalizedDifference A t₀ L P) = 1) :
    Pic.map (fieldFiber A ρ).left L =
      Pic.map (fst A.X (affineParameter k F)).left (specialClass A t₀ L) := by
  let p := (fst A.X (affineParameter k R)).left
  let q := (snd A.X (affineParameter k R)).left
  let j := (fieldFiber A ρ).left
  let M := specialClass A t₀ L
  have hp : j ≫ p = (fst A.X (affineParameter k F)).left := by
    have h := tensorHom_fst (𝟙 A.X) (fieldPoint ρ)
    rw [Category.comp_id] at h
    exact congrArg (fun g => g.left) h
  have hq : j ≫ q = (snd A.X (affineParameter k F)).left ≫ (fieldPoint ρ).left :=
    congrArg (fun g => g.left) (tensorHom_snd (𝟙 A.X) (fieldPoint ρ))
  have hzero : Pic.map (fieldPoint ρ).left P = 1 :=
    Subsingleton.elim (α := (Spec (.of F)).Pic) _ _
  have h := normalized_class_eq_one A t₀ (normalizedDifference A t₀ L P) hdouble
    (normalizedDifference_special A t₀ L P)
  change L * (Pic.map p M * Pic.map q P)⁻¹ = 1 at h
  have hL : L = Pic.map p M * Pic.map q P := by
    have ht := congrArg (fun c => c * (Pic.map p M * Pic.map q P)) h
    simpa only [mul_assoc, inv_mul_cancel, mul_one, one_mul] using ht
  change Pic.map j L = _
  rw [hL, Pic.map_mul, ← Pic.map_comp j p, hp, ← Pic.map_comp j q, hq, Pic.map_comp,
    hzero, Pic.map_one, mul_one]

/-- Symmetry on the spread class survives on its chosen special class. -/
theorem specialClass_symmetric (t₀ : R →ₐ[k] k) (L : (A.X ⊗ affineParameter k R).left.Pic)
    (hL : Pic.map ((GrpObj.inv (X := A.X)) ⊗ₘ 𝟙 (affineParameter k R)).left L = L) :
    Pic.map (GrpObj.inv (X := A.X)).left (specialClass A t₀ L) = specialClass A t₀ L := by
  change Pic.map (GrpObj.inv (X := A.X)).left (Pic.map (specialFiber A t₀).left L) = _
  rw [← Pic.map_comp]
  have h := (specialFiber_naturality A t₀ (GrpObj.inv (X := A.X))).symm
  rw [show (GrpObj.inv (X := A.X)).left ≫ (specialFiber A t₀).left =
      (specialFiber A t₀).left ≫
        ((GrpObj.inv (X := A.X)) ⊗ₘ 𝟙 (affineParameter k R)).left
    from congrArg (fun g => g.left) h, Pic.map_comp, hL]

end ZInQ.PazukiGlobalDescent
