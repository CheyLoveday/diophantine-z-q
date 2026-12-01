import ZInQKernel.Contrib.OneProof.K16BadPlaceApproxSpecial
import ZInQKernel.Contrib.OneProof.K16LocalConeDeterminant

/-!
# K16 lane L4, edition 7: the determinant form at every deleted odd place

For an endomorphism `Fr` of a finite free `R`-module `V` of rank `r ≤ 2` and any `t` in an
`R`-algebra `B`, `det_B (1 - t • Fr_B) = 1 - a t + c t²` for some `a, c ∈ R`: `a = tr Fr`,
`c = det Fr` for `r = 2`; `c = 0` for `r = 1`; `a = c = 0` for `r = 0`
(`det_one_sub_smul_baseChange_form`, from the matrix statement `det_one_sub_smul_map_form`).

At a deleted odd place, with `W̄ = badFree W` (`W = coker (F_I - 1 | T(χ)^N)`) of rank `≤ 2`:

* `badDetForm`: `det (cycCone (badFreeFr W Fr) σ) = 1 - a σ⁻¹ + c σ⁻²` for some `a c : ℤ_[2]`,
  in exactly the shape of lane L3's `cycCone_det` (so that `cyc_D_ne_zero` applies);
* `finrank_badFree_le_of_surjective`: `rank W̄ ≤ rank T'` for any `ℤ₂`-linear surjection
  `T' → W` from a finite module, and `finrank_badFree_le_two_of_submodule`: `rank W̄ ≤ 2` when
  `W` is a quotient of a submodule of a module `T` of rank `2` (e.g. `T(χ)^N ⊆ T(χ)`);
* `badDetForm_of_submodule`: `badDetForm` with the rank bound discharged that way.
-/

noncomputable section

open Polynomial ZInQ.Manuscript.RC.IwasawaLimit

namespace ZInQ.Contrib.K16LocalCone

universe u v w

/-- **The matrix form.** For `N : Matrix (Fin r) (Fin r) R` with `r ≤ 2` and a ring map
`f : R →+* B`, `det (1 - t • N.map f) = 1 - f a * t + f c * t²` for some `a c : R`. -/
theorem det_one_sub_smul_map_form {R : Type u} [CommRing R] {B : Type w} [CommRing B]
    (f : R →+* B) (t : B) : ∀ (r : ℕ), r ≤ 2 → ∀ N : Matrix (Fin r) (Fin r) R,
      ∃ a c : R, (1 - t • N.map f).det = 1 - f a * t + f c * t ^ 2 := by
  intro r hr N
  interval_cases r
  · refine ⟨0, 0, ?_⟩
    rw [Matrix.det_isEmpty]
    simp
  · refine ⟨N 0 0, 0, ?_⟩
    rw [Matrix.det_unique]
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, map_zero, zero_mul, add_zero]
    have : (default : Fin 1) = 0 := rfl
    rw [this]
    ring
  · refine ⟨N.trace, N.det, ?_⟩
    have hd : (N.map f).det = f N.det := (RingHom.map_det f N).symm
    rw [det_one_sub_smul_fin_two, hd, Matrix.trace_fin_two, Matrix.trace_fin_two]
    simp only [Matrix.map_apply, map_add]
    ring

/-- **The base-changed form.** For `Fr` on a finite free `R`-module of rank `≤ 2` and `t ∈ B`,
`det_B (1 - t • Fr_B) = 1 - a t + c t²` for some `a c : R`. -/
theorem det_one_sub_smul_baseChange_form {R : Type u} [CommRing R] [StrongRankCondition R]
    {V : Type v} [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]
    {B : Type w} [CommRing B] [Algebra R B] (Fr : V →ₗ[R] V)
    (hr : Module.finrank R V ≤ 2) (t : B) :
    ∃ a c : R, LinearMap.det (1 - t • Fr.baseChange B) =
      1 - algebraMap R B a * t + algebraMap R B c * t ^ 2 := by
  let b := Module.finBasis R V
  have hm := map_sub (LinearMap.toMatrix (Algebra.TensorProduct.basis B b)
    (Algebra.TensorProduct.basis B b)) (1 : Module.End B (TensorProduct R B V))
    (t • Fr.baseChange B)
  rw [LinearMap.toMatrix_one, LinearEquiv.map_smul, LinearMap.toMatrix_baseChange] at hm
  rw [← LinearMap.det_toMatrix (Algebra.TensorProduct.basis B b), hm]
  exact det_one_sub_smul_map_form (algebraMap R B) t _ hr (LinearMap.toMatrix b b Fr)

section Bad

variable (W : Type) [AddCommGroup W] [Module ℤ_[2] W] [Module.Finite ℤ_[2] W]

/-- **The determinant form at a deleted odd place**, in the shape of `cycCone_det`: if the free
quotient `W̄ = W ⧸ tors` has rank `≤ 2`, then
`det (1 - σ⁻¹ • F̄r_Λ) = 1 - a σ⁻¹ + c σ⁻²` for some `a c : ℤ_[2]`. -/
theorem badDetForm (Fr : W →ₗ[ℤ_[2]] W) (σ : cycIwasawaRingˣ)
    (hr : Module.finrank ℤ_[2] (badFree W) ≤ 2) :
    ∃ a c : ℤ_[2], LinearMap.det (cycCone (badFreeFr W Fr) σ) =
      1 - algebraMap ℤ_[2] cycIwasawaRing a * ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) +
        algebraMap ℤ_[2] cycIwasawaRing c * ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) ^ 2 :=
  det_one_sub_smul_baseChange_form (badFreeFr W Fr) hr _

/-- `badDetForm` for the local factor `badConeDet`. -/
theorem badConeDet_form (Fr : W →ₗ[ℤ_[2]] W) (σ : cycIwasawaRingˣ)
    (hr : Module.finrank ℤ_[2] (badFree W) ≤ 2) :
    ∃ a c : ℤ_[2], badConeDet W Fr σ =
      1 - algebraMap ℤ_[2] cycIwasawaRing a * ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) +
        algebraMap ℤ_[2] cycIwasawaRing c * ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) ^ 2 :=
  badDetForm W Fr σ hr

omit [Module.Finite ℤ_[2] W] in
/-- The rank of `W̄` is at most the rank of any finite module surjecting onto `W`. -/
theorem finrank_badFree_le_of_surjective {T' : Type} [AddCommGroup T'] [Module ℤ_[2] T']
    [Module.Finite ℤ_[2] T'] (g : T' →ₗ[ℤ_[2]] W) (hg : Function.Surjective g) :
    Module.finrank ℤ_[2] (badFree W) ≤ Module.finrank ℤ_[2] T' := by
  have hs : Function.Surjective ((badTors W).mkQ ∘ₗ g) :=
    (Submodule.mkQ_surjective _).comp hg
  have h := LinearMap.finrank_range_le ((badTors W).mkQ ∘ₗ g)
  rwa [LinearMap.range_eq_top.mpr hs, finrank_top] at h

omit [Module.Finite ℤ_[2] W] in
/-- **`rank W̄ ≤ 2`** when `W` is a quotient of a submodule `p` of a finite module `T` of rank `2`
(for instance `p = T(χ)^N ⊆ T(χ)`, `W = coker (F_I - 1 | p)`). -/
theorem finrank_badFree_le_two_of_submodule {T : Type} [AddCommGroup T] [Module ℤ_[2] T]
    [Module.Finite ℤ_[2] T] (hT : Module.finrank ℤ_[2] T = 2) (p : Submodule ℤ_[2] T)
    (g : p →ₗ[ℤ_[2]] W) (hg : Function.Surjective g) :
    Module.finrank ℤ_[2] (badFree W) ≤ 2 :=
  (finrank_badFree_le_of_surjective W g hg).trans ((Submodule.finrank_le p).trans hT.le)

/-- `badDetForm` with the rank bound from a submodule of a rank-two module. -/
theorem badDetForm_of_submodule (Fr : W →ₗ[ℤ_[2]] W) (σ : cycIwasawaRingˣ) {T : Type}
    [AddCommGroup T] [Module ℤ_[2] T] [Module.Finite ℤ_[2] T]
    (hT : Module.finrank ℤ_[2] T = 2) (p : Submodule ℤ_[2] T) (g : p →ₗ[ℤ_[2]] W)
    (hg : Function.Surjective g) :
    ∃ a c : ℤ_[2], LinearMap.det (cycCone (badFreeFr W Fr) σ) =
      1 - algebraMap ℤ_[2] cycIwasawaRing a * ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) +
        algebraMap ℤ_[2] cycIwasawaRing c * ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) ^ 2 :=
  badDetForm W Fr σ (finrank_badFree_le_two_of_submodule W hT p g hg)

end Bad

end ZInQ.Contrib.K16LocalCone
