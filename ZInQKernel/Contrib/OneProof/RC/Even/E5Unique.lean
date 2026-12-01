import ZInQKernel.Contrib.OneProof.RC.Even.E5Gauss
import ZInQKernel.Contrib.OneProof.RC.Even.AppECommonModel
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.OrzechProperty

/-!
# Uniqueness of minimal models (E5, generic algebra: G1)

`isIso_hom_of_minimal` (PROVED): a homotopy equivalence between minimal complexes of finite free
modules over a local ring is an isomorphism. Hence minimal models are unique up to isomorphism.

`baseChange_minimal` (PROVED): base change along a local homomorphism keeps minimality.

Proof: for a homotopy `g ∘ f = 1 + d h + h d`, both `d h` and `h d` take values in `𝔪 • P`
(minimality), so `g_n ∘ f_n` is the identity modulo `𝔪` and therefore bijective
(`bijective_of_sub_mem_smul`: Nakayama for surjectivity, the Orzech property for injectivity);
likewise `f_n ∘ g_n`, so every `f_n` is bijective.

No local instances.
-/

noncomputable section

open CategoryTheory ZInQ.Manuscript.RC.Even.AppE

namespace ZInQ.Manuscript.RC.Even.E5

section Unique

variable {Λ : Type} [CommRing Λ] [IsLocalRing Λ]

/-- An endomorphism of a finite module that is the identity modulo `𝔪` is bijective. -/
theorem bijective_of_sub_mem_smul {M : Type} [AddCommGroup M] [Module Λ M] [Module.Finite Λ M]
    (u : M →ₗ[Λ] M) (hu : ∀ x, u x - x ∈ (IsLocalRing.maximalIdeal Λ) • (⊤ : Submodule Λ M)) :
    Function.Bijective u := by
  have hsurj : Function.Surjective u := by
    rw [← LinearMap.range_eq_top]
    refine top_le_iff.1 (Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
      (IsLocalRing.maximalIdeal_le_jacobson ⊥) fun x _ => ?_)
    have : x = u x - (u x - x) := by abel
    rw [this]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left ⟨x, rfl⟩) (Submodule.mem_sup_right (hu x))
  exact ⟨OrzechProperty.injective_of_surjective_endomorphism u hsurj, hsurj⟩

theorem d_mem_smul_of_minimal {P : CochainComplex (ModuleCat.{0} Λ) ℤ} (hmin : IsMinimalCx P)
    (i j : ℤ) (hij : i + 1 = j) (x : P.X i) :
    (P.d i j).hom x ∈ (IsLocalRing.maximalIdeal Λ) • (⊤ : Submodule Λ (P.X j)) := by
  subst hij
  exact hmin i x

theorem map_mem_smul {M N : Type} [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N]
    (h : M →ₗ[Λ] N) {y : M} (hy : y ∈ (IsLocalRing.maximalIdeal Λ) • (⊤ : Submodule Λ M)) :
    h y ∈ (IsLocalRing.maximalIdeal Λ) • (⊤ : Submodule Λ N) := by
  refine Submodule.smul_induction_on hy (fun a ha z _ => ?_) (fun y z hy hz => ?_)
  · rw [map_smul]
    exact Submodule.smul_mem_smul ha Submodule.mem_top
  · rw [map_add]
    exact Submodule.add_mem _ hy hz

/-- For a homotopy `f ≃ 1` on a minimal complex, `f` is the identity modulo `𝔪` in each degree. -/
theorem sub_mem_smul_of_homotopy {P : CochainComplex (ModuleCat.{0} Λ) ℤ} (hmin : IsMinimalCx P)
    {f : P ⟶ P} (h : Homotopy f (𝟙 P)) (n : ℤ) (x : P.X n) :
    (f.f n).hom x - x ∈ (IsLocalRing.maximalIdeal Λ) • (⊤ : Submodule Λ (P.X n)) := by
  have hc := ConcreteCategory.congr_hom (h.comm n) x
  have e : (f.f n).hom x - x =
      ((dNext n) h.hom).hom x + ((prevD n) h.hom).hom x := by
    rw [hc]
    simp only [ModuleCat.hom_add, LinearMap.add_apply, HomologicalComplex.id_f, ModuleCat.hom_id,
      LinearMap.id_apply]
    abel
  rw [e]
  refine Submodule.add_mem _ ?_ ?_
  · rw [dNext_eq h.hom (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl)]
    exact map_mem_smul (h.hom (n + 1) n).hom (hmin n x)
  · rw [prevD_eq h.hom (show (ComplexShape.up ℤ).Rel (n - 1) n by simp)]
    exact d_mem_smul_of_minimal hmin (n - 1) n (by omega) _

/-- **Minimal models are unique** (PROVED): a homotopy equivalence between minimal complexes of
finite free modules over a local ring is an isomorphism. -/
theorem isIso_hom_of_minimal {P Q : CochainComplex (ModuleCat.{0} Λ) ℤ}
    (hPfin : ∀ n, Module.Finite Λ (P.X n)) (hQfin : ∀ n, Module.Finite Λ (Q.X n))
    (hPmin : IsMinimalCx P) (hQmin : IsMinimalCx Q) (e : HomotopyEquiv P Q) : IsIso e.hom := by
  have hcomp : ∀ n, IsIso (e.hom.f n) := by
    intro n
    have := hPfin n
    have := hQfin n
    have hu := bijective_of_sub_mem_smul ((e.hom ≫ e.inv).f n).hom
      (sub_mem_smul_of_homotopy hPmin e.homotopyHomInvId n)
    have hv := bijective_of_sub_mem_smul ((e.inv ≫ e.hom).f n).hom
      (sub_mem_smul_of_homotopy hQmin e.homotopyInvHomId n)
    refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun a b hab => hu.1 ?_, fun y => ?_⟩
    · change (e.inv.f n).hom ((e.hom.f n).hom a) = (e.inv.f n).hom ((e.hom.f n).hom b)
      rw [hab]
    · obtain ⟨x, hx⟩ := hv.2 y
      exact ⟨(e.inv.f n).hom x, hx⟩
  exact HomologicalComplex.Hom.isIso_of_components e.hom

/-- **Reduction keeps minimality** (PROVED): the base change of a minimal complex along a local
homomorphism of local rings is minimal. -/
theorem baseChange_minimal {S : Type} [CommRing S] [IsLocalRing S] (ρ : Λ →+* S) [IsLocalHom ρ]
    {P : CochainComplex (ModuleCat.{0} Λ) ℤ} (hmin : IsMinimalCx P) :
    IsMinimalCx (baseChangeComplex ρ P) := by
  intro n x
  let _ : Algebra Λ S := ρ.toAlgebra
  change ((ModuleCat.extendScalars ρ).map (P.d n (n + 1))).hom x ∈
    (IsLocalRing.maximalIdeal S) • (⊤ : Submodule S (TensorProduct Λ S (P.X (n + 1))))
  have key : ∀ (s : S) (y : P.X (n + 1)),
      y ∈ (IsLocalRing.maximalIdeal Λ) • (⊤ : Submodule Λ (P.X (n + 1))) →
      (s ⊗ₜ[Λ] y : TensorProduct Λ S (P.X (n + 1))) ∈
        (IsLocalRing.maximalIdeal S) • (⊤ : Submodule S (TensorProduct Λ S (P.X (n + 1)))) := by
    intro s y hy
    refine Submodule.smul_induction_on hy (fun a ha z _ => ?_) (fun y z hy hz => ?_)
    · rw [← TensorProduct.smul_tmul, Algebra.smul_def, ← smul_eq_mul, ← TensorProduct.smul_tmul']
      refine Submodule.smul_mem_smul ?_ Submodule.mem_top
      exact map_nonunit ρ a ha
    · rw [TensorProduct.tmul_add]
      exact Submodule.add_mem _ hy hz
  induction x using TensorProduct.inductionOn with
  | tmul s m =>
    erw [ModuleCat.ExtendScalars.map_tmul]
    exact key s _ (hmin n m)
  | add x y hx hy =>
    have e := map_add ((ModuleCat.extendScalars ρ).map (P.d n (n + 1))).hom x y
    exact e ▸ Submodule.add_mem _ hx hy

end Unique

end ZInQ.Manuscript.RC.Even.E5
