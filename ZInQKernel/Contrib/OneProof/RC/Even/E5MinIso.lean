import ZInQKernel.Contrib.OneProof.RC.Even.E5Perfect
import ZInQKernel.Contrib.OneProof.RC.Even.E5Unique

/-!
# Quasi-isomorphisms between minimal complexes are isomorphisms (E5, G1)

`isIso_of_quasiIso_minimal` (PROVED): over a Noetherian local ring, a quasi-isomorphism between
minimal complexes of finite free modules that vanish in large degrees is an isomorphism of
complexes.

Proof: by the way-out argument (`tcxMap_quasiIso`; the bound is trivial since the terms vanish in
large degrees), `h ⊗ k` is a quasi-isomorphism; both `P ⊗ k` and `Q ⊗ k` have zero differentials
(minimality), so each `h_n ⊗ k` is bijective (`isIso_f_of_quasiIso_of_d_eq_zero`). A map from a
finite module to a finite free module over a local ring whose reduction is bijective is bijective
(`bijective_of_lTensor_res_bijective`: split injective by Mathlib's criterion, and its cokernel is
free with zero reduction, hence zero).

No local instances.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace ZInQ.Manuscript.RC.Even.E5

section MinIso

variable {R : Type} [CommRing R] [IsLocalRing R]

/-- A linear map from a finite module to a finite free module over a local ring whose reduction
modulo `𝔪` is bijective is bijective. -/
theorem bijective_of_lTensor_res_bijective {M N : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R M] [Module.Free R N] [Module.Finite R N]
    (u : M →ₗ[R] N)
    (hu : Function.Bijective (LinearMap.lTensor (IsLocalRing.ResidueField R) u)) :
    Function.Bijective u := by
  obtain ⟨l', hl'⟩ := (IsLocalRing.split_injective_iff_lTensor_residueField_injective u).2 hu.1
  have hinj : Function.Injective u := fun a b h => by
    have := congrArg l' h
    rwa [← LinearMap.comp_apply, hl', ← LinearMap.comp_apply, hl'] at this
  refine ⟨hinj, ?_⟩
  -- the cokernel `C = N ⧸ range u` has zero reduction
  have hex := lTensor_exact (IsLocalRing.ResidueField R) (LinearMap.exact_map_mkQ_range u)
    (Submodule.mkQ_surjective _)
  have hs := LinearMap.lTensor_surjective (IsLocalRing.ResidueField R)
    (Submodule.mkQ_surjective (LinearMap.range u))
  have hC : Subsingleton
      (TensorProduct R (IsLocalRing.ResidueField R) (N ⧸ LinearMap.range u)) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨a, rfl⟩ := hs a
    obtain ⟨b, rfl⟩ := hs b
    obtain ⟨a', rfl⟩ := hu.2 a
    obtain ⟨b', rfl⟩ := hu.2 b
    rw [(hex _).2 ⟨a', rfl⟩, (hex _).2 ⟨b', rfl⟩]
  have hC' : Subsingleton (N ⧸ LinearMap.range u) :=
    (IsLocalRing.subsingleton_tensorProduct (R := R)).1 hC
  intro y
  have : Submodule.Quotient.mk (p := LinearMap.range u) y = 0 := Subsingleton.elim _ _
  rw [Submodule.Quotient.mk_eq_zero] at this
  exact this

omit [IsLocalRing R] in
/-- Swapping the factors turns `rTensor` into `lTensor`. -/
theorem bijective_lTensor_of_rTensor {M N : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (u : M →ₗ[R] N) (K : Type) [AddCommGroup K] [Module R K]
    (h : Function.Bijective (LinearMap.rTensor K u)) :
    Function.Bijective (LinearMap.lTensor K u) := by
  have e : LinearMap.lTensor K u =
      (TensorProduct.comm R N K).toLinearMap ∘ₗ LinearMap.rTensor K u ∘ₗ
      (TensorProduct.comm R K M).toLinearMap := by
    apply TensorProduct.ext'
    intro a b
    rfl
  rw [e]
  exact (TensorProduct.comm R N K).bijective.comp (h.comp (TensorProduct.comm R K M).bijective)

/-- For complexes with zero differentials, a quasi-isomorphism is an isomorphism in each degree. -/
theorem isIso_f_of_quasiIso_of_d_eq_zero {C : Type*} [Category C] [Limits.HasZeroMorphisms C]
    [Limits.HasZeroObject C] {P Q : CochainComplex C ℤ} [∀ i, P.HasHomology i]
    [∀ i, Q.HasHomology i] (h : P ⟶ Q) [QuasiIso h] (hP : ∀ i j, P.d i j = 0)
    (hQ : ∀ i j, Q.d i j = 0) (n : ℤ) : IsIso (h.f n) := by
  have : IsIso (P.homologyπ n) := P.isIso_homologyπ (n - 1) n (by simp) (hP _ _)
  have : IsIso (Q.homologyπ n) := Q.isIso_homologyπ (n - 1) n (by simp) (hQ _ _)
  have : IsIso (P.iCycles n) := P.isIso_iCycles n (n + 1) (by simp) (hP _ _)
  have : IsIso (Q.iCycles n) := Q.isIso_iCycles n (n + 1) (by simp) (hQ _ _)
  have : IsIso (HomologicalComplex.homologyMap h n) :=
    (quasiIsoAt_iff_isIso_homologyMap h n).1 inferInstance
  have h1 : HomologicalComplex.cyclesMap h n =
      P.homologyπ n ≫ HomologicalComplex.homologyMap h n ≫ inv (Q.homologyπ n) := by
    rw [← Category.assoc, HomologicalComplex.homologyπ_naturality, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
  have : IsIso (HomologicalComplex.cyclesMap h n) := by rw [h1]; infer_instance
  have h2 : h.f n = inv (P.iCycles n) ≫ HomologicalComplex.cyclesMap h n ≫ Q.iCycles n := by
    rw [HomologicalComplex.cyclesMap_i, IsIso.inv_hom_id_assoc]
  rw [h2]
  infer_instance

variable [IsNoetherianRing R]

/-- **Quasi-isomorphisms between minimal complexes are isomorphisms** (PROVED). -/
theorem isIso_of_quasiIso_minimal {P Q : CochainComplex (ModuleCat.{0} R) ℤ} (h : P ⟶ Q)
    [QuasiIso h] (hPfree : ∀ n, Module.Free R (P.X n)) (hPfin : ∀ n, Module.Finite R (P.X n))
    (hQfree : ∀ n, Module.Free R (Q.X n)) (hQfin : ∀ n, Module.Finite R (Q.X n))
    (hPmin : IsMinimalCx P) (hQmin : IsMinimalCx Q) (b : ℤ)
    (hPb : ∀ i, b < i → Subsingleton (P.X i)) (hQb : ∀ i, b < i → Subsingleton (Q.X i)) :
    IsIso h := by
  have hPflat : ∀ n, Module.Flat R (P.X n) := fun n => by have := hPfree n; infer_instance
  have hQflat : ∀ n, Module.Flat R (Q.X n) := fun n => by have := hQfree n; infer_instance
  have hb : ∀ (X : CochainComplex (ModuleCat.{0} R) ℤ), (∀ i, b < i → Subsingleton (X.X i)) →
      ∀ M : ModuleCat.{0} R, Module.Finite R M → ∀ i, b < i →
        Subsingleton ((tcx X M).homology i) := by
    intro X hX M _ i hi
    refine subsingleton_homology_of_X i ?_
    have := hX i hi
    change Subsingleton (TensorProduct R (X.X i) M)
    infer_instance
  have hk : Module.Finite R (resMod R) := by
    change Module.Finite R (R ⧸ IsLocalRing.maximalIdeal R)
    infer_instance
  have hq := tcxMap_quasiIso h hPflat hQflat b (hb P hPb) (hb Q hQb) (resMod R) hk
  have hcomp : ∀ n, IsIso (h.f n) := by
    intro n
    have h1 := isIso_f_of_quasiIso_of_d_eq_zero (tcxMap h (resMod R))
      (tcx_res_d_eq_zero hPmin) (tcx_res_d_eq_zero hQmin) n
    have h2 : Function.Bijective (LinearMap.rTensor (IsLocalRing.ResidueField R) (h.f n).hom) :=
      ConcreteCategory.bijective_of_isIso ((tcxMap h (resMod R)).f n)
    have := hPfin n
    have := hQfree n
    have := hQfin n
    exact (ConcreteCategory.isIso_iff_bijective _).2 (bijective_of_lTensor_res_bijective _
      (bijective_lTensor_of_rTensor _ _ h2))
  exact HomologicalComplex.Hom.isIso_of_components h

end MinIso

end ZInQ.Manuscript.RC.Even.E5
