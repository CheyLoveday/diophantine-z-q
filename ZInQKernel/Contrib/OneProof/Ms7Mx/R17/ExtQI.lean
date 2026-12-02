import ZInQKernel.Contrib.RC53Assist.IntegralDuality.ReductionDetection
import ZInQKernel.Contrib.OneProof.Ms7Mx.R17.RedPair

/-!
# Extension of scalars to `ℤ/2` preserves quasi-isomorphisms of torsion-free complexes

An acyclic complex of `2`-torsion-free `ℤ₂`-modules stays acyclic after `ℤ/2 ⊗ –`, elementwise.
Through the mapping cone, a quasi-isomorphism of complexes of `2`-torsion-free modules stays a
quasi-isomorphism after extension of scalars.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R17.ExtQI

open CategoryTheory CategoryTheory.Limits TensorProduct
open ZInQ.Contrib.RC53Assist.IntegralDuality

/-- The extension-of-scalars functor on complexes. -/
abbrev extMap := (ModuleCat.extendScalars (PadicInt.toZMod (p := 2))).mapHomologicalComplex
  (ComplexShape.up ℤ)

theorem exact_d (K : CochainComplex (ModuleCat ℤ_[2]) ℤ) (hK : K.Acyclic) (i j l : ℤ)
    (hij : i + 1 = j) (hjl : j + 1 = l) : Function.Exact (K.d i j).hom (K.d j l).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((K.exactAt_iff' i j l (by simp; omega) (by simp; omega)).1 (hK j))

theorem d_d_apply (K : CochainComplex (ModuleCat ℤ_[2]) ℤ) (i j l : ℤ) (x : K.X i) :
    (K.d j l).hom ((K.d i j).hom x) = 0 := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, K.d_comp_d]
  rfl

/-- **Acyclicity survives extension of scalars** for `2`-torsion-free terms. -/
theorem acyclic_ext (K : CochainComplex (ModuleCat ℤ_[2]) ℤ) (hK : K.Acyclic)
    (hreg : ∀ n, IsSMulRegular (K.X n) (2 : ℤ_[2])) : (extMap.obj K).Acyclic := by
  let : Algebra ℤ_[2] (ZMod 2) := (PadicInt.toZMod (p := 2)).toAlgebra
  have h20 : (2 : ℤ_[2]) • (1 : ZMod 2) = 0 := by
    rw [Algebra.smul_def, mul_one]
    exact ZInQ.Contrib.OneProof.Ms7Mx.R17.RedPair.toZMod_two
  intro n
  apply ((extMap.obj K).exactAt_iff' (n - 1) n (n + 1) (by simp) (by simp)).2
  apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
  change Function.Exact ((K.d (n - 1) n).hom.baseChange (ZMod 2))
    ((K.d n (n + 1)).hom.baseChange (ZMod 2))
  intro t
  constructor
  · intro ht
    obtain ⟨k, rfl⟩ := exists_one_tmul_eq toZMod_two_surjective t
    rw [LinearMap.baseChange_tmul] at ht
    obtain ⟨w, hw⟩ := exists_eq_smul_of_one_tmul_eq_zero toZMod_two_surjective ker_toZMod_two ht
    have hw2 : (K.d (n + 1) (n + 1 + 1)).hom w = 0 := by
      apply hreg (n + 1 + 1)
      change (2 : ℤ_[2]) • (K.d (n + 1) (n + 1 + 1)).hom w = (2 : ℤ_[2]) • 0
      rw [smul_zero, ← map_smul, ← hw, d_d_apply]
    obtain ⟨v, hv⟩ := (exact_d K hK n (n + 1) (n + 1 + 1) rfl rfl w).mp hw2
    have hk2 : (K.d n (n + 1)).hom (k - (2 : ℤ_[2]) • v) = 0 := by
      rw [map_sub, map_smul, hv, ← hw, sub_self]
    obtain ⟨u, hu⟩ := (exact_d K hK (n - 1) n (n + 1) (by omega) rfl _).mp hk2
    refine ⟨(1 : ZMod 2) ⊗ₜ u, ?_⟩
    rw [LinearMap.baseChange_tmul, hu, TensorProduct.tmul_sub, ← TensorProduct.smul_tmul, h20,
      TensorProduct.zero_tmul, sub_zero]
  · rintro ⟨s, rfl⟩
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, ← ModuleCat.hom_comp, K.d_comp_d,
      ModuleCat.hom_zero, LinearMap.baseChange_zero, LinearMap.zero_apply]

/-- **Extension of scalars preserves quasi-isomorphisms** of `2`-torsion-free complexes. -/
theorem quasiIso_ext {P Q : CochainComplex (ModuleCat ℤ_[2]) ℤ} (f : P ⟶ Q)
    (hP : ∀ n, IsSMulRegular (P.X n) (2 : ℤ_[2])) (hQ : ∀ n, IsSMulRegular (Q.X n) (2 : ℤ_[2]))
    (hf : QuasiIso f) : QuasiIso (extMap.map f) := by
  apply (quasiIso_iff_mappingCone_acyclic _).2
  have hc := (quasiIso_iff_mappingCone_acyclic f).1 hf
  have hK := acyclic_ext (CochainComplex.mappingCone f) hc (fun n x y hxy => by
    apply (mappingConeXEquiv f n).injective
    have h := congrArg (mappingConeXEquiv f n) hxy
    change mappingConeXEquiv f n ((2 : ℤ_[2]) • x) = mappingConeXEquiv f n ((2 : ℤ_[2]) • y) at h
    rw [map_smul, map_smul] at h
    exact Prod.ext (hP _ (congrArg Prod.fst h)) (hQ _ (congrArg Prod.snd h)))
  let e := HomologicalComplex.homotopyCofiber.mapHomologicalComplexObjIso f
    (ModuleCat.extendScalars (PadicInt.toZMod (p := 2)))
  intro n
  exact (exactAt_iff_of_quasiIsoAt e.hom n).1 (hK n)

end ZInQ.Contrib.OneProof.Ms7Mx.R17.ExtQI
