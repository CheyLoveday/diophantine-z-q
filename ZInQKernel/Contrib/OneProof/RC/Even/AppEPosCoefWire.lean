import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosCochainGroups
import ZInQKernel.Contrib.OneProof.RC.Even.AppEResPos
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosE7Bridge

/-!
# Appendix E: positive-complex cohomology through coefficient identifications

* `nonempty_hcoef_of_equiv` (PROVED): an additive `G_S`-equivariant identification of a coefficient
  module `N` (over any discrete ring `R`) with `Ind_n × Ind_n` identifies the cohomology of
  `posC S R N` with two copies of that of `posC S 𝔽₂ Ind_n` (the input `hcoef` of `e8_tower`).
* `isZero_homology_posC_of_trivEquiv` (PROVED): if `N` is identified with `𝔽₂ × 𝔽₂` with trivial
  action, the cohomology of `posC S R N` vanishes outside degrees one and two (from E7.2's level-zero
  real surjectivity and NSW (8.6.10)(ii)); this is the residual input `hresZ`.

Both go through the integral positive complex: ring independence, coefficient transport and
products (`AppEPosCochainGroups`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory CategoryTheory.Limits ZInQ.Contrib.GaloisPT

attribute [local instance] ZInQ.Manuscript.RC.Even.E7.indAddCommGroup
  ZInQ.Manuscript.RC.Even.E7.indModule ZInQ.Manuscript.RC.Even.E7.indTop
  ZInQ.Manuscript.RC.Even.E7.indDiscrete ZInQ.Manuscript.RC.Even.E7.indAction
  ZInQ.Manuscript.RC.Even.E7.indSMulComm ZInQ.Manuscript.RC.Even.E7.indContSMulR
  ZInQ.Manuscript.RC.Even.E7.indContSMul ZInQ.Manuscript.RC.Even.E7.indFinite

/-- A discrete module has a continuous `ℤ`-action (PROVED). -/
theorem continuousSMul_int_of_discrete (N : Type) [AddCommGroup N] [TopologicalSpace N]
    [DiscreteTopology N] : ContinuousSMul ℤ N :=
  ⟨continuous_of_discreteTopology⟩

section Coef

variable {S : Finset ℕ} {R : Type} [CommRing R] [TopologicalSpace R]
  {N : Type} [AddCommGroup N] [Module R N] [TopologicalSpace N] [DiscreteTopology N]
  [DistribMulAction (GS S) N] [SMulCommClass (GS S) R N] [ContinuousSMul R N]

/-- **The level coefficients as two induced modules** (PROVED). -/
theorem nonempty_hcoef_of_equiv (h2 : 2 ∈ S) (n : ℕ)
    (e : N ≃+ (E7.IndE7 h2 n × E7.IndE7 h2 n)) (he : ∀ (σ : GS S) (m : N), e (σ • m) = σ • e m)
    (i : ℤ) :
    Nonempty ((posC S R N).homology i ≃+ ((posC S (ZMod 2) (E7.IndE7 h2 n)).homology i ×
      (posC S (ZMod 2) (E7.IndE7 h2 n)).homology i)) := by
  have := continuousSMul_int_of_discrete N
  have := continuousSMul_int_of_discrete (E7.IndE7 h2 n)
  have := continuousSMul_int_of_discrete (E7.IndE7 h2 n × E7.IndE7 h2 n)
  let e1 := homologyPosComplexIntAddEquiv (R := R) N (HrealS S) i
  let e2 := (homologyPosComplexCongr (R := ℤ) (HrealS S) e.toIntLinearEquiv he i).toLinearEquiv.toAddEquiv
  let e3 := homologyPosComplexProdAddEquiv (R := ℤ) (E7.IndE7 h2 n) (E7.IndE7 h2 n) (HrealS S) i
  let e4 := (homologyPosComplexIntAddEquiv (R := ZMod 2) (E7.IndE7 h2 n) (HrealS S) i).symm
  exact ⟨e1.trans (e2.trans (e3.trans (AddEquiv.prodCongr e4 e4)))⟩

section Triv

attribute [local instance] ZInQ.Manuscript.RC.Even.E7.trivZ2

omit [DistribMulAction (GS S) N] [SMulCommClass (GS S) R N] [ContinuousSMul R N] in
theorem smulCommClass_trivZ2 : SMulCommClass (GS S) (ZMod 2) (ZMod 2) where
  smul_comm _ _ _ := rfl

omit [DistribMulAction (GS S) N] [SMulCommClass (GS S) R N] [ContinuousSMul R N] in
theorem continuousSMul_trivZ2 : ContinuousSMul (GS S) (ZMod 2) :=
  ⟨continuous_snd⟩

attribute [local instance] smulCommClass_trivZ2 continuousSMul_trivZ2

/-- **The trivial coefficient `𝔽₂`** (PROVED): its positive cohomology vanishes outside degrees
one and two (E7.2 at level zero and NSW (8.6.10)(ii)). -/
theorem isZero_homology_posC_F2 (hN : NSW8610ii S) (h2 : 2 ∈ S) (i : ℤ) (hi1 : i ≠ 1)
    (hi2 : i ≠ 2) : IsZero ((posC S (ZMod 2) (ZMod 2)).homology i) := by
  have hsurj : Function.Surjective
      (resCohomology (TauCeti.ofDiscreteModule (ZMod 2) (GS S) (ZMod 2)) (HrealS S) 2).hom := by
    have h := surjective_resCohomology_F2_two h2
    exact h
  have hM : ∃ k : ℕ, ∀ m : ZMod 2, (2 ^ k : ℕ) • m = 0 :=
    ⟨1, fun m => by
      rw [← Nat.cast_smul_eq_nsmul (ZMod 2), show ((2 ^ 1 : ℕ) : ZMod 2) = 0 by decide, zero_smul]⟩
  exact isZero_homology_posC_of_ne hN h2 hM hsurj i hi1 hi2

/-- **The residual coefficient** (PROVED): if `N ≃ 𝔽₂ × 𝔽₂` with trivial action, the cohomology of
`posC S R N` vanishes outside degrees one and two. -/
theorem isZero_homology_posC_of_trivEquiv (hN : NSW8610ii S) (h2 : 2 ∈ S)
    (e : N ≃+ (ZMod 2 × ZMod 2)) (he : ∀ (σ : GS S) (m : N), e (σ • m) = e m)
    (i : ℤ) (hi1 : i ≠ 1) (hi2 : i ≠ 2) : IsZero ((posC S R N).homology i) := by
  have := continuousSMul_int_of_discrete N
  have := continuousSMul_int_of_discrete (ZMod 2)
  have := continuousSMul_int_of_discrete (ZMod 2 × ZMod 2)
  let e1 := homologyPosComplexIntAddEquiv (R := R) N (HrealS S) i
  let e2 := (homologyPosComplexCongr (R := ℤ) (HrealS S) e.toIntLinearEquiv
    (fun σ m => he σ m) i).toLinearEquiv.toAddEquiv
  let e3 := homologyPosComplexProdAddEquiv (R := ℤ) (ZMod 2) (ZMod 2) (HrealS S) i
  let e4 := (homologyPosComplexIntAddEquiv (R := ZMod 2) (ZMod 2) (HrealS S) i).symm
  have hz := isZero_homology_posC_F2 (S := S) hN h2 i hi1 hi2
  have hsub : Subsingleton ((posC S (ZMod 2) (ZMod 2)).homology i) :=
    ModuleCat.subsingleton_of_isZero hz
  have hsub2 : Subsingleton (((posC S (ZMod 2) (ZMod 2)).homology i) ×
      ((posC S (ZMod 2) (ZMod 2)).homology i)) := inferInstance
  have hsubN : Subsingleton ((posC S R N).homology i) :=
    (e1.trans (e2.trans (e3.trans (AddEquiv.prodCongr e4 e4)))).toEquiv.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

end Triv

end Coef

end ZInQ.Manuscript.RC.Even.AppE

end
