import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosE8Level
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosE8Trunc
import ZInQKernel.Contrib.OneProof.RC.Even.AppEResPos

/-!
# Appendix E: E8 along the coefficient tower

For compatible minimal two-term models `g_k : twoTermComplex D_k ⟶ posC S R_k M_k` with
`D_k = DA mod R_k` (cp30, `exists_tower_twoTerm_models`), the level-`n` specializations of `DA` over
`𝔽₂[[t]]/t^{2^n}` have cokernel and kernel of dimensions `2 (s_n − 1)` and `2 (2^n + s_n − 1)`
(`finrank_cokerT_eq`, `finrank_kerT_eq`, PROVED), given the identification of the level-`n`
coefficients with two copies of the induced module `Ind_n` (`hcoef`) and E7's dimensions
(`E7.E7G_dims`). The growth lemmas of `AppEPosGenRank` then give **E8** (`e8_tower`, PROVED):
`DA ⊗ 𝒪₀[G]` is onto and `n₁ = 2 + n₂` (tex 7480–7484, 7497–7503).

Explicit inputs: the NSW leaf (8.6.10)(ii), E7's printed leaves NSW (8.3.4), (8.3.11)(ii), (iii)
and Weber's theorem, kept as named hypotheses, and the coefficient identification `hcoef`
(the tower's mod-two level reduction, `T_k/2 ≅ E[2] ≅ 𝔽₂²` and `𝔽₂[Γ_n](κ⁻¹) ≅ Ind_n`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory CategoryTheory.Limits MonoidalCategory ZInQ.Contrib.GaloisPT

attribute [local instance] tensorTopologicalSpace tensorDiscreteTopology tensorDistribMulAction
  tensorSMulCommClass tensorContinuousSMul

attribute [local instance] ZInQ.Manuscript.RC.Even.AppE.TwTensor.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instModule
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instModuleRight
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instContinuousSMulRight
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instFinite
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.fact_one_lt_two_pow
  ZInQ.Manuscript.RC.Even.AppE.towRTop
  ZInQ.Manuscript.RC.Even.AppE.discreteTopology_towR
  ZInQ.Manuscript.RC.Even.AppE.finite_cycLevel
  ZInQ.Manuscript.RC.Even.AppE.finite_towR
  ZInQ.Manuscript.RC.Even.AppE.isLocalRing_towR
  ZInQ.Manuscript.RC.Even.AppE.isLocalHom_towRho
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instModule
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instContinuousSMul
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instFinite
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.T_free
  ZInQ.Manuscript.RC.Even.AppE.continuousSMul_towM

attribute [local instance] ZInQ.Manuscript.RC.Even.E7.indAddCommGroup
  ZInQ.Manuscript.RC.Even.E7.indModule ZInQ.Manuscript.RC.Even.E7.indTop
  ZInQ.Manuscript.RC.Even.E7.indDiscrete ZInQ.Manuscript.RC.Even.E7.indAction
  ZInQ.Manuscript.RC.Even.E7.indSMulComm ZInQ.Manuscript.RC.Even.E7.indContSMulR
  ZInQ.Manuscript.RC.Even.E7.indContSMul ZInQ.Manuscript.RC.Even.E7.indFinite

/-- The E8 specialization of a matrix over `Λ[G]`: trivial character, coefficients mod two. -/
abbrev e8Spec {nb n₁ n₂ : ℕ} (DA : Matrix (Fin n₂) (Fin n₁) (Outer.LamGroupRing nb)) :
    Matrix (Fin n₂) (Fin n₁) (PowerSeries (ZMod 2)) :=
  DA.map ((PowerSeries.map (PadicInt.toZMod (p := 2))).comp
    (Outer.charEvalB (PowerSeries ℤ_[2]) (0 : Fin nb → ZMod 2)).toRingHom)

/-- An additive equivalence of `𝔽₂`-vector spaces preserves the dimension (PROVED). -/
theorem finrank_eq_of_addEquiv {V W : Type} [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup W]
    [Module (ZMod 2) W] (e : V ≃+ W) :
    Module.finrank (ZMod 2) V = Module.finrank (ZMod 2) W :=
  (LinearEquiv.ofBijective (AddMonoidHom.toZModLinearMap 2 e.toAddMonoidHom) e.bijective).finrank_eq

section Spec

variable {nb n₁ n₂ : ℕ} (DA : Matrix (Fin n₂) (Fin n₁) (Outer.LamGroupRing nb))

/-- The cokernel of the specialization at level `n` is the cokernel of the level matrix (PROVED). -/
theorem nonempty_cokerT_addEquiv {k n : ℕ} (h : n ≤ k + 1) :
    Nonempty (cokerT (e8Spec DA) (2 ^ n) ≃+ (twoTermComplex
      (bcMat (levelTruncHom nb h) (DA.map (towLam nb k)))).homology 2) := by
  have hm : truncMat (e8Spec DA) (2 ^ n) = bcMat (levelTruncHom nb h) (DA.map (towLam nb k)) :=
    (levelTrunc_matrix nb h DA).symm
  obtain ⟨e⟩ := nonempty_coker_equiv_H2 (bcMat (levelTruncHom nb h) (DA.map (towLam nb k)))
    (𝟙 (twoTermComplex (bcMat (levelTruncHom nb h) (DA.map (towLam nb k))))) inferInstance
  have hr : LinearMap.range ((truncMat (e8Spec DA) (2 ^ n)).mulVecLin.restrictScalars (ZMod 2)) =
      (LinearMap.range (bcMat (levelTruncHom nb h) (DA.map (towLam nb k))).mulVecLin).restrictScalars
        (ZMod 2) := by
    rw [LinearMap.range_restrictScalars, hm]
  exact ⟨((Submodule.quotEquivOfEq _ _ hr).trans (Submodule.Quotient.restrictScalarsEquiv (ZMod 2)
    _)).toAddEquiv.trans (e.toAddEquiv.trans
      (homologyTwoEquivDbar (twoTermComplex
        (bcMat (levelTruncHom nb h) (DA.map (towLam nb k))))).symm.toAddEquiv)⟩

/-- The kernel of the specialization at level `n` is the kernel of the level matrix (PROVED). -/
theorem nonempty_kerT_addEquiv {k n : ℕ} (h : n ≤ k + 1) :
    Nonempty (kerT (e8Spec DA) (2 ^ n) ≃+ (twoTermComplex
      (bcMat (levelTruncHom nb h) (DA.map (towLam nb k)))).homology 1) := by
  have hm : truncMat (e8Spec DA) (2 ^ n) = bcMat (levelTruncHom nb h) (DA.map (towLam nb k)) :=
    (levelTrunc_matrix nb h DA).symm
  have hb := bijective_twoTermH1ClassMap (bcMat (levelTruncHom nb h) (DA.map (towLam nb k)))
    (𝟙 (twoTermComplex (bcMat (levelTruncHom nb h) (DA.map (towLam nb k))))) inferInstance
  have hk : LinearMap.ker ((truncMat (e8Spec DA) (2 ^ n)).mulVecLin.restrictScalars (ZMod 2)) =
      (LinearMap.ker (bcMat (levelTruncHom nb h) (DA.map (towLam nb k))).mulVecLin).restrictScalars
        (ZMod 2) := by
    rw [LinearMap.ker_restrictScalars, hm]
  exact ⟨(LinearEquiv.ofEq _ _ hk).toAddEquiv.trans ((Submodule.restrictScalarsEquiv (ZMod 2) _ _
    _).toAddEquiv.trans ((LinearEquiv.ofBijective _ hb).toAddEquiv.trans
      (twoTermHomologyOneEquiv (twoTermComplex
        (bcMat (levelTruncHom nb h) (DA.map (towLam nb k))))).symm.toAddEquiv))⟩

end Spec

/-- Some prime of `K_n` lies over `2`, so `s_n ≥ 1` (PROVED). -/
theorem one_le_sE7 {S : Finset ℕ} (h2 : 2 ∈ S) (n : ℕ) : 1 ≤ E7.sE7 h2 n := by
  have hfin := (E7.SnE7_finite h2 n).to_subtype
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmax := Int.ideal_span_isMaximal_of_prime 2
  have hker : RingHom.ker (algebraMap ℤ (NumberField.RingOfIntegers (E7.KE7 h2 n))) ≤
      Ideal.span {((2 : ℕ) : ℤ)} := by
    have hinj : Function.Injective (algebraMap ℤ (NumberField.RingOfIntegers (E7.KE7 h2 n))) :=
      RingHom.injective_int _
    rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]
    exact bot_le
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
    (S := NumberField.RingOfIntegers (E7.KE7 h2 n)) (Ideal.span {((2 : ℕ) : ℤ)}) hker
  have h2Q : ((2 : ℕ) : NumberField.RingOfIntegers (E7.KE7 h2 n)) ∈ Q := by
    have h : ((2 : ℕ) : ℤ) ∈ Ideal.under ℤ Q := by
      rw [hQP]
      exact Ideal.subset_span rfl
    rw [Ideal.under, Ideal.mem_comap] at h
    simpa using h
  have hne : Q ≠ ⊥ := by
    intro hQb
    rw [hQb, Submodule.mem_bot] at h2Q
    exact two_ne_zero (by exact_mod_cast h2Q)
  let v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers (E7.KE7 h2 n)) :=
    ⟨Q, hQ.isPrime, hne⟩
  have hv : v ∈ E7.SnE7 h2 n := ⟨2, h2, Nat.prime_two, h2Q⟩
  have : Nonempty (E7.SnE7 h2 n) := ⟨⟨v, hv⟩⟩
  exact Nat.card_pos

section Tower

variable {S : Finset ℕ} {nb : ℕ} (D : PosTowerData S nb)

/-- The level cohomology is two copies of the induced cohomology (PROVED, from `hcoef`). -/
theorem nonempty_level_addEquiv (h2 : 2 ∈ S) (hN : NSW8610ii S)
    {n₁ n₂ : ℕ} (DA : Matrix (Fin n₂) (Fin n₁) (Outer.LamGroupRing nb))
    (Dk : ∀ k, Matrix (Fin n₂) (Fin n₁) (towR nb k)) (hDA : ∀ k, DA.map (towLam nb k) = Dk k)
    (g : ∀ k, twoTermComplex (Dk k) ⟶ posC S (towR nb k) (towM D k)) (hg : ∀ k, QuasiIso (g k))
    (hcoef : ∀ (n : ℕ) (i : ℤ), Nonempty ((posC S (towR nb n) (TensorProduct (towR nb n) (towM D n)
      (E5.resS (levelTruncHom nb (Nat.le_succ n))))).homology i ≃+
        ((posC S (ZMod 2) (E7.IndE7 h2 n)).homology i ×
          (posC S (ZMod 2) (E7.IndE7 h2 n)).homology i)))
    (n : ℕ) (i : ℤ) :
    Nonempty ((twoTermComplex (bcMat (levelTruncHom nb (Nat.le_succ n))
      (DA.map (towLam nb n)))).homology i ≃+ ((posC S (ZMod 2) (E7.IndE7 h2 n)).homology i ×
        (posC S (ZMod 2) (E7.IndE7 h2 n)).homology i)) := by
  have := hg n
  have := free_towM D n
  have hf : Module.Finite (towR nb n) (E5.resS (levelTruncHom nb (Nat.le_succ n))) :=
    E5.resS_finite _ (levelTruncHom_surjective nb (Nat.le_succ n))
  rw [hDA n]
  obtain ⟨e₁⟩ := nonempty_homology_twoTerm_baseChange hN h2 ⟨n + 1, towM_two_pow_smul D n⟩
    (Dk n) (g n) (levelTruncHom nb (Nat.le_succ n)) hf i
  obtain ⟨e₂⟩ := hcoef n i
  exact ⟨e₁.trans e₂⟩

/-- The induced cohomology is finite-dimensional (PROVED, from E7's leaves). -/
theorem finite_homology_posC_indE7 (h2 : 2 ∈ S) (hN : NSW8610ii S) (hL1 : E7.NSW834 S)
    (n : ℕ) (hL2 : E7.NSW8311ii h2 n) (hL3 : E7.NSW8311iii h2 n) (hW : E7.WeberE7 h2) (i : ℤ) :
    Module.Finite (ZMod 2) ((posC S (ZMod 2) (E7.IndE7 h2 n)).homology i) := by
  have hIndM : ∃ j : ℕ, ∀ m : E7.IndE7 h2 n, (2 ^ j : ℕ) • m = 0 :=
    ⟨1, fun m => by
      rw [← Nat.cast_smul_eq_nsmul (ZMod 2), show ((2 ^ 1 : ℕ) : ZMod 2) = 0 by decide, zero_smul]⟩
  have h1 := E7.finite_H1_indRep h2 n hL1 hL2 hW
  have h2' := E7.finite_H2_indRep h2 n hL1 hL2 hL3 hW
  exact finite_homology_posC_of_h12 hN h2 hIndM (Module.finite_of_finite (ZMod 2)) h2' i

/-- **The level-`n` cokernel** (PROVED): `dim coker(DA mod t^{2^n}) = 2 dim H²(posC (Ind_n))`. -/
theorem finrank_cokerT_eq (h2 : 2 ∈ S) (hN : NSW8610ii S) (hL1 : E7.NSW834 S)
    (hL2 : ∀ n, E7.NSW8311ii h2 n) (hL3 : ∀ n, E7.NSW8311iii h2 n) (hW : E7.WeberE7 h2)
    {n₁ n₂ : ℕ} (DA : Matrix (Fin n₂) (Fin n₁) (Outer.LamGroupRing nb))
    (Dk : ∀ k, Matrix (Fin n₂) (Fin n₁) (towR nb k)) (hDA : ∀ k, DA.map (towLam nb k) = Dk k)
    (g : ∀ k, twoTermComplex (Dk k) ⟶ posC S (towR nb k) (towM D k)) (hg : ∀ k, QuasiIso (g k))
    (hcoef : ∀ (n : ℕ) (i : ℤ), Nonempty ((posC S (towR nb n) (TensorProduct (towR nb n) (towM D n)
      (E5.resS (levelTruncHom nb (Nat.le_succ n))))).homology i ≃+
        ((posC S (ZMod 2) (E7.IndE7 h2 n)).homology i ×
          (posC S (ZMod 2) (E7.IndE7 h2 n)).homology i))) (n : ℕ) :
    Module.finrank (ZMod 2) (cokerT (e8Spec DA) (2 ^ n)) =
      2 * Module.finrank (ZMod 2) ((posC S (ZMod 2) (E7.IndE7 h2 n)).homology 2) := by
  obtain ⟨e⟩ := nonempty_cokerT_addEquiv DA (Nat.le_succ n)
  obtain ⟨e'⟩ := nonempty_level_addEquiv D h2 hN DA Dk hDA g hg hcoef n 2
  have := finite_homology_posC_indE7 h2 hN hL1 n (hL2 n) (hL3 n) hW 2
  rw [finrank_eq_of_addEquiv (e.trans e'), Module.finrank_prod, two_mul]

/-- **The level-`n` kernel** (PROVED): `dim ker(DA mod t^{2^n}) = 2 dim H¹(posC (Ind_n))`. -/
theorem finrank_kerT_eq (h2 : 2 ∈ S) (hN : NSW8610ii S) (hL1 : E7.NSW834 S)
    (hL2 : ∀ n, E7.NSW8311ii h2 n) (hL3 : ∀ n, E7.NSW8311iii h2 n) (hW : E7.WeberE7 h2)
    {n₁ n₂ : ℕ} (DA : Matrix (Fin n₂) (Fin n₁) (Outer.LamGroupRing nb))
    (Dk : ∀ k, Matrix (Fin n₂) (Fin n₁) (towR nb k)) (hDA : ∀ k, DA.map (towLam nb k) = Dk k)
    (g : ∀ k, twoTermComplex (Dk k) ⟶ posC S (towR nb k) (towM D k)) (hg : ∀ k, QuasiIso (g k))
    (hcoef : ∀ (n : ℕ) (i : ℤ), Nonempty ((posC S (towR nb n) (TensorProduct (towR nb n) (towM D n)
      (E5.resS (levelTruncHom nb (Nat.le_succ n))))).homology i ≃+
        ((posC S (ZMod 2) (E7.IndE7 h2 n)).homology i ×
          (posC S (ZMod 2) (E7.IndE7 h2 n)).homology i))) (n : ℕ) :
    Module.finrank (ZMod 2) (kerT (e8Spec DA) (2 ^ n)) =
      2 * Module.finrank (ZMod 2) ((posC S (ZMod 2) (E7.IndE7 h2 n)).homology 1) := by
  obtain ⟨e⟩ := nonempty_kerT_addEquiv DA (Nat.le_succ n)
  obtain ⟨e'⟩ := nonempty_level_addEquiv D h2 hN DA Dk hDA g hg hcoef n 1
  have := finite_homology_posC_indE7 h2 hN hL1 n (hL2 n) (hL3 n) hW 1
  rw [finrank_eq_of_addEquiv (e.trans e'), Module.finrank_prod, two_mul]

/-- **E8 along the tower** (PROVED): with the coefficient identification `hcoef` and E7's
dimensions (`E7.E7G_dims`), the matrix `DA ⊗ 𝒪₀[G]` is onto and `n₁ = 2 + n₂`. -/
theorem e8_tower (h2 : 2 ∈ S) (hN : NSW8610ii S) (hL1 : E7.NSW834 S)
    (hL2 : ∀ n, E7.NSW8311ii h2 n) (hL3 : ∀ n, E7.NSW8311iii h2 n) (hW : E7.WeberE7 h2)
    {n₁ n₂ : ℕ} (DA : Matrix (Fin n₂) (Fin n₁) (Outer.LamGroupRing nb))
    (Dk : ∀ k, Matrix (Fin n₂) (Fin n₁) (towR nb k)) (hDA : ∀ k, DA.map (towLam nb k) = Dk k)
    (g : ∀ k, twoTermComplex (Dk k) ⟶ posC S (towR nb k) (towM D k)) (hg : ∀ k, QuasiIso (g k))
    (hcoef : ∀ (n : ℕ) (i : ℤ), Nonempty ((posC S (towR nb n) (TensorProduct (towR nb n) (towM D n)
      (E5.resS (levelTruncHom nb (Nat.le_succ n))))).homology i ≃+
        ((posC S (ZMod 2) (E7.IndE7 h2 n)).homology i ×
          (posC S (ZMod 2) (E7.IndE7 h2 n)).homology i))) :
    Function.Surjective (DA.map (Outer.lamGroupToOuter nb)).mulVecLin ∧ n₁ = 2 + n₂ := by
  obtain ⟨smax, hsmax⟩ := E7.sE7_bounded h2
  have hcok : ∀ n, Module.finrank (ZMod 2) (cokerT (e8Spec DA) (2 ^ n)) =
      2 * (E7.sE7 h2 n - 1) := fun n => by
    rw [finrank_cokerT_eq D h2 hN hL1 hL2 hL3 hW DA Dk hDA g hg hcoef n,
      (E7.E7G_dims h2 n hL1 (hL2 n) (hL3 n) hW).2]
  have hker : ∀ n, Module.finrank (ZMod 2) (kerT (e8Spec DA) (2 ^ n)) =
      2 * (2 ^ n + E7.sE7 h2 n - 1) := fun n => by
    rw [finrank_kerT_eq D h2 hN hL1 hL2 hL3 hW DA Dk hDA g hg hcoef n,
      (E7.E7G_dims h2 n hL1 (hL2 n) (hL3 n) hW).1]
  have hb : ∀ n, Module.finrank (ZMod 2) (cokerT (e8Spec DA) (2 ^ n)) ≤ 2 * smax := fun n => by
    rw [hcok n]
    have := hsmax n
    omega
  refine ⟨surjective_lamTwo_of_bounded DA (2 * smax) hb, ?_⟩
  refine eq_add_of_growth (e8Spec DA) 2 (2 * smax) hb (fun n => ?_) (fun n => ?_)
  · rw [hker n]
    have := hsmax n
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega
  · rw [hker n]
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have := one_le_sE7 h2 n
    omega

end Tower

end ZInQ.Manuscript.RC.Even.AppE

end
