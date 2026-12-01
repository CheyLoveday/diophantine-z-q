import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosTwoTerm
import ZInQKernel.Contrib.OneProof.RC.Even.AppEColsGeneric

/-!
# Appendix E: the positive model and its normalized two-term model from a two-term complex

The 11/5 manuscript (`diophantine_zq.tex`), Appendix E, tex 7496–7506 and 7517–7531. Let `D` be a
matrix over `Λ[G]` with `n₁ = 2 + n₂` columns whose base change `D_B` to `B = 𝒪₀[G]` is surjective.
Over the local ring `B` some ordering `e₀` of the columns has an invertible pivot block
`D_p = (D_B)_{·, e₀ (inr ·)}` (`exists_pivot_unit_of_surjective`). With `u = det D_p`:

* the sections `s_B j` (column `j` of `u⁻¹ · adj(D_p)`, placed at the pivot columns) satisfy
  `D_B s_B j = e_j`;
* the kernel vectors `κ_k = e_{e₀ (inl k)} − ∑ⱼ (D_B)_{j, e₀ (inl k)} s_B j` satisfy `D_B κ_k = 0`;
* reindexed along `e₀`, the matrix `[κ₀, κ₁ | s_B]` is block lower triangular `[[1, 0], [*, D_p⁻¹]]`,
  so with `τ₀ = u κ₀`, `τ₁ = κ₁` the normalization `det[τ₀, τ₁ | s_B] = 1` holds;
* `τ₀, τ₁` form a basis of `ker D_B`, so their classes `t₀, t₁` form a basis of `H¹(P ⊗ B)` and
  `t₀ ∧ t₁` generates `⋀²H¹(P ⊗ B)`;
* the residual complex is the two-term complex of the reduced matrix, which is surjective over the
  residue field, so the residual dimensions are `0, 2, 0`.

All PROVED: `posModelOfTwoTerm` (the positive model `EvenPosModel` on `P = [Λ[G]^{n₁} → Λ[G]^{n₂}]`
with given classes `aΛ`, `bΛ`) and `twoTermNormOfTwoTerm` (its normalized two-term model, with
`g₀ = 𝟙` and the ordering `e₀`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory ZInQ.Manuscript.RC.Even.Outer

attribute [local instance] isLocalRing_lamTwoGroupRing

/-! ## Pivot sections and normalized kernel vectors over a commutative ring -/

section PivotGeneric

variable {B : Type} [CommRing B] {n₁ n₂ : ℕ} (DB : Matrix (Fin n₂) (Fin n₁) B)
  (e₀ : Fin 2 ⊕ Fin n₂ ≃ Fin n₁)

/-- The sections `u⁻¹ · adjSections` (`u` the pivot determinant). -/
def renormSec (j : Fin n₂) : Fin n₁ → B :=
  Ring.inverse (pivotBlock DB e₀).det • adjSections DB e₀ j

theorem renormSec_mulVec (hpiv : IsUnit (pivotBlock DB e₀).det) (j : Fin n₂) :
    DB.mulVec (renormSec DB e₀ j) = Pi.single j 1 := by
  rw [renormSec, Matrix.mulVec_smul, mulVec_adjSections, smul_smul,
    Ring.inverse_mul_cancel _ hpiv, one_smul]

theorem renormSec_inl (j : Fin n₂) (k : Fin 2) : renormSec DB e₀ j (e₀ (Sum.inl k)) = 0 := by
  simp [renormSec, adjSections]

theorem renormSec_inr (j j' : Fin n₂) :
    renormSec DB e₀ j (e₀ (Sum.inr j')) = (pivotBlock DB e₀)⁻¹ j' j := by
  simp [renormSec, adjSections, Matrix.inv_def]

/-- The kernel vector `κ_k = e_{e₀ (inl k)} − ∑ⱼ D_{j, e₀ (inl k)} s_j`. -/
def renormKer (k : Fin 2) : Fin n₁ → B :=
  Pi.single (e₀ (Sum.inl k)) 1 - ∑ j, DB j (e₀ (Sum.inl k)) • renormSec DB e₀ j

theorem renormKer_mulVec (hpiv : IsUnit (pivotBlock DB e₀).det) (k : Fin 2) :
    DB.mulVec (renormKer DB e₀ k) = 0 := by
  rw [renormKer, Matrix.mulVec_sub, Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul, renormSec_mulVec DB e₀ hpiv, Matrix.mulVec_single_one]
  funext i
  simp [Finset.sum_apply, Pi.single_apply, Matrix.col_apply]

theorem renormKer_inl (k k' : Fin 2) :
    renormKer DB e₀ k (e₀ (Sum.inl k')) = if k' = k then 1 else 0 := by
  simp [renormKer, Finset.sum_apply, renormSec_inl, Pi.single_apply]

/-- The normalized kernel vectors `τ₀ = u κ₀`, `τ₁ = κ₁`. -/
def renormTau (k : Fin 2) : Fin n₁ → B :=
  ![(pivotBlock DB e₀).det • renormKer DB e₀ 0, renormKer DB e₀ 1] k

theorem renormTau_mulVec (hpiv : IsUnit (pivotBlock DB e₀).det) (k : Fin 2) :
    DB.mulVec (renormTau DB e₀ k) = 0 := by
  fin_cases k
  · simp [renormTau, Matrix.mulVec_smul, renormKer_mulVec DB e₀ hpiv]
  · simp [renormTau, renormKer_mulVec DB e₀ hpiv]

/-- `τ_k` as an element of `ker D`. -/
def renormTauKer (hpiv : IsUnit (pivotBlock DB e₀).det) (k : Fin 2) :
    LinearMap.ker DB.mulVecLin :=
  ⟨renormTau DB e₀ k, LinearMap.mem_ker.mpr (renormTau_mulVec DB e₀ hpiv k)⟩

/-- The columns matrix, reindexed along `e₀`, is block lower triangular when the sections vanish
at the columns `e₀ (inl k)`. -/
theorem renorm_submatrix_colsMatrix (h : Fin 2 → Fin n₁ → B) (s : Fin n₂ → Fin n₁ → B)
    (hs : ∀ j k, s j (e₀ (Sum.inl k)) = 0) :
    (colsMatrix e₀ h s).submatrix e₀ e₀ =
      Matrix.fromBlocks (Matrix.of fun k' k => h k (e₀ (Sum.inl k'))) 0
        (Matrix.of fun j' k => h k (e₀ (Sum.inr j'))) (Matrix.of fun j' j => s j (e₀ (Sum.inr j'))) := by
  ext a b
  rcases a with k' | j' <;> rcases b with k | j <;> simp [colsMatrix, hs]

/-- **The normalization `det[τ₀, τ₁ | s] = 1`** (PROVED). -/
theorem renorm_det_colsMatrix (hpiv : IsUnit (pivotBlock DB e₀).det) :
    (colsMatrix e₀ (renormTau DB e₀) (renormSec DB e₀)).det = 1 := by
  rw [← Matrix.det_submatrix_equiv_self e₀,
    renorm_submatrix_colsMatrix e₀ _ _ (fun j k => renormSec_inl DB e₀ j k),
    Matrix.det_fromBlocks_zero₁₂]
  have hA : (Matrix.of fun k' k => renormTau DB e₀ k (e₀ (Sum.inl k'))).det =
      (pivotBlock DB e₀).det := by
    rw [Matrix.det_fin_two]
    simp [renormTau, renormKer_inl]
  have hD : (Matrix.of fun j' j => renormSec DB e₀ j (e₀ (Sum.inr j'))) = (pivotBlock DB e₀)⁻¹ := by
    ext j' j
    simp [renormSec_inr]
  rw [hA, hD, Matrix.det_nonsing_inv, Ring.mul_inverse_cancel _ hpiv]

theorem renorm_det_colsMatrix_ker (hpiv : IsUnit (pivotBlock DB e₀).det) :
    (colsMatrix e₀ (fun k => ((renormTauKer DB e₀ hpiv k : LinearMap.ker DB.mulVecLin) :
      Fin n₁ → B)) (renormSec DB e₀)).det = 1 :=
  renorm_det_colsMatrix DB e₀ hpiv

/-- A vector of `ker D` vanishing at the columns `e₀ (inl k)` is zero (PROVED). -/
theorem renorm_eq_zero_of_inl (hpiv : IsUnit (pivotBlock DB e₀).det) (w : Fin n₁ → B)
    (hw : DB.mulVec w = 0) (hinl : ∀ k, w (e₀ (Sum.inl k)) = 0) : w = 0 := by
  have h1 : (pivotBlock DB e₀).mulVec (fun j => w (e₀ (Sum.inr j))) = 0 := by
    funext i
    have h := congrFun hw i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h ⊢
    rw [← e₀.sum_comp, Fintype.sum_sum_type] at h
    simpa [pivotBlock, hinl] using h
  have h2 : (fun j => w (e₀ (Sum.inr j))) = 0 := by
    have h := congrArg (pivotBlock DB e₀)⁻¹.mulVec h1
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hpiv, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h
  funext c
  obtain ⟨a, rfl⟩ := e₀.surjective c
  rcases a with k | j
  · exact hinl k
  · exact congrFun h2 j

/-- **`τ₀, τ₁` form a basis of `ker D`** (PROVED). -/
def renormBasis (hpiv : IsUnit (pivotBlock DB e₀).det) :
    Module.Basis (Fin 2) B (LinearMap.ker DB.mulVecLin) :=
  Module.Basis.mk (v := renormTauKer DB e₀ hpiv)
    (by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hv : ∀ c, ∑ i, g i * renormTau DB e₀ i c = 0 := by
        intro c
        have h := congrArg (fun x : LinearMap.ker DB.mulVecLin => (x : Fin n₁ → B) c) hg
        simpa [renormTauKer, Finset.sum_apply] using h
      have h0 := hv (e₀ (Sum.inl 0))
      have h1 := hv (e₀ (Sum.inl 1))
      simp [Fin.sum_univ_two, renormTau, renormKer_inl] at h0 h1
      intro i
      fin_cases i
      · exact hpiv.mul_left_eq_zero.mp h0
      · exact h1)
    (by
      rintro ⟨v, hv⟩ -
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨![Ring.inverse (pivotBlock DB e₀).det * v (e₀ (Sum.inl 0)), v (e₀ (Sum.inl 1))], ?_⟩
      apply Subtype.ext
      have hv' : DB.mulVec v = 0 := LinearMap.mem_ker.mp hv
      have hw := renorm_eq_zero_of_inl DB e₀ hpiv
        (v - ∑ i, ![Ring.inverse (pivotBlock DB e₀).det * v (e₀ (Sum.inl 0)),
          v (e₀ (Sum.inl 1))] i • renormTau DB e₀ i)
        (by
          rw [Matrix.mulVec_sub, Matrix.mulVec_sum, hv']
          simp [Matrix.mulVec_smul, renormTau_mulVec DB e₀ hpiv])
        (by
          intro k
          have hinv := Ring.inverse_mul_cancel _ hpiv
          fin_cases k
          · simp [Fin.sum_univ_two, renormTau, renormKer_inl]
            linear_combination (-v (e₀ (Sum.inl 0))) * hinv
          · simp [Fin.sum_univ_two, renormTau, renormKer_inl])
      rw [Submodule.coe_sum]
      simp only [Submodule.coe_smul]
      exact (sub_eq_zero.mp hw).symm)

theorem renormBasis_apply (hpiv : IsUnit (pivotBlock DB e₀).det) (k : Fin 2) :
    renormBasis DB e₀ hpiv k = renormTauKer DB e₀ hpiv k :=
  Module.Basis.mk_apply _ _ k

end PivotGeneric

/-! ## Pivots over a local ring -/

/-- **A pivot over a local ring**: a surjective matrix with `n₁ = 2 + n₂` columns has an ordering
with invertible pivot block (PROVED: reduce to the residue field, `exists_pivot_of_surjective`). -/
theorem renorm_exists_pivot {B : Type} [CommRing B] [IsLocalRing B] {n₁ n₂ : ℕ}
    (DB : Matrix (Fin n₂) (Fin n₁) B) (hn : n₁ = 2 + n₂) (hsurj : Function.Surjective DB.mulVecLin) :
    ∃ e₀ : Fin 2 ⊕ Fin n₂ ≃ Fin n₁, IsUnit (pivotBlock DB e₀).det := by
  classical
  have hsurjK : Function.Surjective (DB.map (IsLocalRing.residue B)).mulVecLin := by
    intro w
    choose w' hw' using fun i => IsLocalRing.residue_surjective (R := B) (w i)
    obtain ⟨v, hv⟩ := hsurj w'
    refine ⟨fun c => IsLocalRing.residue B (v c), ?_⟩
    rw [Matrix.mulVecLin_apply] at hv ⊢
    funext i
    have h := RingHom.map_mulVec (IsLocalRing.residue B) DB v i
    rw [hv] at h
    exact h.symm.trans (hw' i)
  obtain ⟨e₀, he₀⟩ := exists_pivot_of_surjective (DB.map (IsLocalRing.residue B)) hn hsurjK
  refine ⟨e₀, ?_⟩
  rw [pivotBlock_map] at he₀
  exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mp he₀

/-! ## The two-term complex: finiteness and homology -/

section TwoTermHomology

variable {R : Type} [CommRing R] {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] (D : Matrix ι₂ ι₁ R)

theorem renorm_free [Fintype ι₂] (i : ℤ) : Module.Free R ((twoTermComplex D).X i) := by
  by_cases h1 : i = 1
  · subst h1
    exact Module.Free.of_equiv
      (HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom D.mulVecLin) twoTermRel12).toLinearEquiv.symm
  by_cases h2 : i = 2
  · subst h2
    exact Module.Free.of_equiv (HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom D.mulVecLin)
      twoTermRel12 (by decide)).toLinearEquiv.symm
  have := ModuleCat.subsingleton_of_isZero (HomologicalComplex.isZero_double_X
    (ModuleCat.ofHom D.mulVecLin) twoTermRel12 i h1 h2)
  exact Module.Free.of_subsingleton R _

theorem renorm_finite [Fintype ι₂] (i : ℤ) : Module.Finite R ((twoTermComplex D).X i) := by
  by_cases h1 : i = 1
  · subst h1
    exact Module.Finite.equiv
      (HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom D.mulVecLin) twoTermRel12).toLinearEquiv.symm
  by_cases h2 : i = 2
  · subst h2
    exact Module.Finite.equiv (HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom D.mulVecLin)
      twoTermRel12 (by decide)).toLinearEquiv.symm
  have := ModuleCat.subsingleton_of_isZero (HomologicalComplex.isZero_double_X
    (ModuleCat.ofHom D.mulVecLin) twoTermRel12 i h1 h2)
  exact Module.Finite.of_finite

theorem renorm_bdd : ∃ a b : ℤ, ∀ i, (i < a ∨ b < i) → Subsingleton ((twoTermComplex D).X i) := by
  refine ⟨1, 2, fun i hi => ModuleCat.subsingleton_of_isZero (HomologicalComplex.isZero_double_X
    (ModuleCat.ofHom D.mulVecLin) twoTermRel12 i (by omega) (by omega))⟩

theorem renorm_finrank_homology_one :
    Module.finrank R ((twoTermComplex D).homology 1) =
      Module.finrank R (LinearMap.ker D.mulVecLin) := by
  have hb := bijective_twoTermH1ClassMap D (𝟙 (twoTermComplex D)) inferInstance
  exact ((twoTermHomologyOneEquiv (twoTermComplex D)).trans
    (LinearEquiv.ofBijective _ hb).symm).finrank_eq

theorem renorm_isZero_homology_of_ne (i : ℤ) (h1 : i ≠ 1) (h2 : i ≠ 2) :
    Limits.IsZero ((twoTermComplex D).homology i) :=
  HomologicalComplex.ExactAt.isZero_homology (ShortComplex.exact_of_isZero_X₂ _
    (HomologicalComplex.isZero_double_X (ModuleCat.ofHom D.mulVecLin) twoTermRel12 i h1 h2))

theorem renorm_isZero_homology_two (hsurj : Function.Surjective D.mulVecLin) :
    Limits.IsZero ((twoTermComplex D).homology 2) := by
  have hex : (twoTermComplex D).ExactAt 2 := by
    rw [HomologicalComplex.exactAt_iff' _ 1 2 3 (by rw [CochainComplex.prev]; norm_num)
      (by rw [CochainComplex.next]; norm_num)]
    have hg : ((twoTermComplex D).sc' 1 2 3).g = 0 :=
      (HomologicalComplex.isZero_double_X (ModuleCat.ofHom D.mulVecLin) twoTermRel12 3
        (by decide) (by decide)).eq_of_tgt _ _
    rw [ShortComplex.exact_iff_epi _ hg]
    change Epi ((twoTermComplex D).d 1 2)
    rw [HomologicalComplex.double_d _ _ (by decide)]
    have : Epi (ModuleCat.ofHom D.mulVecLin :
        ModuleCat.of R (ι₁ → R) ⟶ ModuleCat.of R (ι₂ → R)) :=
      (ModuleCat.epi_iff_surjective _).mpr hsurj
    infer_instance
  exact hex.isZero_homology

theorem renorm_finrank_of_isZero {K : Type} [Field K] {M : ModuleCat.{0} K} (h : Limits.IsZero M) :
    Module.finrank K M = 0 := by
  have := ModuleCat.subsingleton_of_isZero h
  exact Module.finrank_zero_of_subsingleton

end TwoTermHomology

/-! ## The residual dimensions and the wedge generator, generic in the local ring -/

section LocalGeneric

variable {ΛG : Type} [CommRing ΛG] {B : Type} [CommRing B] [IsLocalRing B] (f : ΛG →+* B)
  {n₁ n₂ : ℕ} (D : Matrix (Fin n₂) (Fin n₁) ΛG)

/-- The residual complex of `P ⊗ B` is the two-term complex of the reduced matrix. -/
def renormResidualIso :
    twoTermComplex (bcMat ((IsLocalRing.residue B).comp f) D) ≅
      residualComplex (IsLocalRing.residue B) (baseChangeComplex f (twoTermComplex D)) :=
  have := isIso_bcTwoTermHom ((IsLocalRing.residue B).comp f) D
  asIso (bcTwoTermHom ((IsLocalRing.residue B).comp f) D) ≪≫
    bcCompIso f (IsLocalRing.residue B) (twoTermComplex D)

/-- **The residual dimensions `0, 2, 0`** (PROVED). -/
theorem renorm_hdim (e₀ : Fin 2 ⊕ Fin n₂ ≃ Fin n₁) (hpiv : IsUnit (pivotBlock (bcMat f D) e₀).det)
    (i : ℤ) :
    Module.finrank (IsLocalRing.ResidueField B)
      ((residualComplex (IsLocalRing.residue B) (baseChangeComplex f (twoTermComplex D))).homology i) =
        if i = 1 then 2 else 0 := by
  let ρ := IsLocalRing.residue B
  let DK := bcMat (ρ.comp f) D
  let sK : Fin n₂ → Fin n₁ → IsLocalRing.ResidueField B :=
    fun j c => ρ (renormSec (bcMat f D) e₀ j c)
  have hsK : ∀ j, DK.mulVec (sK j) = Pi.single j 1 := by
    intro j
    funext r
    have h1 := congrFun (renormSec_mulVec (bcMat f D) e₀ hpiv j) r
    have h2 : DK.mulVec (sK j) r = ρ ((bcMat f D).mulVec (renormSec (bcMat f D) e₀ j) r) := by
      simp only [Matrix.mulVec, dotProduct, DK, sK, bcMat_eq, Matrix.map_apply, map_sum, map_mul]
      rfl
    rw [h2, h1]
    by_cases hr : r = j
    · subst hr
      simp
    · simp [Pi.single_eq_of_ne hr]
  have hsurj : Function.Surjective DK.mulVecLin := by
    intro v
    refine ⟨∑ j, v j • sK j, ?_⟩
    rw [map_sum]
    simp only [map_smul, Matrix.mulVecLin_apply, hsK]
    funext r
    simp [Finset.sum_apply, Pi.single_apply]
  have hE := ((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) i).mapIso
    (renormResidualIso f D)).toLinearEquiv.finrank_eq
  refine hE.symm.trans ?_
  split_ifs with h1
  · subst h1
    exact (renorm_finrank_homology_one DK).trans (finrank_ker_of_sections DK sK e₀ hsK)
  · by_cases h2 : i = 2
    · subst h2
      exact renorm_finrank_of_isZero (renorm_isZero_homology_two DK hsurj)
    · exact renorm_finrank_of_isZero (renorm_isZero_homology_of_ne DK i h1 h2)

end LocalGeneric

/-! ## The classes of the normalized kernel vectors -/

section ClassGeneric

variable {ΛG : Type} [CommRing ΛG] {B : Type} [CommRing B] (f : ΛG →+* B)
  {n₁ n₂ : ℕ} (D : Matrix (Fin n₂) (Fin n₁) ΛG)

/-- `τ_k` as an element of `kerMat f D`. -/
def renormTauKerMat (e₀ : Fin 2 ⊕ Fin n₂ ≃ Fin n₁)
    (hpiv : IsUnit (pivotBlock (bcMat f D) e₀).det) (k : Fin 2) : kerMat f D :=
  ⟨renormTau (bcMat f D) e₀ k, LinearMap.mem_ker.mpr (renormTau_mulVec (bcMat f D) e₀ hpiv k)⟩

/-- **`det[τ₀, τ₁ | s] = 1`** for the vectors of `kerMat f D` (PROVED). -/
theorem renorm_det_colsMatrix_kerMat (e₀ : Fin 2 ⊕ Fin n₂ ≃ Fin n₁)
    (hpiv : IsUnit (pivotBlock (bcMat f D) e₀).det) :
    (colsMatrix e₀ (fun k => ((renormTauKerMat f D e₀ hpiv k : kerMat f D) : Fin n₁ → B))
      (renormSec (bcMat f D) e₀)).det = 1 :=
  renorm_det_colsMatrix (bcMat f D) e₀ hpiv

/-- The class map of the base-changed identity model. -/
def renormClassMap :=
  twoTermH1ClassMap (bcMat f D) (modelAt D (𝟙 (twoTermComplex D)) f)

theorem renormClassMap_bijective : Function.Bijective (renormClassMap f D) :=
  bijective_twoTermH1ClassMap _ _ ((quasiIso_iff _).mp (quasiIso_modelAt D (𝟙 _) f) 1)

/-- The classes `t_k ∈ H¹(P ⊗ B)` of the normalized kernel vectors. -/
def renormCls (e₀ : Fin 2 ⊕ Fin n₂ ≃ Fin n₁) (hpiv : IsUnit (pivotBlock (bcMat f D) e₀).det)
    (k : Fin 2) : (baseChangeComplex f (twoTermComplex D)).homology 1 :=
  (twoTermHomologyOneEquiv (baseChangeComplex f (twoTermComplex D))).symm
    (renormClassMap f D (renormTauKerMat f D e₀ hpiv k))

theorem renormCls_spec (e₀ : Fin 2 ⊕ Fin n₂ ≃ Fin n₁)
    (hpiv : IsUnit (pivotBlock (bcMat f D) e₀).det) (k : Fin 2) :
    twoTermHomologyOneEquiv (baseChangeComplex f (twoTermComplex D)) (renormCls f D e₀ hpiv k) =
      twoTermH1ClassMap (bcMat f D) (modelAt D (𝟙 (twoTermComplex D)) f)
        (renormTauKerMat f D e₀ hpiv k) :=
  LinearEquiv.apply_symm_apply _ _

/-- **`t₀ ∧ t₁` generates `⋀²H¹(P ⊗ B)`** (PROVED: `t₀, t₁` is the image of the basis `τ₀, τ₁`). -/
theorem renorm_ht (e₀ : Fin 2 ⊕ Fin n₂ ≃ Fin n₁) (hpiv : IsUnit (pivotBlock (bcMat f D) e₀).det) :
    Submodule.span B {exteriorPower.ιMulti B 2 ![renormCls f D e₀ hpiv 0, renormCls f D e₀ hpiv 1]} =
      ⊤ := by
  let φ := (LinearEquiv.ofBijective (renormClassMap f D) (renormClassMap_bijective f D)).trans
    (twoTermHomologyOneEquiv (baseChangeComplex f (twoTermComplex D))).symm
  let b := (renormBasis (bcMat f D) e₀ hpiv).map φ
  have hb' : ∀ k, b k = renormCls f D e₀ hpiv k := fun k => by
    rw [Module.Basis.map_apply, renormBasis_apply]
    rfl
  have hb : ![b 0, b 1] = ![renormCls f D e₀ hpiv 0, renormCls f D e₀ hpiv 1] := by
    rw [hb' 0, hb' 1]
  have h := span_wedge_basis_eq_top b
  exact (congrArg (fun v => Submodule.span B {exteriorPower.ιMulti B 2 v}) hb).symm.trans h

end ClassGeneric

/-! ## The positive model and its normalized two-term model -/

section Renorm

variable {A : Subring (PowerSeries ℚ_[2])} {nb : ℕ} {hΛ : ∀ l : PowerSeries ℤ_[2], coeLam l ∈ A}
  {ΛG : Type} [CommRing ΛG] {toOuter : ΛG →+* LamTwoGroupRing nb}

/-- A central pivot over `𝒪₀[G]` exists when `D ⊗ 𝒪₀[G]` is surjective. -/
theorem exists_pivot_unit_of_surjective {n₁ n₂ : ℕ} (D : Matrix (Fin n₂) (Fin n₁) ΛG)
    (hn : n₁ = 2 + n₂)
    (hsurj : Function.Surjective (bcMat (S := LamTwoGroupRing nb) toOuter D).mulVecLin) :
    ∃ e₀ : Fin 2 ⊕ Fin n₂ ≃ Fin n₁,
      IsUnit (pivotBlock (bcMat (S := LamTwoGroupRing nb) toOuter D) e₀).det := by
  have h := renorm_exists_pivot (B := LamTwoGroupRing nb) (bcMat (S := LamTwoGroupRing nb) toOuter D)
    hn (by exact hsurj)
  exact h

/-- The positive model on a two-term complex with an invertible pivot over `𝒪₀[G]`. -/
noncomputable def posModelOfTwoTerm {n₁ n₂ : ℕ} (D : Matrix (Fin n₂) (Fin n₁) ΛG)
    (e₀ : Fin 2 ⊕ Fin n₂ ≃ Fin n₁)
    (hpiv : IsUnit (pivotBlock (bcMat (S := LamTwoGroupRing nb) toOuter D) e₀).det)
    (aΛ bΛ : LinearMap.ker (twoTermDbar (twoTermComplex D))) : EvenPosModel hΛ ΛG toOuter where
  P := twoTermComplex D
  free := renorm_free D
  fin := renorm_finite D
  hbdd := renorm_bdd D
  hdim := by
    have h := renorm_hdim (B := LamTwoGroupRing nb) toOuter D e₀ hpiv
    exact h
  aΛ := aΛ
  bΛ := bΛ
  t₀ := by
    have h := renormCls (B := LamTwoGroupRing nb) toOuter D e₀ hpiv 0
    exact h
  t₁ := by
    have h := renormCls (B := LamTwoGroupRing nb) toOuter D e₀ hpiv 1
    exact h
  ht := by
    have h := renorm_ht (B := LamTwoGroupRing nb) toOuter D e₀ hpiv
    exact h

theorem posModelOfTwoTerm_P {n₁ n₂ : ℕ} (D : Matrix (Fin n₂) (Fin n₁) ΛG)
    (e₀ : Fin 2 ⊕ Fin n₂ ≃ Fin n₁)
    (hpiv : IsUnit (pivotBlock (bcMat (S := LamTwoGroupRing nb) toOuter D) e₀).det)
    (aΛ bΛ : LinearMap.ker (twoTermDbar (twoTermComplex D))) :
    (posModelOfTwoTerm (hΛ := hΛ) D e₀ hpiv aΛ bΛ).P = twoTermComplex D := rfl

theorem posModelOfTwoTerm_aΛ {n₁ n₂ : ℕ} (D : Matrix (Fin n₂) (Fin n₁) ΛG)
    (e₀ : Fin 2 ⊕ Fin n₂ ≃ Fin n₁)
    (hpiv : IsUnit (pivotBlock (bcMat (S := LamTwoGroupRing nb) toOuter D) e₀).det)
    (aΛ bΛ : LinearMap.ker (twoTermDbar (twoTermComplex D))) :
    (posModelOfTwoTerm (hΛ := hΛ) D e₀ hpiv aΛ bΛ).aΛ = aΛ := rfl

theorem posModelOfTwoTerm_bΛ {n₁ n₂ : ℕ} (D : Matrix (Fin n₂) (Fin n₁) ΛG)
    (e₀ : Fin 2 ⊕ Fin n₂ ≃ Fin n₁)
    (hpiv : IsUnit (pivotBlock (bcMat (S := LamTwoGroupRing nb) toOuter D) e₀).det)
    (aΛ bΛ : LinearMap.ker (twoTermDbar (twoTermComplex D))) :
    (posModelOfTwoTerm (hΛ := hΛ) D e₀ hpiv aΛ bΛ).bΛ = bΛ := rfl

/-- Its normalized two-term model (`g₀ = 𝟙`, ordering `e₀`). -/
noncomputable def twoTermNormOfTwoTerm {n₁ n₂ : ℕ} (D : Matrix (Fin n₂) (Fin n₁) ΛG)
    (e₀ : Fin 2 ⊕ Fin n₂ ≃ Fin n₁)
    (hpiv : IsUnit (pivotBlock (bcMat (S := LamTwoGroupRing nb) toOuter D) e₀).det)
    (aΛ bΛ : LinearMap.ker (twoTermDbar (twoTermComplex D))) :
    (posModelOfTwoTerm (hΛ := hΛ) D e₀ hpiv aΛ bΛ).TwoTermNorm where
  n₁ := n₁
  n₂ := n₂
  D := D
  g₀ := 𝟙 (twoTermComplex D)
  iso := IsIso.id (twoTermComplex D)
  e := e₀
  sB := renormSec (bcMat (S := LamTwoGroupRing nb) toOuter D) e₀
  hsB j := by
    have h := renormSec_mulVec (bcMat (S := LamTwoGroupRing nb) toOuter D) e₀ hpiv j
    exact h
  τ := by
    have h := renormTauKerMat (B := LamTwoGroupRing nb) toOuter D e₀ hpiv
    exact h
  hτ k := by
    have h0 := renormCls_spec (B := LamTwoGroupRing nb) toOuter D e₀ hpiv 0
    have h1 := renormCls_spec (B := LamTwoGroupRing nb) toOuter D e₀ hpiv 1
    fin_cases k
    · exact h0
    · exact h1
  hnorm := by
    have h := renorm_det_colsMatrix_kerMat (B := LamTwoGroupRing nb) toOuter D e₀ hpiv
    exact h

end Renorm

end ZInQ.Manuscript.RC.Even.AppE

end
