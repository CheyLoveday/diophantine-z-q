import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosLocal

/-!
# Appendix E: the determinant fields of the positive model from a minimal two-term model

E2′ on the two-term route: when the Λ[G]-model `P` of the positive complex is a minimal two-term
complex `[Λ[G]^{ι₁} → Λ[G]^{ι₂}]` (degrees one and two), and `t₀ ∧ t₁` is normalized against the
residual sections, the determinant fields of the localized comparison and of the central conjuncts
become linear algebra on the matrix `D`. No determinant functor is cited.

This file holds the generic base-change infrastructure for two-term complexes of finite free
modules:

* `bcFinFunEquiv f ι : S^ι ≃ S ⊗_R R^ι` (PROVED), with `bcFinFunEquiv_apply_comp`
  (`f ∘ v ↦ 1 ⊗ v`);
* `bcTwoTermHom f D : [S^{ι₁} → S^{ι₂}] ⟶ S ⊗ [R^{ι₁} → R^{ι₂}]` for the base-changed matrix
  `D.map f`, an isomorphism (PROVED).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory ZInQ.Manuscript.RC.Even.Outer

section FinFun

variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (ι : Type)

/-- `R^ι → S^ι`, coordinatewise `f`, into the restriction of scalars of `S^ι`. -/
def finFunRestrictHom :
    ModuleCat.of R (ι → R) ⟶ (ModuleCat.restrictScalars f).obj (ModuleCat.of S (ι → S)) :=
  ModuleCat.ofHom (Y := (ModuleCat.restrictScalars f).obj (ModuleCat.of S (ι → S)))
    { toFun := fun v => (fun i => f (v i) : ι → S)
      map_add' := fun v w => by
        funext i
        exact map_add f (v i) (w i)
      map_smul' := fun r v => by
        change (fun i => f (r * v i)) = fun i => f r * f (v i)
        funext i
        exact map_mul f r (v i) }

/-- `S ⊗_R R^ι → S^ι` (by adjunction from `finFunRestrictHom`). -/
def bcFinFunHom :
    (ModuleCat.extendScalars f).obj (ModuleCat.of R (ι → R)) ⟶ ModuleCat.of S (ι → S) :=
  ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars f (finFunRestrictHom f ι)

theorem bcFinFunHom_bcUnitMap (v : ι → R) :
    (bcFinFunHom f ι).hom (bcUnitMap f (ModuleCat.of R (ι → R)) v) = fun i => f (v i) :=
  congrArg (fun φ => φ.hom v)
    ((ModuleCat.ExtendRestrictScalarsAdj.homEquiv f).apply_symm_apply (finFunRestrictHom f ι))

variable [Fintype ι] [DecidableEq ι]

/-- `S^ι → S ⊗_R R^ι`, `w ↦ ∑ᵢ wᵢ • (1 ⊗ eᵢ)`. -/
def bcFinFunInv : (ι → S) →ₗ[S] (ModuleCat.extendScalars f).obj (ModuleCat.of R (ι → R)) where
  toFun w := ∑ i, w i • bcUnitMap f (ModuleCat.of R (ι → R)) (Pi.single i 1)
  map_add' w w' := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c w := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

theorem bcUnitMap_finFun_eq_sum (v : ι → R) :
    bcUnitMap f (ModuleCat.of R (ι → R)) v =
      ∑ i, f (v i) • bcUnitMap f (ModuleCat.of R (ι → R)) (Pi.single i 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : (Pi.single i (v i) : ι → R) = v i • (Pi.single i 1 : ι → R) := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [Pi.single_eq_of_ne hj]
  rw [hs, LinearMap.map_smulₛₗ]

/-- **`S^ι ≃ S ⊗_R R^ι`** (PROVED). -/
noncomputable def bcFinFunEquiv :
    (ι → S) ≃ₗ[S] (ModuleCat.extendScalars f).obj (ModuleCat.of R (ι → R)) :=
  LinearEquiv.ofLinearMap (bcFinFunInv f ι) (bcFinFunHom f ι).hom
    (by
      have key : bcFinFunHom f ι ≫ ModuleCat.ofHom (bcFinFunInv f ι) = 𝟙 _ := by
        refine ModuleCat.ExtendScalars.hom_ext fun v => ?_
        change bcFinFunInv f ι ((bcFinFunHom f ι).hom (bcUnitMap f (ModuleCat.of R (ι → R)) v)) =
          bcUnitMap f (ModuleCat.of R (ι → R)) v
        rw [bcFinFunHom_bcUnitMap, bcUnitMap_finFun_eq_sum]
        rfl
      exact congrArg ModuleCat.Hom.hom key)
    (by
      refine LinearMap.pi_ext fun i x => ?_
      change (bcFinFunHom f ι).hom (bcFinFunInv f ι (Pi.single i x)) = (Pi.single i x : ι → S)
      have h1 : bcFinFunInv f ι (Pi.single i x) =
          x • bcUnitMap f (ModuleCat.of R (ι → R)) (Pi.single i 1) := by
        change ∑ j, (Pi.single i x : ι → S) j • bcUnitMap f (ModuleCat.of R (ι → R)) (Pi.single j 1) = _
        rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_smul])
          (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]
      rw [h1, map_smul, bcFinFunHom_bcUnitMap]
      funext j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [Pi.single_eq_of_ne hj])

theorem bcFinFunEquiv_apply_comp (v : ι → R) :
    bcFinFunEquiv f ι (fun i => f (v i)) = bcUnitMap f (ModuleCat.of R (ι → R)) v := by
  change bcFinFunInv f ι (fun i => f (v i)) = _
  rw [bcUnitMap_finFun_eq_sum]
  rfl

theorem bcFinFunEquiv_symm_bcUnitMap (v : ι → R) :
    (bcFinFunEquiv f ι).symm (bcUnitMap f (ModuleCat.of R (ι → R)) v) = fun i => f (v i) := by
  rw [LinearEquiv.symm_apply_eq, bcFinFunEquiv_apply_comp]

end FinFun


/-! ## Base change of a two-term complex of finite free modules -/

section TwoTermBC

variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {ι₁ ι₂ : Type} [Fintype ι₁]
  [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] (D : Matrix ι₂ ι₁ R)

/-- The base change `D.map f` of a matrix (named, so that concrete instances of `f` are only ever
coerced once). -/
def bcMat {ι₁ ι₂ : Type} (D : Matrix ι₂ ι₁ R) : Matrix ι₂ ι₁ S := D.map f

theorem bcMat_eq {ι₁ ι₂ : Type} (D : Matrix ι₂ ι₁ R) : bcMat f D = D.map f := rfl

/-- The kernel of `bcMat f D` (named, for the same reason as `bcMat`). -/
abbrev kerMat {ι₁ ι₂ : Type} [Fintype ι₁] (D : Matrix ι₂ ι₁ R) : Submodule S (ι₁ → S) :=
  LinearMap.ker (bcMat f D).mulVecLin

/-- `S ⊗ D` in the coordinates `S^ι ≃ S ⊗ R^ι` is `D.map f` (PROVED). -/
theorem bcFinFunEquiv_mulVec (w : ι₁ → S) :
    ((ModuleCat.extendScalars f).map (ModuleCat.ofHom D.mulVecLin)).hom (bcFinFunEquiv f ι₁ w) =
      bcFinFunEquiv f ι₂ ((bcMat f D).mulVec w) := by
  rw [bcMat_eq]
  have key : ((ModuleCat.extendScalars f).map (ModuleCat.ofHom D.mulVecLin)).hom ∘ₗ
      (bcFinFunEquiv f ι₁).toLinearMap =
      (bcFinFunEquiv f ι₂).toLinearMap ∘ₗ (D.map f).mulVecLin := by
    refine LinearMap.pi_ext fun i x => ?_
    have hx : (Pi.single i x : ι₁ → S) = x • (Pi.single i 1 : ι₁ → S) := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [Pi.single_eq_of_ne hj]
    have h1 : (Pi.single i 1 : ι₁ → S) = fun j => f ((Pi.single i 1 : ι₁ → R) j) := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [Pi.single_eq_of_ne hj]
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      Matrix.mulVecLin_apply]
    have h2 : (D.map f).mulVec (fun j => f ((Pi.single i 1 : ι₁ → R) j)) =
        fun r => f (D.mulVec (Pi.single i 1) r) := by
      funext r
      exact (RingHom.map_mulVec f D _ r).symm
    rw [hx, map_smul, map_smul, Matrix.mulVec_smul, map_smul]
    congr 1
    rw [h1, bcFinFunEquiv_apply_comp, h2, bcFinFunEquiv_apply_comp, bcUnitMap_apply,
      bcUnitMap_apply]
    erw [ModuleCat.ExtendScalars.map_tmul]
    rfl
  exact congrArg (fun φ => φ w) key

/-- **The base change of `[R^{ι₁} → R^{ι₂}]` is `[S^{ι₁} → S^{ι₂}]` with matrix `D.map f`**: the
comparison map (an isomorphism, `isIso_bcTwoTermHom`). -/
def bcTwoTermHom : twoTermComplex (bcMat f D) ⟶ baseChangeComplex f (twoTermComplex D) :=
  HomologicalComplex.mkHomFromDouble twoTermRel12 (by decide)
    (ModuleCat.ofHom (Y := (ModuleCat.extendScalars f).obj (ModuleCat.of R (ι₁ → R)))
        (bcFinFunEquiv f ι₁).toLinearMap ≫
      (ModuleCat.extendScalars f).map
        (HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom D.mulVecLin) twoTermRel12).inv)
    (ModuleCat.ofHom (Y := (ModuleCat.extendScalars f).obj (ModuleCat.of R (ι₂ → R)))
        (bcFinFunEquiv f ι₂).toLinearMap ≫
      (ModuleCat.extendScalars f).map
        (HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom D.mulVecLin) twoTermRel12 (by decide)).inv)
    (by
      change _ ≫ (ModuleCat.extendScalars f).map ((twoTermComplex D).d 1 2) = _
      rw [HomologicalComplex.double_d _ _ (by decide), Functor.map_comp, Functor.map_comp,
        Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
        Category.id_comp, ← Category.assoc, ← Category.assoc]
      congr 1
      refine ModuleCat.hom_ext (LinearMap.ext fun w => ?_)
      change ((ModuleCat.extendScalars f).map (ModuleCat.ofHom D.mulVecLin)).hom
        (bcFinFunEquiv f ι₁ w) = bcFinFunEquiv f ι₂ ((bcMat f D).mulVecLin w)
      exact bcFinFunEquiv_mulVec f D w)
    (fun k _ => by
      change _ ≫ (ModuleCat.extendScalars f).map ((twoTermComplex D).d 2 k) = 0
      have hA := extendScalars_additive f
      rw [HomologicalComplex.double_d_eq_zero₀ _ _ _ _ (by decide), Functor.map_zero,
        Limits.comp_zero])

theorem bcTwoTermHom_f_one_comp :
    (HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom (bcMat f D).mulVecLin) twoTermRel12).inv ≫
        (bcTwoTermHom f D).f 1 =
      ModuleCat.ofHom (Y := (ModuleCat.extendScalars f).obj (ModuleCat.of R (ι₁ → R)))
          (bcFinFunEquiv f ι₁).toLinearMap ≫
        (ModuleCat.extendScalars f).map
          (HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom D.mulVecLin) twoTermRel12).inv := by
  rw [bcTwoTermHom, HomologicalComplex.mkHomFromDouble_f₀, Iso.inv_hom_id_assoc]

theorem bcTwoTermHom_f_one (v : ι₁ → S) :
    ((bcTwoTermHom f D).f 1).hom
        ((HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom (bcMat f D).mulVecLin) twoTermRel12).inv.hom v) =
      ((ModuleCat.extendScalars f).map
        (HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom D.mulVecLin) twoTermRel12).inv).hom
        (bcFinFunEquiv f ι₁ v) :=
  congrArg (fun φ => φ.hom v) (bcTwoTermHom_f_one_comp f D)

/-- **The comparison map is an isomorphism** (PROVED: degreewise). -/
theorem isIso_bcTwoTermHom : IsIso (bcTwoTermHom f D) := by
  have hA := extendScalars_additive f
  have h : ∀ n, IsIso ((bcTwoTermHom f D).f n) := by
    intro n
    by_cases h1 : n = 1
    · subst h1
      rw [bcTwoTermHom, HomologicalComplex.mkHomFromDouble_f₀]
      have : IsIso (ModuleCat.ofHom (Y := (ModuleCat.extendScalars f).obj
          (ModuleCat.of R (ι₁ → R))) (bcFinFunEquiv f ι₁).toLinearMap) :=
        inferInstanceAs (IsIso (bcFinFunEquiv f ι₁).toModuleIso.hom)
      infer_instance
    by_cases h2 : n = 2
    · subst h2
      rw [bcTwoTermHom, HomologicalComplex.mkHomFromDouble_f₁]
      have : IsIso (ModuleCat.ofHom (Y := (ModuleCat.extendScalars f).obj
          (ModuleCat.of R (ι₂ → R))) (bcFinFunEquiv f ι₂).toLinearMap) :=
        inferInstanceAs (IsIso (bcFinFunEquiv f ι₂).toModuleIso.hom)
      infer_instance
    exact Limits.IsZero.isIso (HomologicalComplex.isZero_double_X _ _ _ h1 h2)
      ((ModuleCat.extendScalars f).map_isZero (HomologicalComplex.isZero_double_X _ _ _ h1 h2)) _
  exact HomologicalComplex.Hom.isIso_of_components _

end TwoTermBC


/-! ## Two-term models after base change, and the base change of their classes -/

section ModelBC

variable {Rb S S' : Type} [CommRing Rb] [CommRing S] [CommRing S'] {ι₁ ι₂ : Type} [Fintype ι₁]
  [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] (D : Matrix ι₂ ι₁ Rb)
  {P : CochainComplex (ModuleCat.{0} Rb) ℤ} (g₀ : twoTermComplex D ⟶ P)

/-- **The base-changed two-term model** `[S^{ι₁} → S^{ι₂}] → P ⊗ S` (matrix `D.map f`). -/
def modelAt (f : Rb →+* S) : twoTermComplex (bcMat f D) ⟶ baseChangeComplex f P :=
  bcTwoTermHom f D ≫ ((ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).map g₀

/-- The base-changed model of an isomorphism is a quasi-isomorphism (PROVED). -/
theorem quasiIso_modelAt (f : Rb →+* S) [IsIso g₀] : QuasiIso (modelAt D g₀ f) := by
  have := isIso_bcTwoTermHom f D
  have : IsIso (((ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).map g₀) :=
    inferInstance
  have : IsIso (modelAt D g₀ f) := by
    rw [modelAt]
    infer_instance
  infer_instance

omit [Fintype ι₂] [DecidableEq ι₂] in
/-- The base change of the coordinates: `w ↦ g ∘ w` on `S ⊗ R^ι` (PROVED). -/
theorem bcTermMap_bcFinFunEquiv (f : Rb →+* S) (f' : Rb →+* S') (g : S →+* S')
    (hg : g.comp f = f') (w : ι₁ → S) :
    bcTermMap f f' g hg (ModuleCat.of Rb (ι₁ → Rb)) (bcFinFunEquiv f ι₁ w) =
      bcFinFunEquiv f' ι₁ (fun i => g (w i)) := by
  change bcTermMap f f' g hg _ (∑ i, w i • bcUnitMap f (ModuleCat.of Rb (ι₁ → Rb)) (Pi.single i 1)) =
    ∑ i, g (w i) • bcUnitMap f' (ModuleCat.of Rb (ι₁ → Rb)) (Pi.single i 1)
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.map_smulₛₗ, bcTermMap_bcUnitMap]

omit [Fintype ι₂] [DecidableEq ι₂] [DecidableEq ι₁] in
/-- `g ∘ v` lies in the kernel of `D.map f'` when `v` lies in that of `D.map f` (PROVED). -/
theorem comp_mem_ker (f : Rb →+* S) (f' : Rb →+* S') (g : S →+* S') (hg : g.comp f = f')
    (v : LinearMap.ker (bcMat f D).mulVecLin) :
    (fun i => g ((v : ι₁ → S) i)) ∈ LinearMap.ker (bcMat f' D).mulVecLin := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, bcMat_eq]
  have hv : (D.map f).mulVec (v : ι₁ → S) = 0 := LinearMap.mem_ker.mp v.2
  have hD : D.map f' = (D.map f).map g := by
    rw [Matrix.map_map, ← hg]
    rfl
  funext r
  rw [hD]
  have h1 := RingHom.map_mulVec g (D.map f) (v : ι₁ → S) r
  rw [hv, Pi.zero_apply, map_zero] at h1
  exact h1.symm

/-- **The classes of the base-changed models are compatible with base change of `H¹`**
(PROVED): along `g : S → S'` with `g ∘ f = f'`, the class of `v` maps to the class of `g ∘ v`. -/
theorem bcTermH1_twoTermH1ClassMap (f : Rb →+* S) (f' : Rb →+* S') (g : S →+* S')
    (hg : g.comp f = f') (v : LinearMap.ker (bcMat f D).mulVecLin) :
    bcTermH1 f f' g hg P (twoTermH1ClassMap (bcMat f D) (modelAt D g₀ f) v) =
      twoTermH1ClassMap (bcMat f' D) (modelAt D g₀ f') ⟨_, comp_mem_ker D f f' g hg v⟩ := by
  apply Subtype.ext
  change Submodule.Quotient.mk (bcTermMap f f' g hg (P.X 1) (((modelAt D g₀ f).f 1).hom
      ((HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom (bcMat f D).mulVecLin)
        twoTermRel12).inv.hom (v : ι₁ → S)))) =
    Submodule.Quotient.mk (((modelAt D g₀ f').f 1).hom
      ((HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom (bcMat f' D).mulVecLin)
        twoTermRel12).inv.hom (fun i => g ((v : ι₁ → S) i))))
  congr 1
  simp only [modelAt, HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [bcTwoTermHom_f_one, bcTwoTermHom_f_one, bcTermMap_map, bcTermMap_map,
    bcTermMap_bcFinFunEquiv]

end ModelBC


/-! ## The determinant of the columns as an alternating form on the kernel -/

section ColsAlt

variable {K : Type} [Field K] {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
  [DecidableEq ι₂] (DK : Matrix ι₂ ι₁ K) (s : ι₂ → ι₁ → K)

omit [Fintype ι₂] [DecidableEq ι₂] in
theorem colsMatrix_update (e : Fin 2 ⊕ ι₂ ≃ ι₁) (w : Fin 2 → LinearMap.ker DK.mulVecLin)
    (k : Fin 2) (z : LinearMap.ker DK.mulVecLin) :
    colsMatrix e (fun k' => ((Function.update w k z k' : LinearMap.ker DK.mulVecLin) : ι₁ → K)) s =
      Matrix.updateCol (colsMatrix e (fun k' => ((w k' : LinearMap.ker DK.mulVecLin) : ι₁ → K)) s)
        (e (Sum.inl k)) (z : ι₁ → K) := by
  ext r c
  rw [Matrix.updateCol_apply]
  split_ifs with hc
  · subst hc
    simp [colsMatrix]
  · simp only [colsMatrix, Matrix.of_apply]
    rcases hce : e.symm c with k' | j
    · have hk : k' ≠ k := by
        rintro rfl
        exact hc (by rw [← hce, Equiv.apply_symm_apply])
      simp [Function.update_of_ne hk]
    · simp

omit [Fintype ι₂] [DecidableEq ι₂] in
/-- **`(u, v) ↦ det[u, v | s]`, an alternating form on `ker D_K`** (PROVED). -/
def colsAlt (e : Fin 2 ⊕ ι₂ ≃ ι₁) : LinearMap.ker DK.mulVecLin [⋀^Fin 2]→ₗ[K] K where
  toFun w := (colsMatrix e (fun k => ((w k : LinearMap.ker DK.mulVecLin) : ι₁ → K)) s).det
  map_update_add' w k x y := by
    rename_i dec
    obtain rfl : dec = instDecidableEqFin 2 := Subsingleton.elim _ _
    rw [colsMatrix_update, colsMatrix_update, colsMatrix_update, Submodule.coe_add,
      Matrix.det_updateCol_add]
  map_update_smul' w k c x := by
    rename_i dec
    obtain rfl : dec = instDecidableEqFin 2 := Subsingleton.elim _ _
    rw [colsMatrix_update, colsMatrix_update, Submodule.coe_smul, Matrix.det_updateCol_smul,
      smul_eq_mul]
  map_eq_zero_of_eq' w i j hij hne := by
    refine Matrix.det_zero_of_column_eq (i := e (Sum.inl i)) (j := e (Sum.inl j))
      (fun h => hne (Sum.inl_injective (e.injective h))) ?_
    intro r
    simp [colsMatrix, hij]

omit [Fintype ι₂] [DecidableEq ι₂] in
theorem colsAlt_apply (e : Fin 2 ⊕ ι₂ ≃ ι₁) (w : Fin 2 → LinearMap.ker DK.mulVecLin) :
    colsAlt DK s e w =
      (colsMatrix e (fun k => ((w k : LinearMap.ker DK.mulVecLin) : ι₁ → K)) s).det := rfl

omit [DecidableEq ι₁] in
/-- `ker D_K` has dimension two when `D_K` has sections and `ι₁ ≃ Fin 2 ⊕ ι₂` (PROVED). -/
theorem finrank_ker_of_sections (e : Fin 2 ⊕ ι₂ ≃ ι₁)
    (hs : ∀ j, DK.mulVec (s j) = Pi.single j 1) :
    Module.finrank K (LinearMap.ker DK.mulVecLin) = 2 := by
  have hsurj : LinearMap.range DK.mulVecLin = ⊤ := by
    refine eq_top_iff.mpr fun c _ => ⟨∑ j, c j • s j, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, hs]
    conv_rhs => rw [← Finset.univ_sum_single c]
    refine Finset.sum_congr rfl fun j _ => ?_
    funext i
    by_cases hij : i = j
    · subst hij
      simp
    · simp [Pi.single_eq_of_ne hij]
  have h1 := LinearMap.finrank_range_add_finrank_ker DK.mulVecLin
  have h2 := Fintype.card_congr e
  rw [Fintype.card_sum, Fintype.card_fin] at h2
  rw [hsurj, finrank_top, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card]
    at h1
  omega

/-- **The determinant ratio in `⋀²(ker D_K)`** (PROVED): for `u, v, p, q ∈ ker D_K`,
`det[p, q | s] · (u ∧ v) = det[u, v | s] · (p ∧ q)`. -/
theorem det_smul_ιMulti_eq (e : Fin 2 ⊕ ι₂ ≃ ι₁) (hs : ∀ j, DK.mulVec (s j) = Pi.single j 1)
    (u v p q : LinearMap.ker DK.mulVecLin) :
    colsAlt DK s e ![p, q] • exteriorPower.ιMulti K 2 ![u, v] =
      colsAlt DK s e ![u, v] • exteriorPower.ιMulti K 2 ![p, q] := by
  let b := Module.finBasisOfFinrankEq K (LinearMap.ker DK.mulVecLin)
    (finrank_ker_of_sections DK s e hs)
  have hω := AlternatingMap.eq_smul_basis_det b (colsAlt DK s e)
  have hι : ∀ w, exteriorPower.ιMulti K 2 w = b.det w • exteriorPower.ιMulti K 2 ⇑b := by
    intro w
    rw [← sub_eq_zero]
    refine (Module.forall_dual_apply_eq_zero_iff K _).mp fun ℓ => ?_
    have h := congrArg (fun φ => φ w)
      (AlternatingMap.eq_smul_basis_det b (ℓ.compAlternatingMap (exteriorPower.ιMulti K 2)))
    simp only [LinearMap.compAlternatingMap_apply] at h
    rw [map_sub, map_smul, h]
    simp [mul_comm]
  have hω' : ∀ w, colsAlt DK s e w = colsAlt DK s e ⇑b * b.det w := fun w => by
    conv_lhs => rw [hω]
    rfl
  rw [hι ![u, v], hι ![p, q], hω' ![p, q], hω' ![u, v], smul_smul, smul_smul]
  congr 1
  ring

/-- **The wedge of the normalized coordinates, transported** (PROVED): if `det[u₀, u₁ | s] = 1`
and `det[q₀, q₁ | s] ≠ 0`, then `φ(u₀) ∧ φ(u₁) = det[q₀, q₁ | s]⁻¹ · φ(q₀) ∧ φ(q₁)`. -/
theorem map_ιMulti_eq_of_colsAlt (e : Fin 2 ⊕ ι₂ ≃ ι₁)
    (hs : ∀ j, DK.mulVec (s j) = Pi.single j 1) {V : Type} [AddCommGroup V] [Module K V]
    (φ : LinearMap.ker DK.mulVecLin →ₗ[K] V) (u q : Fin 2 → LinearMap.ker DK.mulVecLin)
    (hu : colsAlt DK s e ![u 0, u 1] = 1) (hq : colsAlt DK s e ![q 0, q 1] ≠ 0) :
    exteriorPower.map 2 φ (exteriorPower.ιMulti K 2 ![u 0, u 1]) =
      (colsAlt DK s e ![q 0, q 1])⁻¹ • exteriorPower.ιMulti K 2 ![φ (q 0), φ (q 1)] := by
  have h := det_smul_ιMulti_eq DK s e hs (u 0) (u 1) (q 0) (q 1)
  rw [hu, one_smul] at h
  have h' : exteriorPower.ιMulti K 2 ![u 0, u 1] =
      (colsAlt DK s e ![q 0, q 1])⁻¹ • exteriorPower.ιMulti K 2 ![q 0, q 1] := by
    rw [← h, smul_smul, inv_mul_cancel₀ hq, one_smul]
  rw [h', map_smul, exteriorPower.map_apply_ιMulti]
  congr 2
  funext k
  fin_cases k <;> rfl

end ColsAlt


/-! ## The columns matrix under a ring homomorphism -/

theorem colsMatrix_map {K L : Type} [CommRing K] [CommRing L] (φ : K →+* L) {ι₁ ι₂ : Type}
    {m : ℕ} (e : Fin m ⊕ ι₂ ≃ ι₁) (h : Fin m → ι₁ → K) (s : ι₂ → ι₁ → K) :
    colsMatrix e (fun k r => φ (h k r)) (fun j r => φ (s j r)) = (colsMatrix e h s).map φ := by
  ext r c
  simp only [colsMatrix, Matrix.of_apply, Matrix.map_apply]
  rcases e.symm c with k | j <;> rfl

theorem det_colsMatrix_map {K L : Type} [CommRing K] [CommRing L] (φ : K →+* L) {ι₁ ι₂ : Type}
    [Fintype ι₁] [DecidableEq ι₁] (e : Fin 2 ⊕ ι₂ ≃ ι₁) (h : Fin 2 → ι₁ → K) (s : ι₂ → ι₁ → K) :
    (colsMatrix e (fun k r => φ (h k r)) (fun j r => φ (s j r))).det = φ (colsMatrix e h s).det := by
  rw [colsMatrix_map, RingHom.map_det]
  rfl

/-! ## The normalized two-term model and the determinant at a height-one prime -/

attribute [local instance] isLocalRing_lamTwoGroupRing

section Norm

variable {A : Subring (PowerSeries ℚ_[2])} {nb : ℕ} {hΛ : ∀ l : PowerSeries ℤ_[2], coeLam l ∈ A}
  {ΛG : Type} [CommRing ΛG] {toOuter : ΛG →+* LamTwoGroupRing nb}

/-- The base-changed two-term model along `toOuter` (named to fix its elaboration). -/
def EvenPosModel.outerModelAt (Pm : EvenPosModel hΛ ΛG toOuter) {n₁ n₂ : ℕ}
    (D : Matrix (Fin n₂) (Fin n₁) ΛG) (g₀ : twoTermComplex D ⟶ Pm.P) :
    twoTermComplex (bcMat (S := LamTwoGroupRing nb) toOuter D) ⟶
      baseChangeComplex (S := LamTwoGroupRing nb) toOuter Pm.P := by
  have h := modelAt (S := LamTwoGroupRing nb) D g₀ toOuter
  exact h

theorem EvenPosModel.outerModelAt_eq (Pm : EvenPosModel hΛ ΛG toOuter) {n₁ n₂ : ℕ}
    (D : Matrix (Fin n₂) (Fin n₁) ΛG) (g₀ : twoTermComplex D ⟶ Pm.P) :
    Pm.outerModelAt D g₀ = modelAt (S := LamTwoGroupRing nb) D g₀ toOuter := rfl

/-- The degree-one class map of the base-changed model along `toOuter`. -/
def EvenPosModel.outerClassMap (Pm : EvenPosModel hΛ ΛG toOuter) {n₁ n₂ : ℕ}
    (D : Matrix (Fin n₂) (Fin n₁) ΛG) (g₀ : twoTermComplex D ⟶ Pm.P) :=
  twoTermH1ClassMap _ (Pm.outerModelAt D g₀)

/-- **A minimal two-term model of the positive complex, normalized against `t₀ ∧ t₁`**: an
isomorphism `[Λ[G]^{n₁} → Λ[G]^{n₂}] ≅ P` (degrees one and two), `𝒪₀[G]`-sections `s_B` of
`D ⊗ 𝒪₀[G]` (which is surjective by (E.3)), an ordering `e`, and coordinates `τ` of `t₀, t₁` with
`det[τ₀, τ₁ | s_B] = 1`. MANUSCRIPT TEXT: the finite free model is minimal (tex 7388–7426, 7496–7506),
so it lives in degrees one and two; the normalization is a choice of the witnesses `t₀, t₁`. -/
structure EvenPosModel.TwoTermNorm (Pm : EvenPosModel hΛ ΛG toOuter) where
  n₁ : ℕ
  n₂ : ℕ
  D : Matrix (Fin n₂) (Fin n₁) ΛG
  g₀ : twoTermComplex D ⟶ Pm.P
  iso : IsIso g₀
  e : Fin 2 ⊕ Fin n₂ ≃ Fin n₁
  sB : Fin n₂ → Fin n₁ → LamTwoGroupRing nb
  hsB : ∀ j, (bcMat (S := LamTwoGroupRing nb) toOuter D).mulVec (sB j) = Pi.single j 1
  τ : Fin 2 → kerMat (S := LamTwoGroupRing nb) toOuter D
  hτ : ∀ k, twoTermHomologyOneEquiv (baseChangeComplex (S := LamTwoGroupRing nb) toOuter Pm.P)
      (![Pm.t₀, Pm.t₁] k) =
    Pm.outerClassMap D g₀ (τ k)
  hnorm : (colsMatrix e (fun k => ((τ k : kerMat (S := LamTwoGroupRing nb) toOuter D) :
    Fin n₁ → LamTwoGroupRing nb)) sB).det = 1

end Norm


section NormDet

variable {A : Subring (PowerSeries ℚ_[2])} {nb : ℕ} {hΛ : ∀ l : PowerSeries ℤ_[2], coeLam l ∈ A}
  {ΛG : Type} [CommRing ΛG] {toOuter : ΛG →+* LamTwoGroupRing nb} {Pm : EvenPosModel hΛ ΛG toOuter}

/-- The sections `s_B` pushed to `K` along the specialization at `x`. -/
def EvenPosModel.TwoTermNorm.sK (N : Pm.TwoTermNorm) (x : Fin nb → ZMod 2) :
    Fin N.n₂ → Fin N.n₁ → FractionRing A :=
  fun j i => baseChangeHom A hΛ x (N.sB j i)

/-- The pushed sections are sections of `D ⊗ K` (PROVED). -/
theorem EvenPosModel.TwoTermNorm.hsK (N : Pm.TwoTermNorm) (x : Fin nb → ZMod 2) (j : Fin N.n₂) :
    (bcMat (S := FractionRing A) (ratHom hΛ toOuter x) N.D).mulVec (N.sK x j) = Pi.single j 1 := by
  funext i
  have h1 := congrFun (N.hsB j) i
  have h2 : (bcMat (S := FractionRing A) (ratHom hΛ toOuter x) N.D).mulVec (N.sK x j) i =
      baseChangeHom A hΛ x ((bcMat (S := LamTwoGroupRing nb) toOuter N.D).mulVec (N.sB j) i) := by
    simp only [Matrix.mulVec, dotProduct, bcMat_eq, Matrix.map_apply, map_sum, map_mul]
    rfl
  rw [h2, h1]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [Pi.single_eq_of_ne hij]

/-- The degree-one class map of the model over `K`. -/
def EvenPosModel.TwoTermNorm.ratClassMap (N : Pm.TwoTermNorm) (x : Fin nb → ZMod 2) :=
  twoTermH1ClassMap _ (modelAt (S := FractionRing A) N.D N.g₀ (ratHom hΛ toOuter x))

/-- The coordinates of `t₀, t₁` pushed to `K`. -/
def EvenPosModel.TwoTermNorm.uK (N : Pm.TwoTermNorm) (x : Fin nb → ZMod 2) (k : Fin 2) :
    LinearMap.ker (bcMat (S := FractionRing A) (ratHom hΛ toOuter x) N.D).mulVecLin :=
  ⟨_, comp_mem_ker (S := LamTwoGroupRing nb) (S' := FractionRing A) N.D toOuter
    (ratHom hΛ toOuter x) (baseChangeHom A hΛ x) (baseChangeHom_comp_toOuter hΛ toOuter x)
    (by exact N.τ k)⟩

/-- The images of `t₀, t₁` over `K` are the classes of their pushed coordinates (PROVED). -/
theorem EvenPosModel.TwoTermNorm.outerRatH1_t (N : Pm.TwoTermNorm) (x : Fin nb → ZMod 2)
    (k : Fin 2) :
    outerRatH1 hΛ toOuter x Pm.P (twoTermHomologyOneEquiv _ (![Pm.t₀, Pm.t₁] k)) =
      N.ratClassMap x (N.uK x k) := by
  have hout := fun v => bcTermH1_twoTermH1ClassMap (S := LamTwoGroupRing nb)
    (S' := FractionRing A) N.D N.g₀ toOuter (ratHom hΛ toOuter x) (baseChangeHom A hΛ x)
    (baseChangeHom_comp_toOuter hΛ toOuter x) v
  rw [N.hτ k]
  exact hout (N.τ k)

/-- **`θ = t₀ ∧ t₁` is the image of `τ₀ ∧ τ₁`** (PROVED). -/
theorem EvenPosModel.TwoTermNorm.θ_eq (N : Pm.TwoTermNorm) (cE : ℕ) (x : Fin nb → ZMod 2) :
    (Pm.wedge cE).θ x = exteriorPower.map 2 (N.ratClassMap x)
      (exteriorPower.ιMulti (FractionRing A) 2 ![N.uK x 0, N.uK x 1]) := by
  have hv : ![outerRatH1 hΛ toOuter x Pm.P (twoTermHomologyOneEquiv _ (![Pm.t₀, Pm.t₁] 0)),
        outerRatH1 hΛ toOuter x Pm.P (twoTermHomologyOneEquiv _ (![Pm.t₀, Pm.t₁] 1))] =
      (⇑(N.ratClassMap x) ∘ ![N.uK x 0, N.uK x 1]) := by
    funext k
    fin_cases k
    · exact N.outerRatH1_t x 0
    · exact N.outerRatH1_t x 1
  exact (congrArg (exteriorPower.ιMulti (FractionRing A) 2) hv).trans
    (exteriorPower.map_apply_ιMulti (N.ratClassMap x) ![N.uK x 0, N.uK x 1]).symm

/-- **The normalization `det[τ₀, τ₁ | s_B] = 1` over `K`** (PROVED). -/
theorem EvenPosModel.TwoTermNorm.colsAlt_uK (N : Pm.TwoTermNorm) (x : Fin nb → ZMod 2) :
    colsAlt (bcMat (S := FractionRing A) (ratHom hΛ toOuter x) N.D) (N.sK x) N.e
      ![N.uK x 0, N.uK x 1] = 1 := by
  have h := det_colsMatrix_map (K := LamTwoGroupRing nb) (L := FractionRing A)
    (baseChangeHom A hΛ x) N.e (fun k => ((N.τ k : kerMat (S := LamTwoGroupRing nb) toOuter N.D) :
      Fin N.n₁ → LamTwoGroupRing nb)) N.sB
  rw [N.hnorm, map_one] at h
  have hcols : (fun k => ((![N.uK x 0, N.uK x 1] k :
      LinearMap.ker (bcMat (S := FractionRing A) (ratHom hΛ toOuter x) N.D).mulVecLin) :
        Fin N.n₁ → FractionRing A)) = fun k r => baseChangeHom A hΛ x
          (((N.τ k : kerMat (S := LamTwoGroupRing nb) toOuter N.D) :
            Fin N.n₁ → LamTwoGroupRing nb) r) := by
    funext k
    fin_cases k <;> rfl
  rw [colsAlt_apply, hcols]
  exact h

/-- The lattice map sends the class of `c` to the class of its image over `K` (PROVED). -/
theorem EvenPosModel.TwoTermNorm.lat_classMap (N : Pm.TwoTermNorm) (cE : ℕ) (x : Fin nb → ZMod 2)
    (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra R (FractionRing A)]
    [IsFractionRing R (FractionRing A)] (toR : ΛG →+* R)
    (hcompat : (algebraMap R (FractionRing A)).comp toR = (baseChangeHom A hΛ x).comp toOuter)
    (c : LinearMap.ker (bcMat toR N.D).mulVecLin) :
    (Pm.native cE).lat x R toR hcompat (twoTermH1ClassMap (bcMat toR N.D) (modelAt N.D N.g₀ toR) c) =
      N.ratClassMap x ⟨_, comp_mem_ker N.D toR (ratHom hΛ toOuter x) (algebraMap R (FractionRing A))
        (hcompat.trans (baseChangeHom_comp_toOuter hΛ toOuter x)) c⟩ := by
  have h := bcTermH1_twoTermH1ClassMap N.D N.g₀ toR (ratHom hΛ toOuter x)
    (algebraMap R (FractionRing A)) (hcompat.trans (baseChangeHom_comp_toOuter hΛ toOuter x)) c
  exact h

/-- **The determinant lattice at a height-one prime, from the normalized two-term model**
(PROVED): the model-free determinant statement `hdet` holds for every basis of `H¹(P ⊗ R)`. -/
theorem EvenPosModel.TwoTermNorm.modelFree (N : Pm.TwoTermNorm) (cE : ℕ) (x : Fin nb → ZMod 2)
    (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra R (FractionRing A)]
    [IsFractionRing R (FractionRing A)] (toR : ΛG →+* R)
    (hcompat : (algebraMap R (FractionRing A)).comp toR = (baseChangeHom A hΛ x).comp toOuter)
    (hb : Module.Basis (Fin 2) R (LinearMap.ker (twoTermDbar (baseChangeComplex toR Pm.P)))) :
    TwoTermDetModelFree (baseChangeComplex toR Pm.P) hb ((Pm.native cE).lat x R toR hcompat)
      ((Pm.wedge cE).θ x) := by
  have hiso := N.iso
  have hgR : QuasiIso (modelAt N.D N.g₀ toR) := quasiIso_modelAt N.D N.g₀ toR
  let φR := LinearEquiv.ofBijective (twoTermH1ClassMap (bcMat toR N.D) (modelAt N.D N.g₀ toR))
    (bijective_twoTermH1ClassMap _ _ ((quasiIso_iff _).mp hgR 1))
  let a' := φR.symm (hb 0)
  let e' := φR.symm (hb 1)
  have hk : ∀ k, twoTermH1ClassMap (bcMat toR N.D) (modelAt N.D N.g₀ toR) (![a', e'] k) = hb k := by
    intro k
    fin_cases k
    · exact φR.apply_symm_apply (hb 0)
    · exact φR.apply_symm_apply (hb 1)
  have ha : twoTermH1Class (bcMat toR N.D) (modelAt N.D N.g₀ toR) a' =
      (hb 0 : (baseChangeComplex toR Pm.P).X 1 ⧸ twoTermB1 (baseChangeComplex toR Pm.P)) := by
    rw [← twoTermH1ClassMap_coe]
    exact congrArg Subtype.val (hk 0)
  have he : twoTermH1Class (bcMat toR N.D) (modelAt N.D N.g₀ toR) e' =
      (hb 1 : (baseChangeComplex toR Pm.P).X 1 ⧸ twoTermB1 (baseChangeComplex toR Pm.P)) := by
    rw [← twoTermH1ClassMap_coe]
    exact congrArg Subtype.val (hk 1)
  have hg : (algebraMap R (FractionRing A)).comp toR = ratHom hΛ toOuter x :=
    hcompat.trans (baseChangeHom_comp_toOuter hΛ toOuter x)
  have hs : ∀ j, ((bcMat toR N.D).map (algebraMap R (FractionRing A))).mulVec (N.sK x j) =
      Pi.single j 1 := by
    intro j
    have hR : (bcMat toR N.D).map (algebraMap R (FractionRing A)) =
        bcMat (S := FractionRing A) (ratHom hΛ toOuter x) N.D := by
      rw [bcMat_eq, bcMat_eq, Matrix.map_map, ← RingHom.coe_comp, hg]
    rw [hR]
    exact N.hsK x j
  have hC : (colsMatrix N.e (fun k r => algebraMap R (FractionRing A)
      ((![a', e'] k : Fin N.n₁ → R) r)) (N.sK x)).det ≠ 0 := by
    obtain ⟨δ, -, w, hw, -⟩ := exists_det_twoTermModel (K := FractionRing A) (bcMat toR N.D)
      (modelAt N.D N.g₀ toR) hgR a' e' ha he (N.sK x) hs N.e
    intro h0
    rw [h0, mul_zero] at hw
    exact w.ne_zero ((IsFractionRing.injective R (FractionRing A)) (hw.symm.trans (map_zero _).symm))
  refine modelFree_of_twoTermDetAt (bcMat toR N.D) (modelAt N.D N.g₀ toR) hgR a' e' ha he (N.sK x)
    hs N.e ⟨1, ?_⟩
  -- the coordinates of `a, ẽ` over `K`
  let q : Fin 2 → LinearMap.ker (bcMat (S := FractionRing A) (ratHom hΛ toOuter x) N.D).mulVecLin :=
    fun k => ⟨_, comp_mem_ker N.D toR (ratHom hΛ toOuter x) (algebraMap R (FractionRing A)) hg
      (![a', e'] k)⟩
  have hq : colsAlt (bcMat (S := FractionRing A) (ratHom hΛ toOuter x) N.D) (N.sK x) N.e
      ![q 0, q 1] = (colsMatrix N.e (fun k r => algebraMap R (FractionRing A)
        ((![a', e'] k : Fin N.n₁ → R) r)) (N.sK x)).det := by
    rw [colsAlt_apply]
    congr 2
    funext k
    fin_cases k <;> rfl
  have hmain := map_ιMulti_eq_of_colsAlt (bcMat (S := FractionRing A) (ratHom hΛ toOuter x) N.D)
    (N.sK x) N.e (N.hsK x) (N.ratClassMap x) (N.uK x) q (N.colsAlt_uK x) (hq ▸ hC)
  have hlat : ![N.ratClassMap x (q 0), N.ratClassMap x (q 1)] =
      ![(Pm.native cE).lat x R toR hcompat (hb 0), (Pm.native cE).lat x R toR hcompat (hb 1)] := by
    funext k
    fin_cases k
    · exact ((congrArg ((Pm.native cE).lat x R toR hcompat) (hk 0)).symm.trans
        (N.lat_classMap cE x R toR hcompat (![a', e'] 0))).symm
    · exact ((congrArg ((Pm.native cE).lat x R toR hcompat) (hk 1)).symm.trans
        (N.lat_classMap cE x R toR hcompat (![a', e'] 1))).symm
  have hscal : (colsAlt (bcMat (S := FractionRing A) (ratHom hΛ toOuter x) N.D) (N.sK x) N.e
      ![q 0, q 1])⁻¹ = algebraMap R (FractionRing A) ((1 : Rˣ) : R) *
        (colsMatrix N.e (fun k r => algebraMap R (FractionRing A)
          ((![a', e'] k : Fin N.n₁ → R) r)) (N.sK x)).det⁻¹ := by
    rw [hq, Units.val_one, map_one, one_mul]
  exact (N.θ_eq cE x).trans (hmain.trans
    ((congrArg (fun c => c • exteriorPower.ιMulti (FractionRing A) 2
      ![N.ratClassMap x (q 0), N.ratClassMap x (q 1)]) hscal).trans
      (congrArg (fun w => _ • exteriorPower.ιMulti (FractionRing A) 2 w) hlat)))

end NormDet

/-! ## The bridge in the binder form of the assembled statement -/

section BridgeBinder

variable {A : Subring (PowerSeries ℚ_[2])} {nb : ℕ} {hΛ : ∀ l : PowerSeries ℤ_[2], coeLam l ∈ A}
  {ΛG : Type} [CommRing ΛG] {toOuter : ΛG →+* LamTwoGroupRing nb}

/-- **The restated ELLIOT existential implies the assembled one, in its binder form** (PROVED):
the inner conjunct indexed by every character `x` and every height-one prime `𝔭` of `A`, with
`R = A_𝔭` and `Mj` free of rank one over `A_𝔭`. -/
theorem EvenPosModel.toELLIOT_localCmp' {cE : ℕ}
    (toR : ∀ (_ : Fin nb → ZMod 2) (𝔭 : Ideal A) [𝔭.IsPrime], ΛG →+* Localization.AtPrime 𝔭)
    (Mj : ∀ (_ : Fin nb → ZMod 2) (𝔭 : Ideal A) [𝔭.IsPrime], Type)
    [∀ x (𝔭 : Ideal A) [𝔭.IsPrime], AddCommGroup (Mj x 𝔭)]
    [∀ x (𝔭 : Ideal A) [𝔭.IsPrime], Module (Localization.AtPrime 𝔭) (Mj x 𝔭)]
    (y : ∀ x (𝔭 : Ideal A) [𝔭.IsPrime], Mj x 𝔭)
    (F : ∀ (_ : Fin nb → ZMod 2) (𝔭 : Ideal A) [𝔭.IsPrime], Localization.AtPrime 𝔭)
    (H2 : ∀ (_ : Fin nb → ZMod 2) (𝔭 : Ideal A) [𝔭.IsPrime], Type)
    [∀ x (𝔭 : Ideal A) [𝔭.IsPrime], AddCommGroup (H2 x 𝔭)]
    [∀ x (𝔭 : Ideal A) [𝔭.IsPrime], Module (Localization.AtPrime 𝔭) (H2 x 𝔭)]
    (Ψ : (M : EvenWedgeModel A nb cE) → EvenNativeModel M hΛ ΛG toOuter → Prop)
    (hfree : ∀ x (𝔭 : Ideal A) [𝔭.IsPrime], 𝔭.height = 1 →
      Module.Free (Localization.AtPrime 𝔭) (Mj x 𝔭))
    (hfin : ∀ x (𝔭 : Ideal A) [𝔭.IsPrime], 𝔭.height = 1 →
      Module.Finite (Localization.AtPrime 𝔭) (Mj x 𝔭))
    (hrk : ∀ x (𝔭 : Ideal A) [𝔭.IsPrime], 𝔭.height = 1 →
      Module.finrank (Localization.AtPrime 𝔭) (Mj x 𝔭) = 1)
    (h : ∃ Pm : EvenPosModel hΛ ΛG toOuter,
      (∀ x (𝔭 : Ideal A) [𝔭.IsPrime], 𝔭.height = 1 →
        Nonempty (Pm.LocalCmp cE x (Localization.AtPrime 𝔭) (toR x 𝔭) (Mj x 𝔭) (y x 𝔭) (F x 𝔭)
          (H2 x 𝔭))) ∧
        Ψ (Pm.wedge cE) (Pm.native cE)) :
    ∃ (M : EvenWedgeModel A nb cE) (Nn : EvenNativeModel M hΛ ΛG toOuter),
      (∀ x (𝔭 : Ideal A) [𝔭.IsPrime], 𝔭.height = 1 →
        Nonempty (Nn.InnerDataMF x (Localization.AtPrime 𝔭) (toR x 𝔭) (Mj x 𝔭) (y x 𝔭) (F x 𝔭)
          (H2 x 𝔭))) ∧
        Ψ M Nn := by
  obtain ⟨Pm, hL, hΨ⟩ := h
  refine ⟨Pm.wedge cE, Pm.native cE, fun x 𝔭 _ h1 => ?_, hΨ⟩
  have := hfree x 𝔭 h1
  have := hfin x 𝔭 h1
  exact EvenPosModel.LocalCmp.nonempty_innerDataMF_ofFree (hL x 𝔭 h1) (hrk x 𝔭 h1)

end BridgeBinder

/-! ## The localized comparison with its determinant field supplied by the normalized model -/

section LocalPre

variable {A : Subring (PowerSeries ℚ_[2])} {nb : ℕ} {hΛ : ∀ l : PowerSeries ℤ_[2], coeLam l ∈ A}
  {ΛG : Type} [CommRing ΛG] {toOuter : ΛG →+* LamTwoGroupRing nb}

/-- **`LocalCmp` without its determinant field**: the cohomological inputs at one character `x`
and one height-one prime (`R = A_𝔭`), each field MANUSCRIPT TEXT at the lines cited in `LocalCmp`. -/
structure EvenPosModel.LocalCmpPre (Pm : EvenPosModel hΛ ΛG toOuter) (cE : ℕ)
    (x : Fin nb → ZMod 2) (R : Type) [CommRing R] [IsDomain R] [Algebra R (FractionRing A)]
    (toR : ΛG →+* R) (Mj : Type) [AddCommGroup Mj] [Module R Mj] (y : Mj) (F : R) (H2 : Type)
    [AddCommGroup H2] [Module R H2] where
  hcompat : (algebraMap R (FractionRing A)).comp toR = (baseChangeHom A hΛ x).comp toOuter
  hex : ∀ i : ℤ, i ≠ 1 → i ≠ 2 → (baseChangeComplex toR Pm.P).ExactAt i
  π : LinearMap.ker (twoTermDbar (baseChangeComplex toR Pm.P)) →ₗ[R] Mj
  hπ_surj : Function.Surjective π
  hπ_ker : LinearMap.ker π = Submodule.span R {innerUnitH1 R toR Pm.P Pm.aΛ}
  ha_tf : ∀ r : R, r • innerUnitH1 R toR Pm.P Pm.aΛ = 0 → r = 0
  hπ_b : π (innerUnitH1 R toR Pm.P Pm.bΛ) = ((2 : R) ^ (cE + 1) * F) • y
  eH2 : H2 ≃ₗ[R] (twoTermZ2 (baseChangeComplex toR Pm.P) ⧸
    LinearMap.range (twoTermDbar (baseChangeComplex toR Pm.P)))
  hH2 : TwoTermH2Torsion (baseChangeComplex toR Pm.P)

variable {Pm : EvenPosModel hΛ ΛG toOuter} {cE : ℕ} {x : Fin nb → ZMod 2} {R : Type} [CommRing R]
  [IsDomain R] [Algebra R (FractionRing A)] {toR : ΛG →+* R} {Mj : Type} [AddCommGroup Mj]
  [Module R Mj] {y : Mj} {F : R} {H2 : Type} [AddCommGroup H2] [Module R H2]

/-- The basis `(a, ẽ)` of `H¹(C⁺_x ⊗ R)` from a trivialization `e : Mj ≃ R` (PROVED). -/
noncomputable def EvenPosModel.LocalCmpPre.basis (L : Pm.LocalCmpPre cE x R toR Mj y F H2)
    (e : Mj ≃ₗ[R] R) :
    Module.Basis (Fin 2) R (LinearMap.ker (twoTermDbar (baseChangeComplex toR Pm.P))) :=
  let a := innerUnitH1 R toR Pm.P Pm.aΛ
  let et := (L.hπ_surj (e.symm 1)).choose
  have het : L.π et = e.symm 1 := (L.hπ_surj (e.symm 1)).choose_spec
  have hπe : ∀ t : R, L.π (t • et) = e.symm t := fun t => by
    rw [map_smul, het, ← map_smul, smul_eq_mul, mul_one]
  Module.Basis.mk (v := ![a, et])
    (LinearIndependent.pair_iff.mpr fun s t hst => by
      have ht : t = 0 := by
        have h1 := congrArg L.π hst
        rw [map_add, map_smul, hπe, map_zero] at h1
        have ha0 : L.π a = 0 := by
          have : a ∈ LinearMap.ker L.π := by
            rw [L.hπ_ker]
            exact Submodule.mem_span_singleton_self a
          exact this
        rw [ha0, smul_zero, zero_add] at h1
        simpa using congrArg e h1
      refine ⟨L.ha_tf s ?_, ht⟩
      rw [ht, zero_smul, add_zero] at hst
      exact hst)
    (fun h _ => by
      rw [Matrix.range_cons_cons_empty, Submodule.mem_span_pair]
      have hk : h - e (L.π h) • et ∈ LinearMap.ker L.π := by
        rw [LinearMap.mem_ker, map_sub, hπe, LinearEquiv.symm_apply_apply, sub_self]
      rw [L.hπ_ker] at hk
      obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hk
      exact ⟨s, e (L.π h), by rw [hs, sub_add_cancel]⟩)

theorem EvenPosModel.LocalCmpPre.basis_zero (L : Pm.LocalCmpPre cE x R toR Mj y F H2)
    (e : Mj ≃ₗ[R] R) : L.basis e 0 = innerUnitH1 R toR Pm.P Pm.aΛ := by
  rw [EvenPosModel.LocalCmpPre.basis, Module.Basis.mk_apply]
  rfl

/-- **`LocalCmp` from its determinant-free part and the normalized two-term model** (PROVED: the
determinant field `hdet` holds for the basis `(a, ẽ)`, by `TwoTermNorm.modelFree`). -/
def EvenPosModel.LocalCmpPre.toLocalCmp (L : Pm.LocalCmpPre cE x R toR Mj y F H2)
    [IsDiscreteValuationRing R] [IsFractionRing R (FractionRing A)] (N : Pm.TwoTermNorm)
    (e : Mj ≃ₗ[R] R) : Pm.LocalCmp cE x R toR Mj y F H2 where
  hcompat := L.hcompat
  hex := L.hex
  π := L.π
  hπ_surj := L.hπ_surj
  hπ_ker := L.hπ_ker
  ha_tf := L.ha_tf
  hπ_b := L.hπ_b
  eH2 := L.eH2
  hH2 := L.hH2
  hdet := ⟨L.basis e, L.basis_zero e, N.modelFree cE x R toR L.hcompat (L.basis e)⟩

end LocalPre

section BridgeTwoTerm

variable {A : Subring (PowerSeries ℚ_[2])} {nb : ℕ} {hΛ : ∀ l : PowerSeries ℤ_[2], coeLam l ∈ A}
  {ΛG : Type} [CommRing ΛG] {toOuter : ΛG →+* LamTwoGroupRing nb}

/-- **The ELLIOT existential from the normalized two-term model** (PROVED), in the binder form of
the assembled statement: a positive model `Pm`, a normalized minimal two-term model of it (the
witness conjunct supplied by the finite free model), and the determinant-free localized
comparison at every character `x` and every height-one prime `𝔭` of `A` give the inner conjunct
for the defined model. The height-one localizations are discrete valuation rings, and `Mj` is
free of rank one over them (inputs). -/
theorem EvenPosModel.toELLIOT_twoTerm {cE : ℕ}
    (hDVR : ∀ (𝔭 : Ideal A) [𝔭.IsPrime], 𝔭.height = 1 →
      IsDiscreteValuationRing (Localization.AtPrime 𝔭))
    (hFrac : ∀ (𝔭 : Ideal A) [𝔭.IsPrime], IsFractionRing (Localization.AtPrime 𝔭) (FractionRing A))
    (toR : ∀ (_ : Fin nb → ZMod 2) (𝔭 : Ideal A) [𝔭.IsPrime], ΛG →+* Localization.AtPrime 𝔭)
    (Mj : ∀ (_ : Fin nb → ZMod 2) (𝔭 : Ideal A) [𝔭.IsPrime], Type)
    [∀ x (𝔭 : Ideal A) [𝔭.IsPrime], AddCommGroup (Mj x 𝔭)]
    [∀ x (𝔭 : Ideal A) [𝔭.IsPrime], Module (Localization.AtPrime 𝔭) (Mj x 𝔭)]
    (y : ∀ x (𝔭 : Ideal A) [𝔭.IsPrime], Mj x 𝔭)
    (F : ∀ (_ : Fin nb → ZMod 2) (𝔭 : Ideal A) [𝔭.IsPrime], Localization.AtPrime 𝔭)
    (H2 : ∀ (_ : Fin nb → ZMod 2) (𝔭 : Ideal A) [𝔭.IsPrime], Type)
    [∀ x (𝔭 : Ideal A) [𝔭.IsPrime], AddCommGroup (H2 x 𝔭)]
    [∀ x (𝔭 : Ideal A) [𝔭.IsPrime], Module (Localization.AtPrime 𝔭) (H2 x 𝔭)]
    (Ψ : (M : EvenWedgeModel A nb cE) → EvenNativeModel M hΛ ΛG toOuter → Prop)
    (hfree : ∀ x (𝔭 : Ideal A) [𝔭.IsPrime], 𝔭.height = 1 →
      Module.Free (Localization.AtPrime 𝔭) (Mj x 𝔭))
    (hfin : ∀ x (𝔭 : Ideal A) [𝔭.IsPrime], 𝔭.height = 1 →
      Module.Finite (Localization.AtPrime 𝔭) (Mj x 𝔭))
    (hrk : ∀ x (𝔭 : Ideal A) [𝔭.IsPrime], 𝔭.height = 1 →
      Module.finrank (Localization.AtPrime 𝔭) (Mj x 𝔭) = 1)
    (h : ∃ Pm : EvenPosModel hΛ ΛG toOuter, Nonempty Pm.TwoTermNorm ∧
      (∀ x (𝔭 : Ideal A) [𝔭.IsPrime], 𝔭.height = 1 →
        Nonempty (Pm.LocalCmpPre cE x (Localization.AtPrime 𝔭) (toR x 𝔭) (Mj x 𝔭) (y x 𝔭)
          (F x 𝔭) (H2 x 𝔭))) ∧
        Ψ (Pm.wedge cE) (Pm.native cE)) :
    ∃ (M : EvenWedgeModel A nb cE) (Nn : EvenNativeModel M hΛ ΛG toOuter),
      (∀ x (𝔭 : Ideal A) [𝔭.IsPrime], 𝔭.height = 1 →
        Nonempty (Nn.InnerDataMF x (Localization.AtPrime 𝔭) (toR x 𝔭) (Mj x 𝔭) (y x 𝔭) (F x 𝔭)
          (H2 x 𝔭))) ∧
        Ψ M Nn := by
  obtain ⟨Pm, ⟨N⟩, hL, hΨ⟩ := h
  refine EvenPosModel.toELLIOT_localCmp' toR Mj y F H2 Ψ hfree hfin hrk ⟨Pm, fun x 𝔭 _ h1 => ?_, hΨ⟩
  have := hDVR 𝔭 h1
  have := hFrac 𝔭
  have := hfree x 𝔭 h1
  have := hfin x 𝔭 h1
  exact (hL x 𝔭 h1).elim fun L => ⟨L.toLocalCmp N (linearEquivOfFinrankEqOne (hrk x 𝔭 h1))⟩

end BridgeTwoTerm

end ZInQ.Manuscript.RC.Even.AppE

end
