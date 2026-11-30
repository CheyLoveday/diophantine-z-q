import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosTwoTerm
import ZInQKernel.Contrib.OneProof.RC.Even.AppECommonCentral
import ZInQKernel.Contrib.OneProof.RC.Even.AppEOuterLamGroup
import ZInQKernel.Contrib.OneProof.RC.Even.AppEColsGeneric

/-!
# Appendix E, the central specialization of the normalized two-term model

The positive model's conjuncts at the central specialization `σ₀ = centralSpec x` (character
evaluation at `x`, then `t ↦ 0`) from the normalized minimal two-term model `TwoTermNorm`:

* `bcUnitH1_twoTermH1ClassMap`: the unit map on `H¹` sends the class of `v` to the class of `f ∘ v`;
* `twoTermHomologyTwoEquiv`: the homology object `H²(Q)` is `Z² / d̄(Q¹/B¹)`;
* `baseChangeHom_comp_lamGroupToOuter`: the outer base change at `x` factors through character
  evaluation `Λ[G] → Λ` (PROVED for `Λ[G] = LamGroupRing`), as does `centralSpec x` (by definition).
-/

open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory ZInQ.Manuscript.RC.Even.Outer

/-! ## The unit map on the classes of a two-term model -/

section UnitClass

variable {Rb S : Type} [CommRing Rb] [CommRing S] {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁]
  [Fintype ι₂] [DecidableEq ι₂] (D : Matrix ι₂ ι₁ Rb) {P : CochainComplex (ModuleCat.{0} Rb) ℤ}
  (g₀ : twoTermComplex D ⟶ P)

omit [Fintype ι₂] [DecidableEq ι₂] [DecidableEq ι₁] in
/-- `f ∘ v` lies in the kernel of `D.map f` when `v` lies in that of `D` (PROVED). -/
theorem comp_mem_ker_unit (f : Rb →+* S) (v : LinearMap.ker D.mulVecLin) :
    (fun i => f ((v : ι₁ → Rb) i)) ∈ LinearMap.ker (bcMat f D).mulVecLin := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, bcMat_eq]
  have hv : D.mulVec (v : ι₁ → Rb) = 0 := LinearMap.mem_ker.mp v.2
  funext r
  have h1 := RingHom.map_mulVec f D (v : ι₁ → Rb) r
  rw [hv, Pi.zero_apply, map_zero] at h1
  exact h1.symm

/-- **The unit map on `H¹` and the classes of the models** (PROVED): `H¹(P) → H¹(P ⊗ S)` sends
the class of `v` to the class of `f ∘ v` in the base-changed model. -/
theorem bcUnitH1_twoTermH1ClassMap (f : Rb →+* S) (v : LinearMap.ker D.mulVecLin) :
    bcUnitH1 f P (twoTermH1ClassMap D g₀ v) =
      twoTermH1ClassMap (bcMat f D) (modelAt D g₀ f) ⟨_, comp_mem_ker_unit D f v⟩ := by
  apply Subtype.ext
  change Submodule.Quotient.mk (bcUnitMap f (P.X 1) ((g₀.f 1).hom
      ((HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom D.mulVecLin)
        twoTermRel12).inv.hom (v : ι₁ → Rb)))) =
    Submodule.Quotient.mk (((modelAt D g₀ f).f 1).hom
      ((HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom (bcMat f D).mulVecLin)
        twoTermRel12).inv.hom (fun i => f ((v : ι₁ → Rb) i))))
  congr 1
  simp only [modelAt, HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [bcTwoTermHom_f_one, bcFinFunEquiv_apply_comp, bcUnitMap_apply, bcUnitMap_apply]
  erw [ModuleCat.ExtendScalars.map_tmul]
  rfl

end UnitClass

/-! ## The degree-two homology object -/

section HomologyTwo

variable {S : Type} [CommRing S]

/-- The two descriptions of the degree-two boundaries agree (PROVED). -/
theorem range_moduleCatToCycles_two (Q : CochainComplex (ModuleCat.{0} S) ℤ) :
    LinearMap.range (Q.sc' 1 2 3).moduleCatToCycles = LinearMap.range (twoTermDbar Q) := by
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    refine ⟨Submodule.Quotient.mk y, ?_⟩
    apply Subtype.ext
    rw [twoTermDbar_mk]
    rfl
  · rintro _ ⟨q, rfl⟩
    induction q using Submodule.Quotient.induction_on with
    | H y =>
    refine ⟨y, ?_⟩
    apply Subtype.ext
    rw [twoTermDbar_mk]
    rfl

/-- **`H²(Q)` (the homology object) is `Z² / d̄(Q¹/B¹)`** (PROVED). -/
def twoTermHomologyTwoEquiv (Q : CochainComplex (ModuleCat.{0} S) ℤ) :
    Q.homology 2 ≃ₗ[S] (twoTermZ2 Q ⧸ LinearMap.range (twoTermDbar Q)) :=
  ((Q.homologyIsoSc' 1 2 3 (by rw [CochainComplex.prev]; norm_num)
    (by rw [CochainComplex.next]; norm_num)) ≪≫
      (Q.sc' 1 2 3).moduleCatHomologyIso).toLinearEquiv.trans
    (Submodule.quotEquivOfEq _ _ (range_moduleCatToCycles_two Q))

end HomologyTwo

/-! ## The factorization of both specializations through character evaluation -/

section Factor

attribute [local instance] Nat.fact_prime_two

/-- **The outer base change at `x` factors through `χ_x : Λ[G] → Λ`** (PROVED):
`κ ∘ χ_x ∘ (Λ[G] → 𝒪₀[G]) = (Λ → A → Frac A) ∘ χ_x`. -/
theorem baseChangeHom_comp_lamGroupToOuter (A : Subring (PowerSeries ℚ_[2]))
    (hΛ : ∀ l : PowerSeries ℤ_[2], coeLam l ∈ A) {nb : ℕ} (x : Fin nb → ZMod 2) :
    (baseChangeHom A hΛ x).comp (lamGroupToOuter nb) =
      (lamToFrac A hΛ).comp (charEvalB (PowerSeries ℤ_[2]) x).toRingHom := by
  refine RingHom.ext fun l => ?_
  induction l using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | single g r =>
    rw [RingHom.comp_apply, RingHom.comp_apply, lamGroupToOuter_single, baseChangeHom_apply,
      charEvalB_single, map_mul, map_intCast, lamTwoMap, IsLocalization.lift_eq,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, charEvalB_single, map_mul, map_intCast]

/-- **The central specialization is character evaluation followed by `t ↦ 0`** (by definition). -/
theorem centralSpec_eq {nb : ℕ} (x : Fin nb → ZMod 2) :
    centralSpec x = (PowerSeries.constantCoeff : PowerSeries ℤ_[2] →+* ℤ_[2]).comp
      (charEvalB (PowerSeries ℤ_[2]) x).toRingHom := rfl

end Factor

/-! ## The normalized determinant over the fraction field of a DVR -/

section DVRNorm

variable {R : Type} [CommRing R] {K : Type} [Field K] [Algebra R K]
  {Q : CochainComplex (ModuleCat.{0} R) ℤ} {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁]
  (D : Matrix ι₂ ι₁ R) (g : twoTermComplex D ⟶ Q) (hg : QuasiIso g)

/-- The degree-one class map of a quasi-isomorphic two-term model, as an isomorphism. -/
def classEquiv : LinearMap.ker D.mulVecLin ≃ₗ[R] LinearMap.ker (twoTermDbar Q) :=
  LinearEquiv.ofBijective (twoTermH1ClassMap D g)
    (bijective_twoTermH1ClassMap D g ((quasiIso_iff g).mp hg 1))

/-- The coordinates of a degree-one class, pushed to `K`. -/
def coordK (c : LinearMap.ker (twoTermDbar Q)) : ι₁ → K :=
  fun r => algebraMap R K ((((classEquiv D g hg).symm c : LinearMap.ker D.mulVecLin) : ι₁ → R) r)

theorem coordK_mem (c : LinearMap.ker (twoTermDbar Q)) :
    coordK (K := K) D g hg c ∈ LinearMap.ker (D.map (algebraMap R K)).mulVecLin := by
  have h := comp_mem_ker_unit D (algebraMap R K) ((classEquiv D g hg).symm c)
  rw [bcMat_eq] at h
  exact h

/-- The coordinates over `K` as vectors of the kernel. -/
def coordKer (c : LinearMap.ker (twoTermDbar Q)) :
    LinearMap.ker (D.map (algebraMap R K)).mulVecLin :=
  ⟨coordK D g hg c, coordK_mem D g hg c⟩

theorem coordKer_add_smul (c₀ c₁ : LinearMap.ker (twoTermDbar Q)) (a b : R) :
    coordKer (K := K) D g hg (a • c₀ + b • c₁) =
      algebraMap R K a • coordKer D g hg c₀ + algebraMap R K b • coordKer D g hg c₁ := by
  apply Subtype.ext
  funext r
  simp only [coordKer, coordK, map_add, map_smul, Submodule.coe_add, Submodule.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_mul]

end DVRNorm

section DVRNorm2

variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type} [Field K]
  [Algebra R K] [IsFractionRing R K] {Q : CochainComplex (ModuleCat.{0} R) ℤ} {ι₁ ι₂ : Type}
  [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] (D : Matrix ι₂ ι₁ R)
  (g : twoTermComplex D ⟶ Q) (hg : QuasiIso g) (e : Fin 2 ⊕ ι₂ ≃ ι₁) (s : ι₂ → ι₁ → K)
  {V : Type} [AddCommGroup V] [Module K V]
  (lat : LinearMap.ker (twoTermDbar Q) →ₛₗ[algebraMap R K] V)

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
/-- The determinant of two degree-one classes against the sections. -/
def detK (c₀ c₁ : LinearMap.ker (twoTermDbar Q)) : K :=
  colsAlt (D.map (algebraMap R K)) s e ![coordKer D g hg c₀, coordKer D g hg c₁]

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] [Fintype ι₂] [DecidableEq ι₂] in
theorem detK_eq (c₀ c₁ : LinearMap.ker (twoTermDbar Q)) :
    detK D g hg e s c₀ c₁ = (colsMatrix e (fun k r => algebraMap R K
      ((![(classEquiv D g hg).symm c₀, (classEquiv D g hg).symm c₁] k : ι₁ → R) r)) s).det := by
  rw [detK, colsAlt_apply]
  congr 2
  funext k
  fin_cases k <;> rfl

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] [Fintype ι₂] [DecidableEq ι₂] in
/-- **The wedge of two classes against a basis** (PROVED): `det[b₀, b₁] · (lat c₀ ∧ lat c₁) =
det[c₀, c₁] · (lat b₀ ∧ lat b₁)`. -/
theorem detK_smul_ιMulti_lat (hb : Module.Basis (Fin 2) R (LinearMap.ker (twoTermDbar Q)))
    (c₀ c₁ : LinearMap.ker (twoTermDbar Q)) :
    detK D g hg e s (hb 0) (hb 1) • exteriorPower.ιMulti K 2 ![lat c₀, lat c₁] =
      detK D g hg e s c₀ c₁ • exteriorPower.ιMulti K 2 ![lat (hb 0), lat (hb 1)] := by
  have hc : ∀ c : LinearMap.ker (twoTermDbar Q), c = hb.repr c 0 • hb 0 + hb.repr c 1 • hb 1 :=
    fun c => (hb.sum_repr c).symm.trans (Fin.sum_univ_two _)
  have hlat : ∀ c : LinearMap.ker (twoTermDbar Q), lat c =
      algebraMap R K (hb.repr c 0) • lat (hb 0) + algebraMap R K (hb.repr c 1) • lat (hb 1) := by
    intro c
    conv_lhs => rw [hc c]
    rw [map_add, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ]
  have hdet : ∀ c c' : LinearMap.ker (twoTermDbar Q), detK D g hg e s c c' =
      (algebraMap R K (hb.repr c 0) * algebraMap R K (hb.repr c' 1) -
        algebraMap R K (hb.repr c 1) * algebraMap R K (hb.repr c' 0)) *
        detK D g hg e s (hb 0) (hb 1) := by
    intro c c'
    rw [detK, detK]
    conv_lhs => rw [hc c, hc c', coordKer_add_smul, coordKer_add_smul]
    rw [AlternatingMap.map_pair_lin, smul_eq_mul]
  rw [hlat c₀, hlat c₁, AlternatingMap.map_pair_lin, hdet c₀ c₁, smul_smul, mul_comm]

/-- The degree-one classes of a basis have nonzero determinant (PROVED). -/
theorem detK_ne_zero (hs : ∀ j, (D.map (algebraMap R K)).mulVec (s j) = Pi.single j 1)
    (hb : Module.Basis (Fin 2) R (LinearMap.ker (twoTermDbar Q))) :
    detK D g hg e s (hb 0) (hb 1) ≠ 0 := by
  have ha : twoTermH1Class D g ((classEquiv D g hg).symm (hb 0)) =
      (hb 0 : Q.X 1 ⧸ twoTermB1 Q) := by
    rw [← twoTermH1ClassMap_coe]
    exact congrArg Subtype.val ((classEquiv D g hg).apply_symm_apply (hb 0))
  have he : twoTermH1Class D g ((classEquiv D g hg).symm (hb 1)) =
      (hb 1 : Q.X 1 ⧸ twoTermB1 Q) := by
    rw [← twoTermH1ClassMap_coe]
    exact congrArg Subtype.val ((classEquiv D g hg).apply_symm_apply (hb 1))
  obtain ⟨δ, -, w, hw, -⟩ := exists_det_twoTermModel (hbas := hb) (K := K) D g hg _ _ ha he s hs e
  rw [detK_eq]
  intro h0
  rw [h0, mul_zero] at hw
  exact w.ne_zero ((IsFractionRing.injective R K) (hw.symm.trans (map_zero _).symm))

/-- **The normalized determinant element** relative to a basis `b`:
`θ = det[b₀, b₁]⁻¹ · (lat b₀ ∧ lat b₁)`. -/
def θnorm (hb : Module.Basis (Fin 2) R (LinearMap.ker (twoTermDbar Q))) : ⋀[K]^2 V :=
  (detK D g hg e s (hb 0) (hb 1))⁻¹ • exteriorPower.ιMulti K 2 ![lat (hb 0), lat (hb 1)]

/-- **Every wedge of two classes is its determinant times the normalized element** (PROVED). -/
theorem ιMulti_lat_eq_detK_smul (hs : ∀ j, (D.map (algebraMap R K)).mulVec (s j) = Pi.single j 1)
    (hb : Module.Basis (Fin 2) R (LinearMap.ker (twoTermDbar Q)))
    (c₀ c₁ : LinearMap.ker (twoTermDbar Q)) :
    exteriorPower.ιMulti K 2 ![lat c₀, lat c₁] =
      detK D g hg e s c₀ c₁ • θnorm D g hg e s lat hb := by
  have h := detK_smul_ιMulti_lat D g hg e s lat hb c₀ c₁
  have h0 := detK_ne_zero D g hg e s hs hb
  rw [θnorm, smul_smul, mul_comm, ← smul_smul, ← h, smul_smul, inv_mul_cancel₀ h0, one_smul]

/-- **The model-free determinant statement for the normalized element, for every basis**
(PROVED). -/
theorem θnorm_modelFree (hs : ∀ j, (D.map (algebraMap R K)).mulVec (s j) = Pi.single j 1)
    (hb₀ hb : Module.Basis (Fin 2) R (LinearMap.ker (twoTermDbar Q))) :
    TwoTermDetModelFree Q hb lat (θnorm D g hg e s lat hb₀) := by
  have ha : twoTermH1Class D g ((classEquiv D g hg).symm (hb 0)) =
      (hb 0 : Q.X 1 ⧸ twoTermB1 Q) := by
    rw [← twoTermH1ClassMap_coe]
    exact congrArg Subtype.val ((classEquiv D g hg).apply_symm_apply (hb 0))
  have he : twoTermH1Class D g ((classEquiv D g hg).symm (hb 1)) =
      (hb 1 : Q.X 1 ⧸ twoTermB1 Q) := by
    rw [← twoTermH1ClassMap_coe]
    exact congrArg Subtype.val ((classEquiv D g hg).apply_symm_apply (hb 1))
  refine modelFree_of_twoTermDetAt D g hg _ _ ha he s hs e ⟨1, ?_⟩
  have h := ιMulti_lat_eq_detK_smul D g hg e s lat hs hb₀ (hb 0) (hb 1)
  have h0 := detK_ne_zero D g hg e s hs hb
  rw [Units.val_one, map_one, one_mul, ← detK_eq, h, smul_smul, inv_mul_cancel₀ h0, one_smul]

end DVRNorm2

/-! ## A basis of the kernel over a principal ideal domain -/

section KerBasis

variable {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] {K : Type} [Field K]
  [Algebra R K] [IsFractionRing R K] {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
  [DecidableEq ι₂]

omit [IsPrincipalIdealRing R] [Fintype ι₂] [DecidableEq ι₂] [DecidableEq ι₁] in
/-- The kernel of an integral matrix is torsion-free (PROVED). -/
theorem torsion_ker_eq_bot (D : Matrix ι₂ ι₁ R) :
    Submodule.torsion R (LinearMap.ker D.mulVecLin) = ⊥ := by
  rw [eq_bot_iff]
  intro u hu
  obtain ⟨⟨r, hr⟩, hru⟩ := (Submodule.mem_torsion_iff u).mp hu
  rw [Submodule.mem_bot]
  apply Subtype.ext
  funext i
  have h := congrFun (congrArg Subtype.val hru) i
  simp only [Submodule.coe_zero, Pi.zero_apply] at h
  exact (mul_eq_zero.mp h).resolve_left (nonZeroDivisors.ne_zero hr)

omit [DecidableEq ι₁] in
/-- **A basis of the integral kernel with two elements** (PROVED): when `D ⊗ K` has sections and
`ι₁ ≃ Fin 2 ⊕ ι₂`, the kernel of `D` over the principal ideal domain `R` is free of rank two. -/
theorem nonempty_basis_ker (D : Matrix ι₂ ι₁ R) (e : Fin 2 ⊕ ι₂ ≃ ι₁) (s : ι₂ → ι₁ → K)
    (hs : ∀ j, (D.map (algebraMap R K)).mulVec (s j) = Pi.single j 1) :
    Nonempty (Module.Basis (Fin 2) R (LinearMap.ker D.mulVecLin)) := by
  obtain ⟨n, b⟩ := Submodule.basisOfPid (Pi.basisFun R ι₁) (LinearMap.ker D.mulVecLin)
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have hmem : ∀ u : LinearMap.ker D.mulVecLin, (fun i => algebraMap R K ((u : ι₁ → R) i)) ∈
      LinearMap.ker (D.map (algebraMap R K)).mulVecLin := by
    intro u
    have h := comp_mem_ker_unit D (algebraMap R K) u
    rw [bcMat_eq] at h
    exact h
  let v : Fin n → LinearMap.ker (D.map (algebraMap R K)).mulVecLin :=
    fun k => ⟨_, hmem (b k)⟩
  have hv : ∀ (r : Fin n → R), (∑ k, algebraMap R K (r k) • v k :
      LinearMap.ker (D.map (algebraMap R K)).mulVecLin) =
      ⟨_, hmem (∑ k, r k • b k)⟩ := by
    intro r
    apply Subtype.ext
    funext i
    simp [v, Finset.sum_apply, map_sum, map_mul, Algebra.smul_def]
  -- linear independence over `K`
  have hli : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    obtain ⟨⟨d, hd⟩, hdc⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R)
      Finset.univ c
    choose r hr using fun k => hdc k (Finset.mem_univ k)
    have hd0 : algebraMap R K d ≠ 0 :=
      (map_ne_zero_iff _ hinj).mpr (nonZeroDivisors.ne_zero hd)
    have h1 : (∑ k, algebraMap R K (r k) • v k :
        LinearMap.ker (D.map (algebraMap R K)).mulVecLin) = 0 := by
      have : ∀ k, algebraMap R K (r k) = algebraMap R K d * c k := fun k => by
        rw [hr k, Algebra.smul_def]
      simp only [this, mul_smul, ← Finset.smul_sum, hc, smul_zero]
    rw [hv] at h1
    have h2 : ∑ k, r k • b k = 0 := by
      apply Subtype.ext
      funext i
      have := congrFun (congrArg Subtype.val h1) i
      simp only [Submodule.coe_zero, Pi.zero_apply] at this
      exact hinj (by rw [this]; simp)
    have h3 := (Fintype.linearIndependent_iff.mp b.linearIndependent) r h2
    intro k
    have := hr k
    rw [h3 k, map_zero, Algebra.smul_def] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hd0
  -- spanning over `K`
  have hsp : ⊤ ≤ Submodule.span K (Set.range v) := by
    rintro ⟨u, hu⟩ -
    obtain ⟨⟨d, hd⟩, hdu⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R)
      Finset.univ u
    choose w hw using fun i => hdu i (Finset.mem_univ i)
    have hd0 : algebraMap R K d ≠ 0 :=
      (map_ne_zero_iff _ hinj).mpr (nonZeroDivisors.ne_zero hd)
    have hwmem : w ∈ LinearMap.ker D.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      funext j
      apply hinj
      have hu' := congrFun (LinearMap.mem_ker.mp hu) j
      rw [Matrix.mulVecLin_apply] at hu'
      rw [Pi.zero_apply, map_zero, RingHom.map_mulVec]
      have : ⇑(algebraMap R K) ∘ w = algebraMap R K d • u := by
        funext i
        rw [Function.comp_apply, hw i, Pi.smul_apply, Algebra.smul_def, smul_eq_mul]
      rw [this, Matrix.mulVec_smul, Pi.smul_apply, hu', Pi.zero_apply, smul_zero]
    have hwb := b.sum_repr ⟨w, hwmem⟩
    have hdu' : (⟨u, hu⟩ : LinearMap.ker (D.map (algebraMap R K)).mulVecLin) =
        (algebraMap R K d)⁻¹ • ∑ k, algebraMap R K (b.repr ⟨w, hwmem⟩ k) • v k := by
      rw [hv, hwb]
      apply Subtype.ext
      funext i
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [hw i, Algebra.smul_def, ← mul_assoc]
      change u i = ((algebraMap R K) d)⁻¹ * (algebraMap R K) d * u i
      rw [inv_mul_cancel₀ hd0, one_mul]
    rw [hdu']
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_)
    exact Submodule.subset_span ⟨k, rfl⟩
  have hn : n = 2 := by
    have h1 := Module.finrank_eq_card_basis (Module.Basis.mk hli hsp)
    rw [finrank_ker_of_sections (D.map (algebraMap R K)) s e hs, Fintype.card_fin] at h1
    exact h1.symm
  subst hn
  exact ⟨b⟩

end KerBasis

/-! ## The (E.4) scalar at `x` in coordinates -/

section ScalarX

variable {A : Subring (PowerSeries ℚ_[2])} {nb : ℕ} {hΛ : ∀ l : PowerSeries ℤ_[2], coeLam l ∈ A}
  {ΛG : Type} [CommRing ΛG] {toOuter : ΛG →+* LamTwoGroupRing nb} {Pm : EvenPosModel hΛ ΛG toOuter}

/-- The coordinates over `Λ[G]` of a degree-one class of the positive model. -/
def EvenPosModel.TwoTermNorm.coordΛ (N : Pm.TwoTermNorm) (c : LinearMap.ker (twoTermDbar Pm.P)) :
    LinearMap.ker N.D.mulVecLin :=
  have := N.iso
  (classEquiv N.D N.g₀ inferInstance).symm c

theorem EvenPosModel.TwoTermNorm.classMap_coordΛ (N : Pm.TwoTermNorm)
    (c : LinearMap.ker (twoTermDbar Pm.P)) :
    twoTermH1ClassMap N.D N.g₀ (N.coordΛ c) = c := by
  have := N.iso
  exact (classEquiv N.D N.g₀ inferInstance).apply_symm_apply c

/-- The coordinates of `aΛ, bΛ` pushed to `K` at `x`. -/
def EvenPosModel.TwoTermNorm.ratCoord (N : Pm.TwoTermNorm) (x : Fin nb → ZMod 2)
    (c : LinearMap.ker (twoTermDbar Pm.P)) :
    LinearMap.ker (bcMat (S := FractionRing A) (ratHom hΛ toOuter x) N.D).mulVecLin :=
  ⟨_, comp_mem_ker_unit N.D (ratHom hΛ toOuter x) (N.coordΛ c)⟩

/-- The rational unit map sends a class to the class of its pushed coordinates (PROVED). -/
theorem EvenPosModel.TwoTermNorm.ratUnitH1_eq (N : Pm.TwoTermNorm) (x : Fin nb → ZMod 2)
    (c : LinearMap.ker (twoTermDbar Pm.P)) :
    ratUnitH1 hΛ toOuter x Pm.P c = N.ratClassMap x (N.ratCoord x c) := by
  have h := bcUnitH1_twoTermH1ClassMap (S := FractionRing A) N.D N.g₀ (ratHom hΛ toOuter x)
    (N.coordΛ c)
  have h2 := N.classMap_coordΛ c
  have h3 : bcUnitH1 (ratHom hΛ toOuter x) Pm.P (twoTermH1ClassMap N.D N.g₀ (N.coordΛ c)) =
      bcUnitH1 (ratHom hΛ toOuter x) Pm.P c := congrArg _ h2
  exact h3.symm.trans h

/-- **The (E.4) scalar at `x` is a determinant** (PROVED):
`u_x = 2^{−c_E} · det[a, b | s_B]` in the normalized coordinates of the two-term model. -/
theorem EvenPosModel.TwoTermNorm.scalar_eq (N : Pm.TwoTermNorm) (cE : ℕ) (x : Fin nb → ZMod 2) :
    (Pm.wedge cE).scalar x = ((2 : FractionRing A) ^ cE)⁻¹ *
      colsAlt (bcMat (S := FractionRing A) (ratHom hΛ toOuter x) N.D) (N.sK x) N.e
        ![N.ratCoord x Pm.aΛ, N.ratCoord x Pm.bΛ] := by
  -- the wedge of the coordinates is `c` times the normalized wedge
  have hratio := det_smul_ιMulti_eq (bcMat (S := FractionRing A) (ratHom hΛ toOuter x) N.D)
    (N.sK x) N.e (N.hsK x) (N.uK x 0) (N.uK x 1) (N.ratCoord x Pm.aΛ) (N.ratCoord x Pm.bΛ)
  have h1 : exteriorPower.ιMulti (FractionRing A) 2 ![N.ratCoord x Pm.aΛ, N.ratCoord x Pm.bΛ] =
      colsAlt (bcMat (S := FractionRing A) (ratHom hΛ toOuter x) N.D) (N.sK x) N.e
        ![N.ratCoord x Pm.aΛ, N.ratCoord x Pm.bΛ] •
        exteriorPower.ιMulti (FractionRing A) 2 ![N.uK x 0, N.uK x 1] :=
    (one_smul _ _).symm.trans ((congrArg (fun t => t • exteriorPower.ιMulti (FractionRing A) 2
      ![N.ratCoord x Pm.aΛ, N.ratCoord x Pm.bΛ]) (N.colsAlt_uK x).symm).trans hratio.symm)
  have hvec : ![ratUnitH1 hΛ toOuter x Pm.P Pm.aΛ, ratUnitH1 hΛ toOuter x Pm.P Pm.bΛ] =
      (⇑(N.ratClassMap x) ∘ ![N.ratCoord x Pm.aΛ, N.ratCoord x Pm.bΛ]) := by
    funext k
    fin_cases k
    · exact N.ratUnitH1_eq x Pm.aΛ
    · exact N.ratUnitH1_eq x Pm.bΛ
  have h2 : exteriorPower.ιMulti (FractionRing A) 2
      ![ratUnitH1 hΛ toOuter x Pm.P Pm.aΛ, ratUnitH1 hΛ toOuter x Pm.P Pm.bΛ] =
      colsAlt (bcMat (S := FractionRing A) (ratHom hΛ toOuter x) N.D) (N.sK x) N.e
        ![N.ratCoord x Pm.aΛ, N.ratCoord x Pm.bΛ] • (Pm.wedge cE).θ x :=
    ((congrArg (exteriorPower.ιMulti (FractionRing A) 2) hvec).trans
      (exteriorPower.map_apply_ιMulti (N.ratClassMap x)
        ![N.ratCoord x Pm.aΛ, N.ratCoord x Pm.bΛ]).symm).trans
      ((congrArg (exteriorPower.map 2 (N.ratClassMap x)) h1).trans
        ((map_smul _ _ _).trans (congrArg (fun w => colsAlt (bcMat (S := FractionRing A)
          (ratHom hΛ toOuter x) N.D) (N.sK x) N.e ![N.ratCoord x Pm.aΛ, N.ratCoord x Pm.bΛ] • w)
          (N.θ_eq cE x).symm)))
  exact ((Pm.wedge cE).scalar_unique x ((congrArg (fun w => ((2 : FractionRing A) ^ cE)⁻¹ • w)
    h2).trans (smul_smul _ _ _))).symm

end ScalarX

/-! ## Adjugate sections at a central pivot, and the scalar at `x` -/

section Pivot

variable {A : Subring (PowerSeries ℚ_[2])} {nb : ℕ} {hΛ : ∀ l : PowerSeries ℤ_[2], coeLam l ∈ A}
  {ΛG : Type} [CommRing ΛG] {toOuter : ΛG →+* LamTwoGroupRing nb} {Pm : EvenPosModel hΛ ΛG toOuter}

/-- The numerator `det[ρ a, ρ b | adj]` over `Λ` for a pivot ordering `e₀`. -/
def EvenPosModel.TwoTermNorm.numΛ (N : Pm.TwoTermNorm) (ρx : ΛG →+* PowerSeries ℤ_[2])
    (e₀ : Fin 2 ⊕ Fin N.n₂ ≃ Fin N.n₁) : PowerSeries ℤ_[2] :=
  (colsMatrix N.e (fun k r => ρx (((![N.coordΛ Pm.aΛ, N.coordΛ Pm.bΛ] k :
    LinearMap.ker N.D.mulVecLin) : Fin N.n₁ → ΛG) r)) (adjSections (N.D.map ρx) e₀)).det

/-- The pivot determinant over `Λ`. -/
def EvenPosModel.TwoTermNorm.pivΛ (N : Pm.TwoTermNorm) (ρx : ΛG →+* PowerSeries ℤ_[2])
    (e₀ : Fin 2 ⊕ Fin N.n₂ ≃ Fin N.n₁) : PowerSeries ℤ_[2] :=
  (pivotBlock (N.D.map ρx) e₀).det

/-- Pushed adjugate sections are sections of the pushed matrix, up to the pivot (PROVED). -/
theorem mulVec_map_adjSections {L : Type} [CommRing L] (φ : PowerSeries ℤ_[2] →+* L) {n₁ n₂ : ℕ}
    (Dx : Matrix (Fin n₂) (Fin n₁) (PowerSeries ℤ_[2])) (e₀ : Fin 2 ⊕ Fin n₂ ≃ Fin n₁)
    (j : Fin n₂) :
    (Dx.map φ).mulVec (fun c => φ (adjSections Dx e₀ j c)) =
      φ (pivotBlock Dx e₀).det • Pi.single j 1 := by
  funext i
  have h := RingHom.map_mulVec φ Dx (adjSections Dx e₀ j) i
  rw [mulVec_adjSections, Pi.smul_apply, smul_eq_mul, map_mul] at h
  change (Dx.map φ).mulVec (⇑φ ∘ adjSections Dx e₀ j) i = _
  rw [← h, Pi.smul_apply, smul_eq_mul]
  congr 1
  by_cases hij : i = j
  · subst hij
    simp
  · simp [Pi.single_eq_of_ne hij]

/-- Scaled pushed adjugate sections are sections (PROVED). -/
theorem mulVec_inv_smul_map_adjSections {L : Type} [Field L] (φ : PowerSeries ℤ_[2] →+* L)
    {n₁ n₂ : ℕ} (Dx : Matrix (Fin n₂) (Fin n₁) (PowerSeries ℤ_[2])) (e₀ : Fin 2 ⊕ Fin n₂ ≃ Fin n₁)
    (hm : φ (pivotBlock Dx e₀).det ≠ 0) (j : Fin n₂) :
    (Dx.map φ).mulVec ((φ (pivotBlock Dx e₀).det)⁻¹ • fun c => φ (adjSections Dx e₀ j c)) =
      Pi.single j 1 := by
  rw [Matrix.mulVec_smul, mulVec_map_adjSections, smul_smul, inv_mul_cancel₀ hm, one_smul]

/-- The determinant against scaled pushed adjugate sections (PROVED). -/
theorem det_colsMatrix_adj {L : Type} [Field L] (φ : PowerSeries ℤ_[2] →+* L) {n₁ n₂ : ℕ}
    (e : Fin 2 ⊕ Fin n₂ ≃ Fin n₁) (h : Fin 2 → Fin n₁ → PowerSeries ℤ_[2])
    (Dx : Matrix (Fin n₂) (Fin n₁) (PowerSeries ℤ_[2])) (e₀ : Fin 2 ⊕ Fin n₂ ≃ Fin n₁) :
    (colsMatrix e (fun k r => φ (h k r))
      (fun j => (φ (pivotBlock Dx e₀).det)⁻¹ • fun c => φ (adjSections Dx e₀ j c))).det =
      ((φ (pivotBlock Dx e₀).det)⁻¹) ^ n₂ * φ (colsMatrix e h (adjSections Dx e₀)).det := by
  rw [det_colsMatrix_smul_sections, Fintype.card_fin, det_colsMatrix_map]

/-- **The (E.4) scalar at `x` against a central pivot** (PROVED):
`u_x · 2^{c_E} m^{n₂} = det[ρ a, ρ b | adj]` in `Frac A`, where `m` is the pivot minor over `Λ`. -/
theorem EvenPosModel.TwoTermNorm.scalar_mul_eq (N : Pm.TwoTermNorm) (cE : ℕ)
    (x : Fin nb → ZMod 2) (ρx : ΛG →+* PowerSeries ℤ_[2])
    (hρ : (baseChangeHom A hΛ x).comp toOuter = (lamToFrac A hΛ).comp ρx)
    (e₀ : Fin 2 ⊕ Fin N.n₂ ≃ Fin N.n₁) (hm : lamToFrac A hΛ (N.pivΛ ρx e₀) ≠ 0) :
    (Pm.wedge cE).scalar x * lamToFrac A hΛ (2 ^ cE * N.pivΛ ρx e₀ ^ N.n₂) =
      lamToFrac A hΛ (N.numΛ ρx e₀) := by
  have hrat : ratHom hΛ toOuter x = (lamToFrac A hΛ).comp ρx := hρ
  have hDK : bcMat (S := FractionRing A) (ratHom hΛ toOuter x) N.D =
      (N.D.map ρx).map (lamToFrac A hΛ) := by
    rw [bcMat_eq, Matrix.map_map, hrat]
    rfl
  have hs' : ∀ j, (bcMat (S := FractionRing A) (ratHom hΛ toOuter x) N.D).mulVec
      ((lamToFrac A hΛ (N.pivΛ ρx e₀))⁻¹ •
        fun c => lamToFrac A hΛ (adjSections (N.D.map ρx) e₀ j c)) = Pi.single j 1 := by
    intro j
    rw [hDK]
    exact mulVec_inv_smul_map_adjSections (lamToFrac A hΛ) (N.D.map ρx) e₀ hm j
  have hcols : (fun k => ((![N.ratCoord x Pm.aΛ, N.ratCoord x Pm.bΛ] k :
      LinearMap.ker (bcMat (S := FractionRing A) (ratHom hΛ toOuter x) N.D).mulVecLin) :
        Fin N.n₁ → FractionRing A)) = fun k r => lamToFrac A hΛ (ρx (((![N.coordΛ Pm.aΛ,
          N.coordΛ Pm.bΛ] k : LinearMap.ker N.D.mulVecLin) : Fin N.n₁ → ΛG) r)) := by
    funext k r
    fin_cases k
    · exact congrFun (congrArg DFunLike.coe hrat) _
    · exact congrFun (congrArg DFunLike.coe hrat) _
  have hdet : colsAlt (bcMat (S := FractionRing A) (ratHom hΛ toOuter x) N.D) (N.sK x) N.e
      ![N.ratCoord x Pm.aΛ, N.ratCoord x Pm.bΛ] =
      ((lamToFrac A hΛ (N.pivΛ ρx e₀))⁻¹) ^ N.n₂ * lamToFrac A hΛ (N.numΛ ρx e₀) := by
    rw [colsAlt_apply]
    rw [← det_colsMatrix_sections_eq (bcMat (S := FractionRing A) (ratHom hΛ toOuter x) N.D) N.e
      _ (fun k => LinearMap.mem_ker.mp (![N.ratCoord x Pm.aΛ, N.ratCoord x Pm.bΛ] k).2)
      (N.sK x) _ (N.hsK x) hs']
    rw [hcols]
    exact det_colsMatrix_adj (lamToFrac A hΛ) N.e _ (N.D.map ρx) e₀
  have h2 : (2 : FractionRing A) ≠ 0 := by
    intro h0
    have h1 : algebraMap A (FractionRing A) ⟨coeLam 2, hΛ 2⟩ = 0 := by
      rw [← lamToFrac_apply, map_ofNat]
      exact h0
    rw [map_eq_zero_iff _ (IsFractionRing.injective A (FractionRing A))] at h1
    have h3 : coeLam (2 : PowerSeries ℤ_[2]) = coeLam 0 := by
      rw [map_zero]
      exact congrArg Subtype.val h1
    have h4 := congrArg PowerSeries.constantCoeff (coeLam_injective h3)
    rw [map_ofNat, map_zero] at h4
    exact two_ne_zero h4
  rw [N.scalar_eq cE x, hdet, map_mul, map_pow, map_pow, map_ofNat]
  have h2c : (2 : FractionRing A) ^ cE ≠ 0 := pow_ne_zero _ h2
  have hmc : (lamToFrac A hΛ (N.pivΛ ρx e₀)) ^ N.n₂ ≠ 0 := pow_ne_zero _ hm
  rw [inv_pow]
  calc ((2 : FractionRing A) ^ cE)⁻¹ * ((lamToFrac A hΛ (N.pivΛ ρx e₀) ^ N.n₂)⁻¹ *
        lamToFrac A hΛ (N.numΛ ρx e₀)) * (2 ^ cE * lamToFrac A hΛ (N.pivΛ ρx e₀) ^ N.n₂)
      = (((2 : FractionRing A) ^ cE)⁻¹ * 2 ^ cE) * ((lamToFrac A hΛ (N.pivΛ ρx e₀) ^ N.n₂)⁻¹ *
          lamToFrac A hΛ (N.pivΛ ρx e₀) ^ N.n₂) * lamToFrac A hΛ (N.numΛ ρx e₀) := by ring
    _ = lamToFrac A hΛ (N.numΛ ρx e₀) := by
        rw [inv_mul_cancel₀ h2c, inv_mul_cancel₀ hmc, one_mul, one_mul]

/-- **The central coefficient of `u_x`** (PROVED): `u_x(0) = 2^{−c_E} · num(0) / m(0)^{n₂}` for a
pivot with `m(0) ≠ 0`. -/
theorem EvenPosModel.TwoTermNorm.constantCoeff_ux (N : Pm.TwoTermNorm) (cE : ℕ)
    (x : Fin nb → ZMod 2) (ρx : ΛG →+* PowerSeries ℤ_[2])
    (hρ : (baseChangeHom A hΛ x).comp toOuter = (lamToFrac A hΛ).comp ρx)
    (e₀ : Fin 2 ⊕ Fin N.n₂ ≃ Fin N.n₁)
    (hm0 : PowerSeries.constantCoeff (N.pivΛ ρx e₀) ≠ 0) :
    PowerSeries.constantCoeff ((Pm.wedge cE).ux x) =
      ((2 : ℚ_[2]) ^ cE)⁻¹ * (((PowerSeries.constantCoeff (N.pivΛ ρx e₀) : ℤ_[2]) : ℚ_[2]) ^ N.n₂)⁻¹ *
        ((PowerSeries.constantCoeff (N.numΛ ρx e₀) : ℤ_[2]) : ℚ_[2]) := by
  set m := N.pivΛ ρx e₀ with hmdef
  set num := N.numΛ ρx e₀ with hnumdef
  have hcc : ∀ l : PowerSeries ℤ_[2], PowerSeries.constantCoeff (coeLam l) =
      ((PowerSeries.constantCoeff l : ℤ_[2]) : ℚ_[2]) := fun l => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coeLam,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hm : lamToFrac A hΛ m ≠ 0 := by
    intro h0
    rw [lamToFrac_apply, map_eq_zero_iff _ (IsFractionRing.injective A (FractionRing A))] at h0
    have h1 : PowerSeries.constantCoeff (coeLam m) = 0 := by
      rw [show coeLam m = 0 from congrArg Subtype.val h0, map_zero]
    rw [hcc] at h1
    exact hm0 (PadicInt.coe_eq_zero.mp h1)
  have hs := N.scalar_mul_eq cE x ρx hρ e₀ hm
  rw [lamToFrac_apply, lamToFrac_apply] at hs
  have hd0 : PowerSeries.constantCoeff (coeLam (2 ^ cE * m ^ N.n₂)) ≠ 0 := by
    rw [hcc, map_mul, map_pow, map_pow, map_ofNat]
    push_cast
    exact mul_ne_zero (pow_ne_zero _ two_ne_zero)
      (pow_ne_zero _ fun h => hm0 (PadicInt.coe_eq_zero.mp h))
  have hd : (⟨coeLam (2 ^ cE * m ^ N.n₂), hΛ _⟩ : A) ≠ 0 := by
    intro h0
    apply hd0
    rw [show coeLam (2 ^ cE * m ^ N.n₂) = 0 from congrArg Subtype.val h0, map_zero]
  have hrep : IsPowerSeriesRep A ((Pm.wedge cE).scalar x)
      (coeLam num * (coeLam (2 ^ cE * m ^ N.n₂))⁻¹) := by
    refine ⟨⟨coeLam num, hΛ _⟩, ⟨coeLam (2 ^ cE * m ^ N.n₂), hΛ _⟩, hd, ?_, hs⟩
    change coeLam (2 ^ cE * m ^ N.n₂) * (coeLam num * (coeLam (2 ^ cE * m ^ N.n₂))⁻¹) =
      coeLam num
    rw [mul_comm (coeLam num), ← mul_assoc, PowerSeries.mul_inv_cancel _ hd0, one_mul]
  have hux : (Pm.wedge cE).ux x = coeLam num * (coeLam (2 ^ cE * m ^ N.n₂))⁻¹ :=
    toPowerSeries_eq_of_rep hrep
  rw [hux, map_mul, PowerSeries.constantCoeff_inv, hcc, hcc, map_mul, map_pow, map_pow, map_ofNat]
  have h2c : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := map_ofNat PadicInt.Coe.ringHom 2
  push_cast
  rw [h2c]
  ring

end Pivot

/-! ## Generic helpers at the central point -/

section CentralHelpers

attribute [local instance] Nat.fact_prime_two

/-- The `2`-adic valuation of a unit times a power of a uniformizer (PROVED). -/
theorem padic_valuation_unit_mul_pow {ϖ : ℤ_[2]} (hϖ : Irreducible ϖ) (w : ℤ_[2]ˣ) (n : ℕ) :
    (((w * ϖ ^ n : ℤ_[2]) : ℚ_[2])).valuation = n := by
  obtain ⟨u, hu⟩ := IsDiscreteValuationRing.associated_of_irreducible ℤ_[2] hϖ PadicInt.irreducible_p
  have hϖ' : ϖ = ((2 : ℕ) : ℤ_[2]) * (u⁻¹ : ℤ_[2]ˣ) := by
    rw [← hu, mul_assoc, Units.mul_inv, mul_one]
  have hc : ((w * (u⁻¹ ^ n : ℤ_[2]ˣ) : ℤ_[2]ˣ) : ℤ_[2]) ≠ 0 := Units.ne_zero _
  have hval0 : (((w * (u⁻¹ ^ n : ℤ_[2]ˣ) : ℤ_[2]ˣ) : ℤ_[2])).valuation = 0 := by
    have h1 := PadicInt.norm_eq_zpow_neg_valuation hc
    rw [PadicInt.isUnit_iff.mp (Units.isUnit _)] at h1
    have h2 : ((2 : ℕ) : ℝ) ^ (-((((w * (u⁻¹ ^ n : ℤ_[2]ˣ) : ℤ_[2]ˣ) : ℤ_[2])).valuation : ℤ)) =
        ((2 : ℕ) : ℝ) ^ (0 : ℤ) := by rw [← h1, zpow_zero]
    have := zpow_right_injective₀ (by norm_num : (0 : ℝ) < ((2 : ℕ) : ℝ))
      (by norm_num : ((2 : ℕ) : ℝ) ≠ 1) h2
    omega
  have heq : (w * ϖ ^ n : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) ^ n *
      ((w * (u⁻¹ ^ n : ℤ_[2]ˣ) : ℤ_[2]ˣ) : ℤ_[2]) := by
    rw [hϖ', mul_pow, Units.val_mul, Units.val_pow_eq_pow_val]
    push_cast
    ring
  rw [PadicInt.valuation_coe, heq, PadicInt.valuation_p_pow_mul n _ hc, hval0, add_zero]

/-- A spanning pair of a module free of rank two is a basis (PROVED). -/
theorem exists_basis_of_span_pair {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (b : Module.Basis (Fin 2) R M) (e₁ e₂ : M) (hsp : ∀ v : M, ∃ c₁ c₂ : R, v = c₁ • e₁ + c₂ • e₂) :
    ∃ hb : Module.Basis (Fin 2) R M, hb 0 = e₁ ∧ hb 1 = e₂ := by
  let f : (Fin 2 → R) →ₗ[R] M := Fintype.linearCombination R ![e₁, e₂]
  have hf : ∀ c : Fin 2 → R, f c = c 0 • e₁ + c 1 • e₂ := fun c => by
    simp [f, Fintype.linearCombination_apply, Fin.sum_univ_two]
  have hsurj : Function.Surjective f := fun v => by
    obtain ⟨c₁, c₂, hv⟩ := hsp v
    exact ⟨![c₁, c₂], by rw [hf, hv]; rfl⟩
  have hinj : Function.Injective f := by
    have h := OrzechProperty.injective_of_surjective_endomorphism
      (b.equivFun.toLinearMap.comp f) (b.equivFun.surjective.comp hsurj)
    exact fun c c' hcc => h (by simp [hcc])
  let ef : (Fin 2 → R) ≃ₗ[R] M := LinearEquiv.ofBijective f ⟨hinj, hsurj⟩
  refine ⟨Module.Basis.ofEquivFun ef.symm, ?_, ?_⟩
  · rw [Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
    change f (Pi.single 0 1) = e₁
    rw [hf]
    simp
  · rw [Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
    change f (Pi.single 1 1) = e₂
    rw [hf]
    simp

end CentralHelpers

/-! ## The central conjunct -/

section Central

attribute [local instance] Nat.fact_prime_two

variable {A : Subring (PowerSeries ℚ_[2])} {nb : ℕ} {hΛ : ∀ l : PowerSeries ℤ_[2], coeLam l ∈ A}
  {ΛG : Type} [CommRing ΛG] {toOuter : ΛG →+* LamTwoGroupRing nb} {Pm : EvenPosModel hΛ ΛG toOuter}

/-- The base-changed model of the normalized model is a quasi-isomorphism (PROVED). -/
theorem EvenPosModel.TwoTermNorm.quasiIso_at {S : Type} [CommRing S] (N : Pm.TwoTermNorm)
    (f : ΛG →+* S) : QuasiIso (modelAt N.D N.g₀ f) := by
  have := N.iso
  exact quasiIso_modelAt N.D N.g₀ f

/-- Evaluation at `t = 0`, into `ℚ₂`. -/
def chiZero : PowerSeries ℤ_[2] →+* ℚ_[2] :=
  (algebraMap ℤ_[2] ℚ_[2]).comp PowerSeries.constantCoeff

/-- The degree-one central classes in `ℚ₂ ⊗ H¹`: `c ↦ 1 ⊗ c`. -/
def centralLat (Q : CochainComplex (ModuleCat.{0} ℤ_[2]) ℤ) :
    LinearMap.ker (twoTermDbar Q) →ₛₗ[algebraMap ℤ_[2] ℚ_[2]] (ℚ_[2] ⊗[ℤ_[2]] Q.homology 1) where
  toFun c := (1 : ℚ_[2]) ⊗ₜ (twoTermHomologyOneEquiv Q).symm c
  map_add' c c' := by rw [map_add, TensorProduct.tmul_add]
  map_smul' r c := by
    rw [map_smul, TensorProduct.tmul_smul, algebraMap_smul]

/-- The central sections: the adjugate sections at a pivot, scaled by the pivot. -/
def EvenPosModel.TwoTermNorm.centralSections (N : Pm.TwoTermNorm) (ρx : ΛG →+* PowerSeries ℤ_[2])
    (e₀ : Fin 2 ⊕ Fin N.n₂ ≃ Fin N.n₁) : Fin N.n₂ → Fin N.n₁ → ℚ_[2] :=
  fun j => (chiZero (N.pivΛ ρx e₀))⁻¹ • fun c => chiZero (adjSections (N.D.map ρx) e₀ j c)

theorem EvenPosModel.TwoTermNorm.centralMat_eq (N : Pm.TwoTermNorm) (σ₀ : ΛG →+* ℤ_[2])
    (ρx : ΛG →+* PowerSeries ℤ_[2])
    (hσ : σ₀ = (PowerSeries.constantCoeff : PowerSeries ℤ_[2] →+* ℤ_[2]).comp ρx) :
    (bcMat (S := ℤ_[2]) σ₀ N.D).map (algebraMap ℤ_[2] ℚ_[2]) = (N.D.map ρx).map chiZero := by
  rw [bcMat_eq, Matrix.map_map, Matrix.map_map, hσ]
  rfl

theorem EvenPosModel.TwoTermNorm.centralSections_spec (N : Pm.TwoTermNorm) (σ₀ : ΛG →+* ℤ_[2])
    (ρx : ΛG →+* PowerSeries ℤ_[2])
    (hσ : σ₀ = (PowerSeries.constantCoeff : PowerSeries ℤ_[2] →+* ℤ_[2]).comp ρx)
    (e₀ : Fin 2 ⊕ Fin N.n₂ ≃ Fin N.n₁) (hm : chiZero (N.pivΛ ρx e₀) ≠ 0) (j : Fin N.n₂) :
    ((bcMat (S := ℤ_[2]) σ₀ N.D).map (algebraMap ℤ_[2] ℚ_[2])).mulVec
      (N.centralSections ρx e₀ j) = Pi.single j 1 := by
  rw [N.centralMat_eq σ₀ ρx hσ]
  exact mulVec_inv_smul_map_adjSections chiZero (N.D.map ρx) e₀ hm j

/-- The central unit map in coordinates (PROVED). -/
theorem EvenPosModel.TwoTermNorm.central_classEquiv_symm (N : Pm.TwoTermNorm)
    (σ₀ : ΛG →+* ℤ_[2]) (c : LinearMap.ker (twoTermDbar Pm.P)) :
    (classEquiv (bcMat (S := ℤ_[2]) σ₀ N.D) (modelAt N.D N.g₀ σ₀) (N.quasiIso_at σ₀)).symm
        (innerUnitH1 ℤ_[2] σ₀ Pm.P c) = ⟨_, comp_mem_ker_unit N.D σ₀ (N.coordΛ c)⟩ := by
  apply (classEquiv (bcMat (S := ℤ_[2]) σ₀ N.D) (modelAt N.D N.g₀ σ₀)
    (N.quasiIso_at σ₀)).injective
  rw [LinearEquiv.apply_symm_apply]
  have h := bcUnitH1_twoTermH1ClassMap (S := ℤ_[2]) N.D N.g₀ σ₀ (N.coordΛ c)
  rw [N.classMap_coordΛ c] at h
  exact h

/-- **The central determinant of `a, b`** (PROVED): against the central sections,
`det[a₀, b₀ | s₀] = m(0)^{−n₂} · num(0)`. -/
theorem EvenPosModel.TwoTermNorm.central_detK (N : Pm.TwoTermNorm) (σ₀ : ΛG →+* ℤ_[2])
    (ρx : ΛG →+* PowerSeries ℤ_[2])
    (hσ : σ₀ = (PowerSeries.constantCoeff : PowerSeries ℤ_[2] →+* ℤ_[2]).comp ρx)
    (e₀ : Fin 2 ⊕ Fin N.n₂ ≃ Fin N.n₁) :
    detK (bcMat (S := ℤ_[2]) σ₀ N.D) (modelAt N.D N.g₀ σ₀) (N.quasiIso_at σ₀) N.e
        (N.centralSections ρx e₀) (innerUnitH1 ℤ_[2] σ₀ Pm.P Pm.aΛ)
        (innerUnitH1 ℤ_[2] σ₀ Pm.P Pm.bΛ) =
      ((chiZero (N.pivΛ ρx e₀))⁻¹) ^ N.n₂ * chiZero (N.numΛ ρx e₀) := by
  rw [detK_eq]
  have hcols : (fun (k : Fin 2) (r : Fin N.n₁) => algebraMap ℤ_[2] ℚ_[2]
      (((![(classEquiv (bcMat (S := ℤ_[2]) σ₀ N.D) (modelAt N.D N.g₀ σ₀)
          (N.quasiIso_at σ₀)).symm (innerUnitH1 ℤ_[2] σ₀ Pm.P Pm.aΛ),
        (classEquiv (bcMat (S := ℤ_[2]) σ₀ N.D) (modelAt N.D N.g₀ σ₀)
          (N.quasiIso_at σ₀)).symm (innerUnitH1 ℤ_[2] σ₀ Pm.P Pm.bΛ)] k :
          LinearMap.ker (bcMat (S := ℤ_[2]) σ₀ N.D).mulVecLin) : Fin N.n₁ → ℤ_[2]) r)) =
      fun k r => chiZero (ρx (((![N.coordΛ Pm.aΛ, N.coordΛ Pm.bΛ] k :
        LinearMap.ker N.D.mulVecLin) : Fin N.n₁ → ΛG) r)) := by
    funext k r
    fin_cases k
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      rw [N.central_classEquiv_symm σ₀ Pm.aΛ, hσ]
      rfl
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [N.central_classEquiv_symm σ₀ Pm.bΛ, hσ]
      rfl
  rw [hcols]
  exact det_colsMatrix_adj chiZero N.e _ (N.D.map ρx) e₀

/-- **`D ⊗ ℚ₂` is surjective at the central point** (PROVED): `H²(P ⊗_{σ₀} ℤ₂)` has finite length. -/
theorem EvenPosModel.TwoTermNorm.central_surjective (N : Pm.TwoTermNorm) (σ₀ : ΛG →+* ℤ_[2])
    (ρx : ΛG →+* PowerSeries ℤ_[2])
    (hσ : σ₀ = (PowerSeries.constantCoeff : PowerSeries ℤ_[2] →+* ℤ_[2]).comp ρx) (lH2 : ℕ)
    (hlen : Module.length ℤ_[2] ((baseChangeComplex (S := ℤ_[2]) σ₀ Pm.P).homology 2) = lH2) :
    Function.Surjective ((N.D.map ρx).map chiZero).mulVecLin := by
  rw [← N.centralMat_eq σ₀ ρx hσ]
  apply surjective_map_of_length_lt_top
  obtain ⟨eH⟩ := nonempty_coker_equiv_H2 (bcMat (S := ℤ_[2]) σ₀ N.D) (modelAt N.D N.g₀ σ₀)
    ((quasiIso_iff _).mp (N.quasiIso_at σ₀) 2)
  rw [eH.length_eq, ← (twoTermHomologyTwoEquiv _).length_eq, hlen]
  exact ENat.natCast_lt_top lH2

/-- **A central pivot** (PROVED): an ordering whose pivot minor has nonzero constant term. -/
theorem EvenPosModel.TwoTermNorm.central_pivot (N : Pm.TwoTermNorm) (σ₀ : ΛG →+* ℤ_[2])
    (ρx : ΛG →+* PowerSeries ℤ_[2])
    (hσ : σ₀ = (PowerSeries.constantCoeff : PowerSeries ℤ_[2] →+* ℤ_[2]).comp ρx) (lH2 : ℕ)
    (hlen : Module.length ℤ_[2] ((baseChangeComplex (S := ℤ_[2]) σ₀ Pm.P).homology 2) = lH2) :
    ∃ e₀ : Fin 2 ⊕ Fin N.n₂ ≃ Fin N.n₁, chiZero (N.pivΛ ρx e₀) ≠ 0 := by
  have hn : N.n₁ = 2 + N.n₂ := by
    have h := Fintype.card_congr N.e
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at h
    exact h.symm
  obtain ⟨e₀, he₀⟩ := exists_pivot_of_surjective ((N.D.map ρx).map chiZero) hn
    (N.central_surjective σ₀ ρx hσ lH2 hlen)
  exact ⟨e₀, by rw [EvenPosModel.TwoTermNorm.pivΛ, ← pivotBlock_map]; exact he₀⟩

/-- **The central conjunct from the normalized two-term model** (PROVED). At the central
specialization `σ₀ = (t ↦ 0) ∘ ρ_x`, with `P₀ = H¹(P ⊗ ℤ₂)` and `H2₀ = H²(P ⊗ ℤ₂)` (so `eP` and
`eH2` are identities), `a₀, b₀` the images of `aΛ, bΛ`, `p₀ = 0` and `ℓ H²(P ⊗ ℤ₂) = lH2`:
`θ₀` is the normalized determinant element over `ℚ₂`, `hKM` is the determinant/length identity
over the DVR `ℤ₂`, and `hwedge` is the central specialization of (E.4), through the adjugate
sections at a central pivot, which are defined over `Λ[1/m]` and specialize both to `Frac A` and
to `ℚ₂`. -/
theorem EvenPosModel.TwoTermNorm.centralAt (N : Pm.TwoTermNorm) (cE : ℕ) (x : Fin nb → ZMod 2)
    (σ₀ : ΛG →+* ℤ_[2]) (ρx : ΛG →+* PowerSeries ℤ_[2])
    (hσ : σ₀ = (PowerSeries.constantCoeff : PowerSeries ℤ_[2] →+* ℤ_[2]).comp ρx)
    (hρ : (baseChangeHom A hΛ x).comp toOuter = (lamToFrac A hΛ).comp ρx) (lH2 : ℕ)
    (hlen : Module.length ℤ_[2] ((baseChangeComplex (S := ℤ_[2]) σ₀ Pm.P).homology 2) = lH2) :
    Nonempty ((Pm.native cE).toCommon.CentralAt x σ₀
      ((baseChangeComplex (S := ℤ_[2]) σ₀ Pm.P).homology 1)
      ((baseChangeComplex (S := ℤ_[2]) σ₀ Pm.P).homology 2)
      ((twoTermHomologyOneEquiv _).symm (innerUnitH1 ℤ_[2] σ₀ Pm.P Pm.aΛ))
      ((twoTermHomologyOneEquiv _).symm (innerUnitH1 ℤ_[2] σ₀ Pm.P Pm.bΛ)) 0 lH2) := by
  obtain ⟨e₀, hm⟩ := N.central_pivot σ₀ ρx hσ lH2 hlen
  have hg := N.quasiIso_at σ₀
  have hs₀ := N.centralSections_spec σ₀ ρx hσ e₀ hm
  obtain ⟨b₀⟩ := nonempty_basis_ker (bcMat (S := ℤ_[2]) σ₀ N.D) N.e (N.centralSections ρx e₀) hs₀
  let hb₀ := b₀.map (classEquiv (bcMat (S := ℤ_[2]) σ₀ N.D) (modelAt N.D N.g₀ σ₀) hg)
  let tE := twoTermHomologyOneEquiv (baseChangeComplex (S := ℤ_[2]) σ₀ Pm.P)
  let lat := centralLat (baseChangeComplex (S := ℤ_[2]) σ₀ Pm.P)
  have hlat : ∀ v, lat (tE v) = (1 : ℚ_[2]) ⊗ₜ v := fun v => by
    change (1 : ℚ_[2]) ⊗ₜ tE.symm (tE v) = _
    rw [LinearEquiv.symm_apply_apply]
  have hdet0 := detK_ne_zero (bcMat (S := ℤ_[2]) σ₀ N.D) (modelAt N.D N.g₀ σ₀) hg N.e
    (N.centralSections ρx e₀) hs₀ hb₀
  refine ⟨{
    eP := LinearEquiv.refl _ _
    eH2 := LinearEquiv.refl _ _
    θ₀ := θnorm (bcMat (S := ℤ_[2]) σ₀ N.D) (modelAt N.D N.g₀ σ₀) hg N.e
      (N.centralSections ρx e₀) lat hb₀
    θ₀_ne := ?_
    hKM := ?_
    hwedge := ?_ }⟩
  · -- `θ₀ ≠ 0`
    let bP := hb₀.map tE.symm
    let bV := Algebra.TensorProduct.basis ℚ_[2] bP
    have hv : ![lat (hb₀ 0), lat (hb₀ 1)] = ⇑bV := by
      funext k
      fin_cases k
      · change (1 : ℚ_[2]) ⊗ₜ tE.symm (hb₀ 0) = bV 0
        rw [Algebra.TensorProduct.basis_apply]
        rfl
      · change (1 : ℚ_[2]) ⊗ₜ tE.symm (hb₀ 1) = bV 1
        rw [Algebra.TensorProduct.basis_apply]
        rfl
    have hsp : Submodule.span ℚ_[2] (Set.range ![lat (hb₀ 0), lat (hb₀ 1)]) = ⊤ := by
      rw [hv]
      exact bV.span_eq
    have hι := wedge_ne_zero_of_span bV.equivFun _ _ hsp
    exact smul_ne_zero (inv_ne_zero hdet0) hι
  · -- `hKM`
    intro e₁ e₂ hgen
    have htf : ∀ v : (baseChangeComplex (S := ℤ_[2]) σ₀ Pm.P).homology 1,
        v ∈ Submodule.torsion ℤ_[2] _ → v = 0 := by
      intro v hv
      obtain ⟨⟨r, hr⟩, hrv⟩ := (Submodule.mem_torsion_iff v).mp hv
      let f := tE.trans (classEquiv (bcMat (S := ℤ_[2]) σ₀ N.D) (modelAt N.D N.g₀ σ₀) hg).symm
      have h1 : f v ∈ Submodule.torsion ℤ_[2] (LinearMap.ker (bcMat (S := ℤ_[2]) σ₀ N.D).mulVecLin) :=
        (Submodule.mem_torsion_iff _).mpr ⟨⟨r, hr⟩, by
          change r • f v = 0
          rw [← map_smul]
          exact (congrArg f hrv).trans (map_zero f)⟩
      rw [torsion_ker_eq_bot, Submodule.mem_bot] at h1
      exact f.injective (h1.trans (map_zero f).symm)
    have hsp : ∀ v : (baseChangeComplex (S := ℤ_[2]) σ₀ Pm.P).homology 1,
        ∃ c₁ c₂ : ℤ_[2], v = c₁ • e₁ + c₂ • e₂ := by
      intro v
      obtain ⟨c₁, c₂, hc⟩ := hgen v
      exact ⟨c₁, c₂, sub_eq_zero.mp (htf _ hc)⟩
    obtain ⟨hbP, h0, h1⟩ := exists_basis_of_span_pair (hb₀.map tE.symm) e₁ e₂ hsp
    let hb := hbP.map tE
    obtain ⟨ϖ, w, n, hϖ, hlenZ, hθ⟩ := θnorm_modelFree (bcMat (S := ℤ_[2]) σ₀ N.D)
      (modelAt N.D N.g₀ σ₀) hg N.e (N.centralSections ρx e₀) lat hs₀ hb₀ hb
    have hn : n = lH2 := by
      have h := (twoTermHomologyTwoEquiv (baseChangeComplex (S := ℤ_[2]) σ₀ Pm.P)).length_eq
      rw [hlen, hlenZ] at h
      exact_mod_cast h.symm
    refine ⟨algebraMap ℤ_[2] ℚ_[2] (w * ϖ ^ n), ?_, ?_, ?_⟩
    · exact (map_ne_zero_iff _ (IsFractionRing.injective ℤ_[2] ℚ_[2])).mpr
        (mul_ne_zero w.ne_zero (pow_ne_zero _ hϖ.ne_zero))
    · refine hθ.trans (congrArg _ (congrArg _ ?_))
      funext k
      fin_cases k
      · change lat (tE (hbP 0)) = _
        rw [hlat, h0]
        rfl
      · change lat (tE (hbP 1)) = _
        rw [hlat, h1]
        rfl
    · have hv := padic_valuation_unit_mul_pow hϖ w n
      change (((w * ϖ ^ n : ℤ_[2]) : ℚ_[2])).valuation = _
      rw [hv, hn]
      simp
  · -- `hwedge`
    have hι := ιMulti_lat_eq_detK_smul (bcMat (S := ℤ_[2]) σ₀ N.D) (modelAt N.D N.g₀ σ₀) hg N.e
      (N.centralSections ρx e₀) lat hs₀ hb₀ (innerUnitH1 ℤ_[2] σ₀ Pm.P Pm.aΛ)
      (innerUnitH1 ℤ_[2] σ₀ Pm.P Pm.bΛ)
    have hdet := N.central_detK σ₀ ρx hσ e₀
    have hm0 : PowerSeries.constantCoeff (N.pivΛ ρx e₀) ≠ 0 := fun h0 => hm (by
      change algebraMap ℤ_[2] ℚ_[2] (PowerSeries.constantCoeff (N.pivΛ ρx e₀)) = 0
      rw [h0, map_zero])
    have hcoeff := N.constantCoeff_ux cE x ρx hρ e₀ hm0
    have hscal : PowerSeries.coeff 0 ((Pm.wedge cE).ux x) = ((2 : ℚ_[2]) ^ cE)⁻¹ *
        detK (bcMat (S := ℤ_[2]) σ₀ N.D) (modelAt N.D N.g₀ σ₀) hg N.e (N.centralSections ρx e₀)
          (innerUnitH1 ℤ_[2] σ₀ Pm.P Pm.aΛ) (innerUnitH1 ℤ_[2] σ₀ Pm.P Pm.bΛ) := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hcoeff, hdet, inv_pow, mul_assoc]
      rfl
    exact (congrArg (fun t => ((2 : ℚ_[2]) ^ cE)⁻¹ • t) hι).trans
      ((smul_smul _ _ _).trans (congrArg (fun c => c • _) hscal.symm))

end Central

/-! ## The concrete central conjunct for `Λ[G] = LamGroupRing` -/

section CentralConcrete

attribute [local instance] Nat.fact_prime_two

/-- **The central conjunct for `Λ[G] = LamGroupRing nb`** (PROVED): both factorizations through
character evaluation `χ_x : Λ[G] → Λ` are proved (`centralSpec_eq`,
`baseChangeHom_comp_lamGroupToOuter`); the only input is the finite length `lH2` of
`H²(P ⊗_{σ₀} ℤ₂)`. -/
theorem EvenPosModel.TwoTermNorm.centralAt_lamGroup {A : Subring (PowerSeries ℚ_[2])} {nb : ℕ}
    {hΛ : ∀ l : PowerSeries ℤ_[2], coeLam l ∈ A}
    {Pm : EvenPosModel hΛ (LamGroupRing nb) (lamGroupToOuter nb)} (N : Pm.TwoTermNorm) (cE : ℕ)
    (x : Fin nb → ZMod 2) (lH2 : ℕ)
    (hlen : Module.length ℤ_[2]
      ((baseChangeComplex (S := ℤ_[2]) (centralSpec x) Pm.P).homology 2) = lH2) :
    Nonempty ((Pm.native cE).toCommon.CentralAt x (centralSpec x)
      ((baseChangeComplex (S := ℤ_[2]) (centralSpec x) Pm.P).homology 1)
      ((baseChangeComplex (S := ℤ_[2]) (centralSpec x) Pm.P).homology 2)
      ((twoTermHomologyOneEquiv _).symm (innerUnitH1 ℤ_[2] (centralSpec x) Pm.P Pm.aΛ))
      ((twoTermHomologyOneEquiv _).symm (innerUnitH1 ℤ_[2] (centralSpec x) Pm.P Pm.bΛ)) 0 lH2) :=
  N.centralAt cE x (centralSpec x) (charEvalB (PowerSeries ℤ_[2]) x).toRingHom (centralSpec_eq x)
    (baseChangeHom_comp_lamGroupToOuter A hΛ x) lH2 hlen

end CentralConcrete

end ZInQ.Manuscript.RC.Even.AppE

end
