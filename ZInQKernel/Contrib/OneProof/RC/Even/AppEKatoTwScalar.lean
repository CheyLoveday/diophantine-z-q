import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoTwistShared

/-!
# Theorem 5.3, Lane RC11-even, App E: the scalar of the twisted specialization

The twisted specialization (13.7.1) at level `m` is a vector of `ℚ̄₂ ⊗ (S(f) ⊗ ℚ(ζ_m))`, the
`χK`-weighted sum `Σ_b ιF(χK b) σ_b(exp*_f(z))` of the shared twist link (tex 7211–7212). This
file defines its scalar: the coordinate on `f₀ ⊗ τ₀`, for a fixed embedding `τ₀ : ℚ(ζ_m) → ℚ̄₂`
(`katoTau0`; another embedding changes the scalar by a root of unity). Under `S(f) = ℚ f₀`
(Kato 6.3, 9.4: `S(f)` is the line of the newform; taken as the hypotheses `finrank ℚ S(f) = 1`,
`f₀ ≠ 0`), the shared link `katoTwistLinkOf` then holds at the scalar. All PROVED:

* `katoEqZero_of_forall_cycSigma`: the embeddings `τ₀ ∘ σ_b` separate `Ω ⊗ ℚ(ζ_m)` (power basis
  of `ℚ(ζ_m)` and root counting);
* `katoTwSum_isotypic`, `katoTwSum_lTensor_cycSigma`: the `χK`-sum is `χK`-isotypic, and turns
  `σ_g` into the scalar `χK(g)⁻¹`;
* `katoTwScalarF_eq_zero_imp`, `katoTwScalarF_link`: the scalar is faithful on the sum, and
  `v · (f₀ ⊗ g) = Σ_b ιF(χK b) σ_b(w)` for some `g`;
* `katoTwScalar` (through `ℚ₂ ⊗ X → ℚ̄₂ ⊗ X`), `katoTwScalar_cycSigma`, `katoTwScalar_smul`:
  equivariance and `ℚ₂`-semilinearity;
* `katoTwistLinkOf_twScalar`, `katoTwSum_eq_zero_of_twScalar`: the shared link at the scalar of
  the node's `exp*`, in both directions.
-/

open Polynomial TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.ExpStar

section Cyc

variable (m : ℕ) [NeZero m]

theorem katoCycZeta_spec : IsPrimitiveRoot (cycZeta m) m := by
  have _inst : NeZero ((m : ℕ) : ℚ) := ⟨by exact_mod_cast NeZero.ne m⟩
  have _inst2 : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) :=
    CyclotomicField.isCyclotomicExtension m ℚ
  exact IsCyclotomicExtension.zeta_spec m ℚ (CyclotomicField m ℚ)

theorem katoCycSigma_zeta (b : (ZMod m)ˣ) : cycSigma m b (cycZeta m) = cycZeta m ^ ((b : ZMod m).val) := by
  have _inst : NeZero ((m : ℕ) : ℚ) := ⟨by exact_mod_cast NeZero.ne m⟩
  have _inst2 : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) :=
    CyclotomicField.isCyclotomicExtension m ℚ
  show (IsCyclotomicExtension.autEquivPow (CyclotomicField m ℚ)
      (cyclotomic.irreducible_rat (Nat.pos_of_ne_zero (NeZero.ne m)))).symm b
      (IsCyclotomicExtension.zeta m ℚ (CyclotomicField m ℚ)) =
    IsCyclotomicExtension.zeta m ℚ (CyclotomicField m ℚ) ^ ((b : ZMod m).val)
  rw [IsCyclotomicExtension.autEquivPow_symm_apply]
  exact PowerBasis.equivOfMinpoly_gen _ _ _

theorem katoCycSigma_mul (b c : (ZMod m)ˣ) (x : CyclotomicField m ℚ) : cycSigma m (b * c) x = cycSigma m b (cycSigma m c x) := by
  unfold cycSigma
  rw [map_mul, AlgEquiv.mul_apply]

/-- The embeddings `τ₀ ∘ σ_b` separate `Ω ⊗ ℚ(ζ_m)`. -/
theorem katoEqZero_of_forall_cycSigma {Ω : Type} [Field Ω] [Algebra ℚ Ω]
    (τ₀ : CyclotomicField m ℚ →ₐ[ℚ] Ω) (y : Ω ⊗[ℚ] CyclotomicField m ℚ)
    (hy : ∀ b : (ZMod m)ˣ,
      LinearMap.liftBaseChange Ω (τ₀.comp (cycSigma m b).toAlgHom).toLinearMap y = 0) : y = 0 := by
  have _inst : NeZero ((m : ℕ) : ℚ) := ⟨by exact_mod_cast NeZero.ne m⟩
  have _inst2 : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) :=
    CyclotomicField.isCyclotomicExtension m ℚ
  have hζ := katoCycZeta_spec m
  set pb := hζ.powerBasis ℚ with hpb
  set B := Algebra.TensorProduct.basis Ω pb.basis with hB
  set a := B.repr y with ha
  have hμ : IsPrimitiveRoot (τ₀ (cycZeta m)) m := hζ.map_of_injective τ₀.toRingHom.injective
  have hL : ∀ b : (ZMod m)ˣ, LinearMap.liftBaseChange Ω (τ₀.comp (cycSigma m b).toAlgHom).toLinearMap y =
      ∑ i : Fin pb.dim, a i * (τ₀ (cycZeta m) ^ ((b : ZMod m).val)) ^ (i : ℕ) := by
    intro b
    conv_lhs => rw [← B.sum_repr y]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hB, Algebra.TensorProduct.basis_apply, LinearMap.liftBaseChange_tmul, one_smul,
      PowerBasis.basis_eq_pow, IsPrimitiveRoot.powerBasis_gen, smul_eq_mul]
    congr 1
    change τ₀ (cycSigma m b (cycZeta m ^ (i : ℕ))) = _
    rw [map_pow, katoCycSigma_zeta, map_pow, map_pow]
  set p : Polynomial Ω := ∑ i : Fin pb.dim, Polynomial.C (a i) * X ^ (i : ℕ) with hp
  have hdim : pb.dim = Fintype.card (ZMod m)ˣ := by
    rw [ZMod.card_units_eq_totient, ← pb.finrank,
      IsCyclotomicExtension.finrank (CyclotomicField m ℚ)
        (cyclotomic.irreducible_rat (Nat.pos_of_ne_zero (NeZero.ne m)))]
  have hp0 : p = 0 := by
    by_contra hne
    apply hne
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p
      (f := fun b : (ZMod m)ˣ => τ₀ (cycZeta m) ^ ((b : ZMod m).val)) ?_ ?_ ?_
    · intro b c hbc
      have h1 := hμ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hbc
      exact Units.ext (ZMod.val_injective m h1)
    · intro b
      rw [← hy b, hL b, hp, Polynomial.eval_finsetSum]
      simp
    · rw [← hdim]
      exact (Polynomial.natDegree_lt_iff_degree_lt hne).mpr (Polynomial.degree_sum_fin_lt _)
  have hai : ∀ i, a i = 0 := by
    intro i
    have h := congrArg (fun q : Polynomial Ω => q.coeff (i : ℕ)) hp0
    simp only [hp, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at h
    rw [← h, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have : (i : ℕ) ≠ (j : ℕ) := fun h' => hji (Fin.ext h'.symm)
      simp [this]
    · simp
  rw [← B.sum_repr y]
  simp [← ha, hai]

end Cyc

section Scalar

variable (Sf : Type) [AddCommGroup Sf] [Module ℚ Sf] (f₀ : Sf) (m : ℕ) [NeZero m]

/-- A coordinate functional at `f₀`. -/
def katoF0Dual : Sf →ₗ[ℚ] ℚ := by
  classical
  exact if h : ∃ φ : Sf →ₗ[ℚ] ℚ, φ f₀ = 1 then Classical.choose h else 0

theorem katoF0Dual_f₀ (hf : f₀ ≠ 0) : katoF0Dual Sf f₀ f₀ = 1 := by
  have h : ∃ φ : Sf →ₗ[ℚ] ℚ, φ f₀ = 1 := by
    have h0 : ¬ ∀ φ : Module.Dual ℚ Sf, φ f₀ = 0 := fun hc =>
      hf ((Module.forall_dual_apply_eq_zero_iff ℚ f₀).mp hc)
    obtain ⟨φ, hφ⟩ := not_forall.mp h0
    exact ⟨(φ f₀)⁻¹ • φ, by rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hφ]⟩
  unfold katoF0Dual
  split_ifs
  exact Classical.choose_spec h

theorem katoF0Dual_smul (hr : Module.finrank ℚ Sf = 1) (hf : f₀ ≠ 0) (s : Sf) :
    (katoF0Dual Sf f₀ s) • f₀ = s := by
  obtain ⟨a, rfl⟩ := (finrank_eq_one_iff_of_nonzero' f₀ hf).mp hr s
  rw [map_smul, katoF0Dual_f₀ Sf f₀ hf, smul_eq_mul, mul_one]

omit [NeZero m] in
theorem katoMk_surjective (hr : Module.finrank ℚ Sf = 1) (hf : f₀ ≠ 0) :
    Function.Surjective (TensorProduct.mk ℚ Sf (CyclotomicField m ℚ) f₀) := by
  rw [← LinearMap.range_eq_top]
  refine eq_top_iff.mpr fun t _ => ?_
  induction t using TensorProduct.inductionOn with
  | tmul s c =>
    rw [← katoF0Dual_smul Sf f₀ hr hf s, ← TensorProduct.smul_tmul']
    exact Submodule.smul_mem _ _ (LinearMap.mem_range.mpr ⟨c, rfl⟩)
  | add x y hx hy => exact Submodule.add_mem _ (hx Submodule.mem_top) (hy Submodule.mem_top)

/-- The left inverse `s ⊗ c ↦ φ(s) c` of `c ↦ f₀ ⊗ c`. -/
def katoF0Retract : Sf ⊗[ℚ] CyclotomicField m ℚ →ₗ[ℚ] CyclotomicField m ℚ :=
  TensorProduct.lift ((LinearMap.lsmul ℚ (CyclotomicField m ℚ)).comp (katoF0Dual Sf f₀))

omit [NeZero m] in
theorem katoF0Retract_mk (hf : f₀ ≠ 0) (c : CyclotomicField m ℚ) :
    katoF0Retract Sf f₀ m (TensorProduct.mk ℚ Sf (CyclotomicField m ℚ) f₀ c) = c := by
  rw [katoF0Retract, TensorProduct.mk_apply, TensorProduct.lift.tmul, LinearMap.comp_apply,
    LinearMap.lsmul_apply, katoF0Dual_f₀ Sf f₀ hf, one_smul]

variable {Ω : Type} [Field Ω] [Algebra ℚ Ω]

theorem katoLTensor_smul {M N : Type} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
    (f : M →ₗ[ℚ] N) (a : Ω) (t : Ω ⊗[ℚ] M) :
    LinearMap.lTensor Ω f (a • t) = a • LinearMap.lTensor Ω f t := by
  have h := (f.baseChange Ω).map_smul a t
  rwa [LinearMap.baseChange_eq_lTensor] at h

omit [NeZero m] in
theorem katoLTensor_mk_injective (hf : f₀ ≠ 0) :
    Function.Injective (LinearMap.lTensor Ω (TensorProduct.mk ℚ Sf (CyclotomicField m ℚ) f₀)) := by
  have hl : (katoF0Retract Sf f₀ m).comp (TensorProduct.mk ℚ Sf (CyclotomicField m ℚ) f₀) =
      LinearMap.id := LinearMap.ext fun c => katoF0Retract_mk Sf f₀ m hf c
  refine Function.LeftInverse.injective (g := LinearMap.lTensor Ω (katoF0Retract Sf f₀ m)) ?_
  intro t
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hl, LinearMap.lTensor_id,
    LinearMap.id_apply]

/-- `s ⊗ c ↦ φ(s) τ₀(c)`. -/
def katoTwCoord (τ₀ : CyclotomicField m ℚ →ₐ[ℚ] Ω) : Sf ⊗[ℚ] CyclotomicField m ℚ →ₗ[ℚ] Ω :=
  TensorProduct.lift ((LinearMap.mul ℚ Ω).compl₁₂ ((Algebra.linearMap ℚ Ω).comp (katoF0Dual Sf f₀))
    τ₀.toLinearMap)

omit [NeZero m] in
theorem katoTwCoord_tmul (τ₀ : CyclotomicField m ℚ →ₐ[ℚ] Ω) (s : Sf) (c : CyclotomicField m ℚ) :
    katoTwCoord Sf f₀ m τ₀ (s ⊗ₜ c) = algebraMap ℚ Ω (katoF0Dual Sf f₀ s) * τ₀ c := by
  rw [katoTwCoord, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
    LinearMap.comp_apply, Algebra.linearMap_apply, AlgHom.toLinearMap_apply]

/-- The `χK`-weighted sum `Σ_b ιF(χK b) σ_b`. -/
def katoTwSum {K : Type} [Field K] (ιF : K →+* Ω) (χK : (ZMod m)ˣ →* Kˣ) :
    Ω ⊗[ℚ] (Sf ⊗[ℚ] CyclotomicField m ℚ) →ₗ[ℚ] Ω ⊗[ℚ] (Sf ⊗[ℚ] CyclotomicField m ℚ) :=
  ∑ b : (ZMod m)ˣ, ιF ((χK b : Kˣ) : K) •
    LinearMap.lTensor Ω (LinearMap.lTensor Sf (cycSigma m b).toLinearMap)

theorem katoTwSum_apply {K : Type} [Field K] (ιF : K →+* Ω) (χK : (ZMod m)ˣ →* Kˣ)
    (w : Ω ⊗[ℚ] (Sf ⊗[ℚ] CyclotomicField m ℚ)) :
    katoTwSum Sf m ιF χK w = ∑ b : (ZMod m)ˣ, ιF ((χK b : Kˣ) : K) •
      LinearMap.lTensor Ω (LinearMap.lTensor Sf (cycSigma m b).toLinearMap) w := by
  rw [katoTwSum, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply]

theorem katoLTensor_cycSigma_comp (b c : (ZMod m)ˣ) (w : Ω ⊗[ℚ] (Sf ⊗[ℚ] CyclotomicField m ℚ)) :
    LinearMap.lTensor Ω (LinearMap.lTensor Sf (cycSigma m c).toLinearMap)
      (LinearMap.lTensor Ω (LinearMap.lTensor Sf (cycSigma m b).toLinearMap) w) =
    LinearMap.lTensor Ω (LinearMap.lTensor Sf (cycSigma m (c * b)).toLinearMap) w := by
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp]
  congr 3
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgEquiv.toLinearMap_apply,
    AlgEquiv.toLinearMap_apply, katoCycSigma_mul]

/-- **The `χK`-sum is `χK`-isotypic.** -/
theorem katoTwSum_isotypic {K : Type} [Field K] (ιF : K →+* Ω) (χK : (ZMod m)ˣ →* Kˣ) (c : (ZMod m)ˣ)
    (w : Ω ⊗[ℚ] (Sf ⊗[ℚ] CyclotomicField m ℚ)) :
    LinearMap.lTensor Ω (LinearMap.lTensor Sf (cycSigma m c).toLinearMap) (katoTwSum Sf m ιF χK w) =
      ιF (((χK c)⁻¹ : Kˣ) : K) • katoTwSum Sf m ιF χK w := by
  simp only [katoTwSum_apply, map_sum, Finset.smul_sum, katoLTensor_smul, katoLTensor_cycSigma_comp, smul_smul]
  rw [← Equiv.sum_comp (Equiv.mulLeft c⁻¹)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Equiv.coe_mulLeft, mul_inv_cancel_left, map_mul, map_inv, Units.val_mul, map_mul]

/-- **Equivariance**: `Σ_b χ(b) σ_b σ_g = χ(g)⁻¹ Σ_b χ(b) σ_b`. -/
theorem katoTwSum_lTensor_cycSigma {K : Type} [Field K] (ιF : K →+* Ω) (χK : (ZMod m)ˣ →* Kˣ)
    (g : (ZMod m)ˣ) (w : Ω ⊗[ℚ] (Sf ⊗[ℚ] CyclotomicField m ℚ)) :
    katoTwSum Sf m ιF χK (LinearMap.lTensor Ω (LinearMap.lTensor Sf (cycSigma m g).toLinearMap) w) =
      ιF (((χK g)⁻¹ : Kˣ) : K) • katoTwSum Sf m ιF χK w := by
  simp only [katoTwSum_apply, Finset.smul_sum, katoLTensor_cycSigma_comp, smul_smul]
  rw [← Equiv.sum_comp (Equiv.mulRight g⁻¹)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Equiv.coe_mulRight, inv_mul_cancel_right, map_mul, map_inv, Units.val_mul, map_mul,
    mul_comm]

/-- The scalar of a vector: the `f₀ ⊗ τ₀`-coordinate of its `χK`-sum. -/
def katoTwScalarF {K : Type} [Field K] (τ₀ : CyclotomicField m ℚ →ₐ[ℚ] Ω) (ιF : K →+* Ω)
    (χK : (ZMod m)ˣ →* Kˣ) : Ω ⊗[ℚ] (Sf ⊗[ℚ] CyclotomicField m ℚ) →ₗ[ℚ] Ω :=
  ((katoTwCoord Sf f₀ m τ₀).liftBaseChange Ω).restrictScalars ℚ ∘ₗ katoTwSum Sf m ιF χK

omit [NeZero m] in
theorem katoTwCoord_lTensor_mk (hf : f₀ ≠ 0) (τ₀ : CyclotomicField m ℚ →ₐ[ℚ] Ω)
    (y : Ω ⊗[ℚ] CyclotomicField m ℚ) :
    (katoTwCoord Sf f₀ m τ₀).liftBaseChange Ω
        (LinearMap.lTensor Ω (TensorProduct.mk ℚ Sf (CyclotomicField m ℚ) f₀) y) =
      τ₀.toLinearMap.liftBaseChange Ω y := by
  induction y using TensorProduct.inductionOn with
  | tmul a c =>
    rw [LinearMap.lTensor_tmul, TensorProduct.mk_apply, LinearMap.liftBaseChange_tmul,
      LinearMap.liftBaseChange_tmul, katoTwCoord_tmul, katoF0Dual_f₀ Sf f₀ hf, map_one, one_mul,
      AlgHom.toLinearMap_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

theorem katoLiftBaseChange_comp_cycSigma (τ₀ : CyclotomicField m ℚ →ₐ[ℚ] Ω) (c : (ZMod m)ˣ)
    (y : Ω ⊗[ℚ] CyclotomicField m ℚ) :
    LinearMap.liftBaseChange Ω (τ₀.comp (cycSigma m c).toAlgHom).toLinearMap y =
      τ₀.toLinearMap.liftBaseChange Ω (LinearMap.lTensor Ω (cycSigma m c).toLinearMap y) := by
  induction y using TensorProduct.inductionOn with
  | tmul a x =>
    rw [LinearMap.lTensor_tmul, LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul]
    rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

/-- **The scalar is faithful on the `χK`-sum** (PROVED): if the scalar vanishes, so does the sum. -/
theorem katoTwScalarF_eq_zero_imp (hr : Module.finrank ℚ Sf = 1) (hf : f₀ ≠ 0) {K : Type} [Field K]
    (τ₀ : CyclotomicField m ℚ →ₐ[ℚ] Ω) (ιF : K →+* Ω) (χK : (ZMod m)ˣ →* Kˣ)
    (w : Ω ⊗[ℚ] (Sf ⊗[ℚ] CyclotomicField m ℚ)) (h0 : katoTwScalarF Sf f₀ m τ₀ ιF χK w = 0) :
    katoTwSum Sf m ιF χK w = 0 := by
  obtain ⟨y, hy⟩ := LinearMap.lTensor_surjective Ω (katoMk_surjective Sf f₀ m hr hf)
    (katoTwSum Sf m ιF χK w)
  have hv : katoTwScalarF Sf f₀ m τ₀ ιF χK w = τ₀.toLinearMap.liftBaseChange Ω y := by
    rw [katoTwScalarF, LinearMap.comp_apply, LinearMap.restrictScalars_apply, ← hy,
      katoTwCoord_lTensor_mk Sf f₀ m hf]
  have hiso : ∀ c : (ZMod m)ˣ, LinearMap.lTensor Ω (cycSigma m c).toLinearMap y =
      ιF (((χK c)⁻¹ : Kˣ) : K) • y := by
    intro c
    apply katoLTensor_mk_injective Sf f₀ m hf
    rw [katoLTensor_smul, hy, ← katoTwSum_isotypic Sf m ιF χK c w, ← hy, ← LinearMap.comp_apply,
      ← LinearMap.lTensor_comp, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    have hnat : (TensorProduct.mk ℚ Sf (CyclotomicField m ℚ) f₀).comp (cycSigma m c).toLinearMap =
        (LinearMap.lTensor Sf (cycSigma m c).toLinearMap).comp
          (TensorProduct.mk ℚ Sf (CyclotomicField m ℚ) f₀) :=
      LinearMap.ext fun x => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.mk_apply,
          TensorProduct.mk_apply, LinearMap.lTensor_tmul]
    rw [hnat]
  have hy0 : y = 0 := by
    refine katoEqZero_of_forall_cycSigma m τ₀ y fun c => ?_
    rw [katoLiftBaseChange_comp_cycSigma, hiso c, map_smul, ← hv, h0, smul_zero]
  rw [← hy, hy0, map_zero]

/-- **The twist link holds at the scalar** (PROVED): `v · (f₀ ⊗ g) = Σ_b ιF(χK b) σ_b(w)` with
`v = katoTwScalarF w`, for some `g`. -/
theorem katoTwScalarF_link (hr : Module.finrank ℚ Sf = 1) (hf : f₀ ≠ 0) {K : Type} [Field K]
    (τ₀ : CyclotomicField m ℚ →ₐ[ℚ] Ω) (ιF : K →+* Ω) (χK : (ZMod m)ˣ →* Kˣ)
    (w : Ω ⊗[ℚ] (Sf ⊗[ℚ] CyclotomicField m ℚ)) :
    ∃ g : Ω ⊗[ℚ] CyclotomicField m ℚ,
      katoTwScalarF Sf f₀ m τ₀ ιF χK w •
          LinearMap.lTensor Ω (TensorProduct.mk ℚ Sf (CyclotomicField m ℚ) f₀) g =
        katoTwSum Sf m ιF χK w := by
  by_cases h0 : katoTwScalarF Sf f₀ m τ₀ ιF χK w = 0
  · refine ⟨0, ?_⟩
    rw [map_zero, smul_zero, katoTwScalarF_eq_zero_imp Sf f₀ m hr hf τ₀ ιF χK w h0]
  · obtain ⟨y, hy⟩ := LinearMap.lTensor_surjective Ω (katoMk_surjective Sf f₀ m hr hf)
      (katoTwSum Sf m ιF χK w)
    refine ⟨(katoTwScalarF Sf f₀ m τ₀ ιF χK w)⁻¹ • y, ?_⟩
    rw [katoLTensor_smul, hy, smul_smul, mul_inv_cancel₀ h0, one_smul]

/-- `Σ_b χK(b) σ_b` commutes with the `Ω`-action (PROVED). -/
theorem katoTwSum_smul {K : Type} [Field K] (ιF : K →+* Ω) (χK : (ZMod m)ˣ →* Kˣ) (a : Ω)
    (w : Ω ⊗[ℚ] (Sf ⊗[ℚ] CyclotomicField m ℚ)) :
    katoTwSum Sf m ιF χK (a • w) = a • katoTwSum Sf m ιF χK w := by
  simp only [katoTwSum_apply, katoLTensor_smul, Finset.smul_sum, smul_comm a]

end Scalar

section Node

variable (Sf : Type) [AddCommGroup Sf] [Module ℚ Sf] (f₀ : Sf) (m : ℕ) [NeZero m]

/-- A fixed embedding `τ₀ : ℚ(ζ_m) → ℚ̄₂` (another choice changes the scalar by a root of
unity). -/
def katoTau0 : CyclotomicField m ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[2] := IsAlgClosed.lift

/-- **The scalar of a vector** `V ∈ ℚ₂ ⊗ (S(f) ⊗ ℚ(ζ_m))`: the `f₀ ⊗ τ₀`-coordinate of
`Σ_b ιF(χK b) σ_b(V)` in `ℚ̄₂ ⊗ (S(f) ⊗ ℚ(ζ_m))`. -/
def katoTwScalar {K : Type} [Field K] (ιF : K →+* AlgebraicClosure ℚ_[2]) (χK : (ZMod m)ˣ →* Kˣ) :
    ℚ_[2] ⊗[ℚ] (Sf ⊗[ℚ] CyclotomicField m ℚ) →ₗ[ℚ] AlgebraicClosure ℚ_[2] :=
  katoTwScalarF Sf f₀ m (katoTau0 m) ιF χK ∘ₗ ZD.pushF _

omit [NeZero m] in
/-- `ℚ₂ ⊗ X → ℚ̄₂ ⊗ X` commutes with `id ⊗ σ` (PROVED). -/
theorem katoPushF_lTensor (σ : CyclotomicField m ℚ →ₗ[ℚ] CyclotomicField m ℚ)
    (V : ℚ_[2] ⊗[ℚ] (Sf ⊗[ℚ] CyclotomicField m ℚ)) :
    ZD.pushF _ (LinearMap.lTensor ℚ_[2] (LinearMap.lTensor Sf σ) V) =
      LinearMap.lTensor (AlgebraicClosure ℚ_[2]) (LinearMap.lTensor Sf σ) (ZD.pushF _ V) := by
  unfold ZD.pushF
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
    LinearMap.lTensor_comp_rTensor]

/-- `ℚ₂ ⊗ X → ℚ̄₂ ⊗ X` is `ℚ₂`-semilinear (PROVED). -/
theorem katoPushF_smul (X : Type) [AddCommGroup X] [Module ℚ X] (a : ℚ_[2])
    (V : ℚ_[2] ⊗[ℚ] X) :
    ZD.pushF X (a • V) = algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2]) a • ZD.pushF X V := by
  induction V using TensorProduct.inductionOn with
  | tmul b x =>
    rw [TensorProduct.smul_tmul', ZD.pushF_tmul, ZD.pushF_tmul, TensorProduct.smul_tmul',
      smul_eq_mul, smul_eq_mul, map_mul]
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

/-- **Equivariance of the scalar** (PROVED): `σ_g` becomes `χK(g)⁻¹`. -/
theorem katoTwScalar_cycSigma {K : Type} [Field K] (ιF : K →+* AlgebraicClosure ℚ_[2])
    (χK : (ZMod m)ˣ →* Kˣ) (g : (ZMod m)ˣ) (V : ℚ_[2] ⊗[ℚ] (Sf ⊗[ℚ] CyclotomicField m ℚ)) :
    katoTwScalar Sf f₀ m ιF χK
        (LinearMap.lTensor ℚ_[2] (LinearMap.lTensor Sf (cycSigma m g).toLinearMap) V) =
      ιF (((χK g)⁻¹ : Kˣ) : K) • katoTwScalar Sf f₀ m ιF χK V := by
  simp only [katoTwScalar, katoTwScalarF, LinearMap.comp_apply, LinearMap.restrictScalars_apply]
  rw [katoPushF_lTensor, katoTwSum_lTensor_cycSigma, map_smul]

/-- **`ℚ₂`-semilinearity of the scalar** (PROVED). -/
theorem katoTwScalar_smul {K : Type} [Field K] (ιF : K →+* AlgebraicClosure ℚ_[2])
    (χK : (ZMod m)ˣ →* Kˣ) (a : ℚ_[2]) (V : ℚ_[2] ⊗[ℚ] (Sf ⊗[ℚ] CyclotomicField m ℚ)) :
    katoTwScalar Sf f₀ m ιF χK (a • V) =
      algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2]) a • katoTwScalar Sf f₀ m ιF χK V := by
  simp only [katoTwScalar, katoTwScalarF, LinearMap.comp_apply, LinearMap.restrictScalars_apply]
  rw [katoPushF_smul, katoTwSum_smul, map_smul]

end Node

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M]

/-- **The shared twist link at the scalar of the node's `exp*`** (PROVED from `S(f) = ℚ f₀`):
`katoTwistLinkOf` holds at `v = katoTwScalar (exp*_f(zl))`. -/
theorem katoTwistLinkOf_twScalar (Z : KatoZetaData W M) (m : ℕ) [NeZero m] (zl : Z.H1loc m)
    {K : Type} [Field K] (ιF : K →+* AlgebraicClosure ℚ_[2]) (χK : (ZMod m)ˣ →* Kˣ)
    (hr : Module.finrank ℚ Z.Sf = 1) (hf : Z.f₀ ≠ 0) :
    ∃ g, katoTwistLinkOf Z m zl ιF χK g
      (katoTwScalar Z.Sf Z.f₀ m ιF χK (Z.expStarF m zl)) := by
  obtain ⟨g, hg⟩ := katoTwScalarF_link Z.Sf Z.f₀ m hr hf (katoTau0 m) ιF χK
    (ZD.pushF _ (Z.expStarF m zl))
  refine ⟨g, ?_⟩
  unfold katoTwistLinkOf
  rw [katoTwSum_apply] at hg
  exact hg

/-- **Vanishing of the scalar** (PROVED): at the node's `exp*`, the scalar vanishes only if
Kato's `χK`-sum does. -/
theorem katoTwSum_eq_zero_of_twScalar (Z : KatoZetaData W M) (m : ℕ) [NeZero m] (zl : Z.H1loc m)
    {K : Type} [Field K] (ιF : K →+* AlgebraicClosure ℚ_[2]) (χK : (ZMod m)ˣ →* Kˣ)
    (hr : Module.finrank ℚ Z.Sf = 1) (hf : Z.f₀ ≠ 0)
    (h0 : katoTwScalar Z.Sf Z.f₀ m ιF χK (Z.expStarF m zl) = 0) :
    ∑ b : (ZMod m)ˣ, ιF ((χK b : Kˣ) : K) •
      (LinearMap.lTensor (AlgebraicClosure ℚ_[2])
        (LinearMap.lTensor Z.Sf (cycSigma m b).toLinearMap)) (ZD.pushF _ (Z.expStarF m zl)) = 0 := by
  rw [← katoTwSum_apply]
  exact katoTwScalarF_eq_zero_imp Z.Sf Z.f₀ m hr hf (katoTau0 m) ιF χK _ h0

end ZInQ.Manuscript.RC.Even.AppE
