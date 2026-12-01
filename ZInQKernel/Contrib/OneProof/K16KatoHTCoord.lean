import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoTwScalar
import ZInQKernel.Contrib.OneProof.RC.Even.KatoSignLinkProof
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoDeRhamFacts

/-!
# The twist link at `√h` as a theorem: the coordinate `κ`

For a quadratic character `χ = cycQuadChar D s hs q hs2` (`s² = q`, `σ_b s = χ(b) s`):

* `katoCyc_fixed_rat` (PROVED): an element of `ℚ(ζ_D)` fixed by every `σ_b` is rational
  (Galois correspondence, `fixedField ⊤ = ⊥`).
* `katoQuadProj_mem` (PROVED): `Σ_b χ(b) σ_b x ∈ ℚ · s` for every `x ∈ ℚ(ζ_D)`.
* **`katoQuadLine`** (PROVED, generic in a field `Ω ⊇ ℚ`): a `χ⁻¹`-isotypic `y ∈ Ω ⊗ ℚ(ζ_D)`
  (`σ_c y = χ(c)⁻¹ y` for all `c`) lies on the line `Ω · (1 ⊗ s)`.
* **`katoQuadTwSum_line`** (PROVED): under `S(f) = ℚ f₀`, the `χ`-sum
  `katoTwSum Sf D (algebraMap ℚ Ω) χ w` is `a ⊗ (f₀ ⊗ s)` for some `a ∈ Ω`.
* `katoPushF_twSum` (PROVED): `pushF` (`ℚ₂ → ℚ̄₂` on the scalar factor) commutes with the `χ`-sum.
* `katoF0_ne_of_deRhamFacts2` (PROVED): `f₀ ≠ 0` from `KatoDeRhamFacts2` (`span_ℂ {1 ⊗ f₀} = ⊤`,
  `dim S(f) = 1`).
* **`katoHTCoord Z hDR2 D zl s hs q hs2 : ℚ_[2]`**: the `ℚ₂`-coordinate of Kato's `χ`-sum of
  `exp*_f(zl)` along `f₀ ⊗ s`.
* **`katoHT_of_coord`** (PROVED): `katoTwistLinkOf Z D zl (algebraMap ℚ ℚ̄₂) χ (1 ⊗ s)
  (algebraMap ℚ₂ ℚ̄₂ (katoHTCoord …))`, i.e. lane (d)'s field `hT` with `κ := katoHTCoord …`.
* **`katoHTCoord_unique`** (PROVED): any `κ′` satisfying that link equals `katoHTCoord …`.
-/

open TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Manuscript.RC.Even.AppE ZInQ.Manuscript.RC.Even.ExpStar ZInQ.Contrib.K16KatoModular

section Fixed

variable (D : ℕ) [NeZero D]

/-- **An element of `ℚ(ζ_D)` fixed by every `σ_b` is rational.** -/
theorem katoCyc_fixed_rat (x : CyclotomicField D ℚ) (hx : ∀ b : (ZMod D)ˣ, cycSigma D b x = x) :
    ∃ r : ℚ, algebraMap ℚ (CyclotomicField D ℚ) r = x := by
  have _inst : NeZero ((D : ℕ) : ℚ) := ⟨by exact_mod_cast NeZero.ne D⟩
  have _inst2 : IsCyclotomicExtension {D} ℚ (CyclotomicField D ℚ) :=
    CyclotomicField.isCyclotomicExtension D ℚ
  have _inst3 : IsGalois ℚ (CyclotomicField D ℚ) := IsCyclotomicExtension.isGalois {D} ℚ _
  have _inst4 : FiniteDimensional ℚ (CyclotomicField D ℚ) :=
    IsCyclotomicExtension.finiteDimensional {D} ℚ _
  have hmem : x ∈ IntermediateField.fixedField
      (⊥ : IntermediateField ℚ (CyclotomicField D ℚ)).fixingSubgroup := by
    rw [IntermediateField.fixingSubgroup_bot, IntermediateField.mem_fixedField_iff]
    intro f _
    have hf : cycSigma D (IsCyclotomicExtension.autEquivPow (CyclotomicField D ℚ)
        (Polynomial.cyclotomic.irreducible_rat (Nat.pos_of_ne_zero (NeZero.ne D))) f) = f := by
      show (IsCyclotomicExtension.autEquivPow (CyclotomicField D ℚ)
          (Polynomial.cyclotomic.irreducible_rat (Nat.pos_of_ne_zero (NeZero.ne D)))).symm
          (IsCyclotomicExtension.autEquivPow (CyclotomicField D ℚ)
            (Polynomial.cyclotomic.irreducible_rat (Nat.pos_of_ne_zero (NeZero.ne D))) f) = f
      exact MulEquiv.symm_apply_apply _ _
    rw [← hf]
    exact hx _
  rw [IsGalois.fixedField_fixingSubgroup, IntermediateField.mem_bot] at hmem
  obtain ⟨r, hr⟩ := hmem
  exact ⟨r, hr⟩

end Fixed

section Quad

variable (D : ℕ) [NeZero D] (s : CyclotomicField D ℚ) (hs : s ≠ 0) (q : ℚ)
  (hs2 : s ^ 2 = algebraMap ℚ (CyclotomicField D ℚ) q)

/-- `Σ_b χ(b) σ_b` on `ℚ(ζ_D)`. -/
def katoQuadProj (x : CyclotomicField D ℚ) : CyclotomicField D ℚ :=
  ∑ b : (ZMod D)ˣ, (((cycQuadChar D s hs q hs2 b : ℚˣ) : ℚ) : CyclotomicField D ℚ) * cycSigma D b x

/-- `σ_b s = χ(b) s`. -/
theorem katoQuad_sigma_s (b : (ZMod D)ˣ) :
    cycSigma D b s = (((cycQuadChar D s hs q hs2 b : ℚˣ) : ℚ) : CyclotomicField D ℚ) * s := by
  rw [cycSigma_eq_cycQuadChar_smul hs hs2 b]
  exact Rat.smul_def _ _

/-- `σ_c (Σ_b χ(b) σ_b x) = χ(c)⁻¹ Σ_b χ(b) σ_b x`. -/
theorem katoQuadProj_sigma (c : (ZMod D)ˣ) (x : CyclotomicField D ℚ) :
    cycSigma D c (katoQuadProj D s hs q hs2 x) =
      ((((cycQuadChar D s hs q hs2 c)⁻¹ : ℚˣ) : ℚ) : CyclotomicField D ℚ) * katoQuadProj D s hs q hs2 x := by
  simp only [katoQuadProj, map_sum, map_mul, map_ratCast, Finset.mul_sum, ← mul_assoc, ← Rat.cast_mul]
  simp only [← katoCycSigma_mul]
  rw [← Equiv.sum_comp (Equiv.mulLeft c⁻¹)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Equiv.coe_mulLeft, mul_inv_cancel_left, map_mul, map_inv, Units.val_mul]

/-- **`Σ_b χ(b) σ_b x ∈ ℚ · s`.** -/
theorem katoQuadProj_mem (x : CyclotomicField D ℚ) :
    ∃ r : ℚ, katoQuadProj D s hs q hs2 x = (r : CyclotomicField D ℚ) * s := by
  set A := katoQuadProj D s hs q hs2 x
  have hfix : ∀ c : (ZMod D)ˣ, cycSigma D c (A * s) = A * s := by
    intro c
    rw [map_mul, katoQuadProj_sigma, katoQuad_sigma_s D s hs q hs2 c, mul_mul_mul_comm, ← Rat.cast_mul,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, Rat.cast_one, one_mul]
  obtain ⟨t, ht⟩ := katoCyc_fixed_rat D (A * s) hfix
  rw [eq_ratCast] at ht
  have hss : s * s = (q : CyclotomicField D ℚ) := by rw [← sq, hs2, eq_ratCast]
  have hq : (q : CyclotomicField D ℚ) ≠ 0 := by rw [← hss]; exact mul_ne_zero hs hs
  have h1 : A * (q : CyclotomicField D ℚ) = (t : CyclotomicField D ℚ) * s := by
    rw [← hss, ht]; ring
  refine ⟨t / q, ?_⟩
  rw [Rat.cast_div, div_mul_eq_mul_div, eq_div_iff hq, h1]

/-- `Σ_b χ(b) σ_b` on `Ω ⊗ ℚ(ζ_D)`. -/
def katoQuadProjT (Ω : Type) [Field Ω] [Algebra ℚ Ω] :
    Ω ⊗[ℚ] CyclotomicField D ℚ →ₗ[ℚ] Ω ⊗[ℚ] CyclotomicField D ℚ :=
  ∑ b : (ZMod D)ˣ, ((cycQuadChar D s hs q hs2 b : ℚˣ) : ℚ) • LinearMap.lTensor Ω (cycSigma D b).toLinearMap

theorem katoQuadProjT_apply (Ω : Type) [Field Ω] [Algebra ℚ Ω] (z : Ω ⊗[ℚ] CyclotomicField D ℚ) :
    katoQuadProjT D s hs q hs2 Ω z = ∑ b : (ZMod D)ˣ, ((cycQuadChar D s hs q hs2 b : ℚˣ) : ℚ) •
      LinearMap.lTensor Ω (cycSigma D b).toLinearMap z := by
  rw [katoQuadProjT, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply]

/-- **The image of `Σ_b χ(b) σ_b` on `Ω ⊗ ℚ(ζ_D)` is in the line `Ω · (1 ⊗ s)`.** -/
theorem katoQuadProjT_mem (Ω : Type) [Field Ω] [Algebra ℚ Ω] (z : Ω ⊗[ℚ] CyclotomicField D ℚ) :
    ∃ a : Ω, katoQuadProjT D s hs q hs2 Ω z = a ⊗ₜ s := by
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
    obtain ⟨r, hr⟩ := katoQuadProj_mem D s hs q hs2 x
    refine ⟨r • a, ?_⟩
    rw [katoQuadProjT_apply]
    have hterm : ∀ b : (ZMod D)ˣ, ((cycQuadChar D s hs q hs2 b : ℚˣ) : ℚ) •
        LinearMap.lTensor Ω (cycSigma D b).toLinearMap (a ⊗ₜ x) =
        a ⊗ₜ ((((cycQuadChar D s hs q hs2 b : ℚˣ) : ℚ) : CyclotomicField D ℚ) * cycSigma D b x) := by
      intro b
      rw [LinearMap.lTensor_tmul, AlgEquiv.toLinearMap_apply, ← tmul_smul, Rat.smul_def]
    rw [Finset.sum_congr rfl fun b _ => hterm b, ← tmul_sum]
    change a ⊗ₜ katoQuadProj D s hs q hs2 x = _
    rw [hr, ← Rat.smul_def, ← smul_tmul]
  | add z₁ z₂ h₁ h₂ =>
    obtain ⟨a₁, ha₁⟩ := h₁
    obtain ⟨a₂, ha₂⟩ := h₂
    exact ⟨a₁ + a₂, by rw [map_add, ha₁, ha₂, add_tmul]⟩

/-- **The `χ⁻¹`-isotypic vectors of `Ω ⊗ ℚ(ζ_D)` lie on the line `Ω · (1 ⊗ s)`.** -/
theorem katoQuadLine (Ω : Type) [Field Ω] [Algebra ℚ Ω] (y : Ω ⊗[ℚ] CyclotomicField D ℚ)
    (hy : ∀ c : (ZMod D)ˣ, LinearMap.lTensor Ω (cycSigma D c).toLinearMap y =
      (((cycQuadChar D s hs q hs2 c)⁻¹ : ℚˣ) : ℚ) • y) :
    ∃ a : Ω, y = a ⊗ₜ s := by
  obtain ⟨a, ha⟩ := katoQuadProjT_mem D s hs q hs2 Ω y
  have hP : katoQuadProjT D s hs q hs2 Ω y = (Fintype.card (ZMod D)ˣ : ℚ) • y := by
    rw [katoQuadProjT_apply]
    simp only [hy, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul,
      Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℚ]
  have hc : (Fintype.card (ZMod D)ˣ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨(Fintype.card (ZMod D)ˣ : ℚ)⁻¹ • a, ?_⟩
  rw [← smul_tmul', ← ha, hP, smul_smul, inv_mul_cancel₀ hc, one_smul]

variable (Sf : Type) [AddCommGroup Sf] [Module ℚ Sf] (f₀ : Sf)

/-- **The `χ`-sum lies on the line `Ω · (f₀ ⊗ s)`** (under `S(f) = ℚ f₀`). -/
theorem katoQuadTwSum_line (hr : Module.finrank ℚ Sf = 1) (hf : f₀ ≠ 0) (Ω : Type) [Field Ω] [Algebra ℚ Ω]
    (w : Ω ⊗[ℚ] (Sf ⊗[ℚ] CyclotomicField D ℚ)) :
    ∃ a : Ω, katoTwSum Sf D (algebraMap ℚ Ω) (cycQuadChar D s hs q hs2) w = a ⊗ₜ (f₀ ⊗ₜ s) := by
  obtain ⟨y, hy⟩ := LinearMap.lTensor_surjective Ω (katoMk_surjective Sf f₀ D hr hf)
    (katoTwSum Sf D (algebraMap ℚ Ω) (cycQuadChar D s hs q hs2) w)
  have hiso : ∀ c : (ZMod D)ˣ, LinearMap.lTensor Ω (cycSigma D c).toLinearMap y =
      (((cycQuadChar D s hs q hs2 c)⁻¹ : ℚˣ) : ℚ) • y := by
    intro c
    apply katoLTensor_mk_injective Sf f₀ D hf (Ω := Ω)
    have h1 := katoTwSum_isotypic Sf D (algebraMap ℚ Ω) (cycQuadChar D s hs q hs2) c w
    rw [← hy] at h1
    have hcomm : LinearMap.lTensor Ω (TensorProduct.mk ℚ Sf (CyclotomicField D ℚ) f₀)
        (LinearMap.lTensor Ω (cycSigma D c).toLinearMap y) =
        LinearMap.lTensor Ω (LinearMap.lTensor Sf (cycSigma D c).toLinearMap)
          (LinearMap.lTensor Ω (TensorProduct.mk ℚ Sf (CyclotomicField D ℚ) f₀) y) := by
      rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, ← LinearMap.comp_apply,
        ← LinearMap.lTensor_comp]
      congr 2
    rw [hcomm, h1, map_smul, algebraMap_smul]
  obtain ⟨a, ha⟩ := katoQuadLine D s hs q hs2 Ω y hiso
  refine ⟨a, ?_⟩
  rw [← hy, ha, LinearMap.lTensor_tmul, TensorProduct.mk_apply]

end Quad

section Push

variable (X : Type) [AddCommGroup X] [Module ℚ X]

/-- `pushF ∘ lTensor ℚ₂ φ = lTensor ℚ̄₂ φ ∘ pushF`. -/
theorem katoPushF_lTensor (φ : X →ₗ[ℚ] X) (w : ℚ_[2] ⊗[ℚ] X) :
    ZD.pushF X (LinearMap.lTensor ℚ_[2] φ w) = LinearMap.lTensor (AlgebraicClosure ℚ_[2]) φ (ZD.pushF X w) := by
  change (LinearMap.rTensor X _ ∘ₗ LinearMap.lTensor ℚ_[2] φ) w =
    (LinearMap.lTensor (AlgebraicClosure ℚ_[2]) φ ∘ₗ LinearMap.rTensor X _) w
  rw [LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]

end Push

section Node

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M]

/-- **`f₀ ≠ 0` from `KatoDeRhamFacts2`.** -/
theorem katoF0_ne_of_deRhamFacts2 (Z : KatoZetaData W M) (h : ZD.KatoDeRhamFacts2 Z) : Z.f₀ ≠ 0 := by
  intro h0
  have hspan := h.2.1
  rw [h0, TensorProduct.tmul_zero, Submodule.span_zero_singleton] at hspan
  have hb := Module.finrank_baseChange (R := ℂ) (S := ℚ) (M' := Z.Sf)
  rw [← finrank_top ℂ, ← hspan, finrank_bot, h.1] at hb
  exact zero_ne_one hb

variable (Z : KatoZetaData W M) (hDR2 : ZD.KatoDeRhamFacts2 Z) (D : ℕ) [NeZero D] (zl : Z.H1loc D)
  (s : CyclotomicField D ℚ) (hs : s ≠ 0) (q : ℚ) (hs2 : s ^ 2 = algebraMap ℚ (CyclotomicField D ℚ) q)

/-- `pushF` commutes with the `χ`-sum. -/
theorem katoPushF_twSum (w : ℚ_[2] ⊗[ℚ] (Z.Sf ⊗[ℚ] CyclotomicField D ℚ)) :
    ZD.pushF _ (katoTwSum Z.Sf D (algebraMap ℚ ℚ_[2]) (cycQuadChar D s hs q hs2) w) =
      katoTwSum Z.Sf D (algebraMap ℚ (AlgebraicClosure ℚ_[2])) (cycQuadChar D s hs q hs2) (ZD.pushF _ w) := by
  rw [katoTwSum_apply, katoTwSum_apply, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [algebraMap_smul, algebraMap_smul, map_smul, katoPushF_lTensor]

/-- **The coordinate `κ`**: the `ℚ₂`-coordinate of Kato's `χ`-sum of `exp*_f(zl)` along `f₀ ⊗ s`. -/
def katoHTCoord : ℚ_[2] :=
  Classical.choose (katoQuadTwSum_line D s hs q hs2 Z.Sf Z.f₀ hDR2.1 (katoF0_ne_of_deRhamFacts2 Z hDR2) ℚ_[2]
    (Z.expStarF D zl))

theorem katoHTCoord_spec :
    katoTwSum Z.Sf D (algebraMap ℚ ℚ_[2]) (cycQuadChar D s hs q hs2) (Z.expStarF D zl) =
      katoHTCoord Z hDR2 D zl s hs q hs2 ⊗ₜ (Z.f₀ ⊗ₜ s) :=
  Classical.choose_spec (katoQuadTwSum_line D s hs q hs2 Z.Sf Z.f₀ hDR2.1 (katoF0_ne_of_deRhamFacts2 Z hDR2)
    ℚ_[2] (Z.expStarF D zl))

/-- **Lane (d)'s field `hT` with `κ := katoHTCoord …`, as a theorem.** -/
theorem katoHT_of_coord :
    katoTwistLinkOf Z D zl (algebraMap ℚ (AlgebraicClosure ℚ_[2])) (cycQuadChar D s hs q hs2)
      ((1 : AlgebraicClosure ℚ_[2]) ⊗ₜ[ℚ] s) (algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2])
        (katoHTCoord Z hDR2 D zl s hs q hs2)) := by
  unfold katoTwistLinkOf
  rw [← katoTwSum_apply, ← katoPushF_twSum, katoHTCoord_spec, ZD.pushF_tmul, LinearMap.lTensor_tmul,
    TensorProduct.mk_apply, smul_tmul', smul_eq_mul, mul_one]

omit [NeZero D] in
include hDR2 in
/-- The coordinate functional evaluated at `1 ⊗ (f₀ ⊗ s)`. -/
theorem katoHT_vec_eval :
    LinearMap.liftBaseChange (AlgebraicClosure ℚ_[2]) (katoTwCoord Z.Sf Z.f₀ D (katoTau0 D))
      (LinearMap.lTensor (AlgebraicClosure ℚ_[2]) (TensorProduct.mk ℚ Z.Sf (CyclotomicField D ℚ) Z.f₀)
        ((1 : AlgebraicClosure ℚ_[2]) ⊗ₜ[ℚ] s)) = katoTau0 D s := by
  rw [LinearMap.lTensor_tmul, TensorProduct.mk_apply, LinearMap.liftBaseChange_tmul, one_smul,
    katoTwCoord_tmul, katoF0Dual_f₀ Z.Sf Z.f₀ (katoF0_ne_of_deRhamFacts2 Z hDR2), map_one, one_mul]

/-- **Uniqueness**: any `κ′` satisfying the link equals `katoHTCoord …`. -/
theorem katoHTCoord_unique (κ' : ℚ_[2])
    (h : katoTwistLinkOf Z D zl (algebraMap ℚ (AlgebraicClosure ℚ_[2])) (cycQuadChar D s hs q hs2)
      ((1 : AlgebraicClosure ℚ_[2]) ⊗ₜ[ℚ] s) (algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2]) κ')) :
    κ' = katoHTCoord Z hDR2 D zl s hs q hs2 := by
  have h' := katoHT_of_coord Z hDR2 D zl s hs q hs2
  unfold katoTwistLinkOf at h h'
  rw [← h'] at h
  have hL := congrArg (LinearMap.liftBaseChange (AlgebraicClosure ℚ_[2])
    (katoTwCoord Z.Sf Z.f₀ D (katoTau0 D))) h
  rw [map_smul, map_smul, katoHT_vec_eval Z hDR2 D s, smul_eq_mul, smul_eq_mul] at hL
  have hτ : katoTau0 D s ≠ 0 := fun h0 =>
    hs ((map_eq_zero_iff _ (katoTau0 D).toRingHom.injective).mp h0)
  exact (algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2])).injective (mul_right_cancel₀ hτ hL)

end Node

end ZInQ.Manuscript.RC.KatoSupport
