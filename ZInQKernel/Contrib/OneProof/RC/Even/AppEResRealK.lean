import ZInQKernel.Contrib.OneProof.RC.Even.AppEResRealC

/-!
# E7, the real places: the Kummer class at `c_q` is the sign, and real surjectivity

For a unit `a` of `𝓞 K_n`, its Kummer class `δ⁰(a) ∈ H¹(H_n, 𝔽₂)` is represented by the cocycle
`α(σ) = [σ √a ≠ √a]` (`kummerCocycle`, via `explicitDelta0_apply`). At the real conjugation
`c_q = g c g⁻¹` (`g = q.out`), with `γ = g⁻¹ √a` and `ι γ² = ι(g⁻¹ a)` real:
`c_q √a = √a` exactly when `ι(g⁻¹ a) > 0` (`conj_sqrt_iff`): a complex number whose square is a
positive (negative) real is real (purely imaginary). So the restriction of `δ⁰(a)` to `⟨c_q⟩` is
the sign of `a` at the real place `ι ∘ q.out⁻¹` (`h1C_res_kummer`).

With the unit-signature lemma (`exists_unit_sign_quot`) this gives **degree-one real
surjectivity** (`real_surj_H1`): every `ε : G_S ⧸ H_n → 𝔽₂` is the vector of restrictions of some
class. Its **cup square** gives **degree-two real surjectivity** (`real_surj_H2`, `h2C_res_sqZ2`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.E7

open ZInQ.Contrib.GaloisPT IntermediateField NumberField IsDedekindDomain TauCeti.ContCohomology

attribute [local instance] numberField_KE7 algZS msAction msTop discreteTopology_MS trivZ2
  continuousSMul_MS continuousSMul_trivZ2 GS_t2Space

set_option synthInstance.maxHeartbeats 400000

/-- A complex number whose square is a positive real is real. -/
theorem conj_eq_self_of_sq_pos {z : ℂ} {r : ℝ} (hz : z ^ 2 = r) (hr : 0 < r) :
    (starRingEnd ℂ) z = z := by
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at hre him
  have hxy : z.re * z.im = 0 := by linarith
  rcases mul_eq_zero.1 hxy with h | h
  · nlinarith [sq_nonneg z.im]
  · exact Complex.conj_eq_iff_im.2 h

/-- A complex number whose square is a negative real is purely imaginary. -/
theorem conj_eq_neg_of_sq_neg {z : ℂ} {r : ℝ} (hz : z ^ 2 = r) (hr : r < 0) :
    (starRingEnd ℂ) z = -z := by
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at hre him
  have hxy : z.re * z.im = 0 := by linarith
  rcases mul_eq_zero.1 hxy with h | h
  · apply Complex.ext
    · simp [h]
    · simp
  · nlinarith [sq_nonneg z.re]

section Conj

variable {S : Finset ℕ} (h2 : 2 ∈ S) (n : ℕ)

theorem cE7_sq (q : GS S ⧸ HE7 h2 n) : cE7 h2 n q ^ 2 = 1 := by
  apply Subtype.ext
  change (q.out * conjE7 S * q.out⁻¹) ^ 2 = 1
  rw [sq, show q.out * conjE7 S * q.out⁻¹ * (q.out * conjE7 S * q.out⁻¹) =
    q.out * (conjE7 S * conjE7 S) * q.out⁻¹ by group, conjE7_mul_self, mul_one, mul_inv_cancel]

theorem cE7_ne_one (q : GS S ⧸ HE7 h2 n) : cE7 h2 n q ≠ 1 := by
  intro h
  have h' : q.out * conjE7 S * q.out⁻¹ = 1 := congrArg Subtype.val h
  have : conjE7 S = 1 := by
    have := congrArg (fun x => q.out⁻¹ * x * q.out) h'
    simpa [mul_assoc] using this
  exact locMapR_conj_ne_one S h2 this

/-- **`c_q √a = √a` exactly when `ι(q.out⁻¹ a) > 0`.** -/
theorem conj_sqrt_iff (g : GS S) {β : KS S} {y : KS S} (hy : y ∈ KE7 h2 n) (hβ : β ^ 2 = y)
    (hy0 : y ≠ 0) :
    (g * conjE7 S * g⁻¹) β = β ↔ 0 < (iotaE7 S (g⁻¹ y)).re := by
  set γ := g⁻¹ β with hγ
  have hγ2 : γ ^ 2 = g⁻¹ y := by rw [hγ, ← map_pow, hβ]
  have hreal : ((iotaE7 S (g⁻¹ y)).re : ℂ) = iotaE7 S (g⁻¹ y) :=
    Complex.conj_eq_iff_re.1 (iotaE7_real h2 (map_mem_KE7 h2 g⁻¹ hy))
  have hz : (iotaE7 S γ) ^ 2 = ((iotaE7 S (g⁻¹ y)).re : ℂ) := by rw [hreal, ← map_pow, hγ2]
  have hne : (iotaE7 S (g⁻¹ y)).re ≠ 0 := by
    intro h0
    rw [h0, Complex.ofReal_zero] at hreal
    have : g⁻¹ y = 0 := iotaE7_injective S (by rw [← hreal, map_zero])
    exact hy0 ((map_eq_zero_iff _ g⁻¹.injective).1 this)
  have hβ0 : β ≠ 0 := by
    rintro rfl
    exact hy0 (by rw [← hβ, zero_pow two_ne_zero])
  have happ : (g * conjE7 S * g⁻¹) β = g (conjE7 S γ) := rfl
  constructor
  · intro h
    by_contra hle
    have hneg : (iotaE7 S (g⁻¹ y)).re < 0 := lt_of_le_of_ne (not_lt.1 hle) hne
    have hc : conjE7 S γ = -γ := iotaE7_injective S (by
      rw [iotaE7_conjE7, map_neg]
      exact conj_eq_neg_of_sq_neg hz hneg)
    rw [happ, hc, map_neg, hγ, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at h
    have h2' : (2 : KS S) * β = 0 := by linear_combination -h
    exact hβ0 ((mul_eq_zero.1 h2').resolve_left two_ne_zero)
  · intro hpos
    have hc : conjE7 S γ = γ := iotaE7_injective S (by
      rw [iotaE7_conjE7]
      exact conj_eq_self_of_sq_pos hz hpos)
    rw [happ, hc, hγ, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

end Conj

section Kummer

variable {S : Finset ℕ} (h2 : 2 ∈ S) (n : ℕ) (hL1 : NSW834 S)

/-- The invariant unit of `𝒪_S` attached to a unit of `𝓞 K_n`. -/
def unitH0 (a : (𝓞 (KE7 h2 n))ˣ) : H0 (HE7 h2 n) (MS S) :=
  (H0Equiv h2 n).symm (Additive.ofMul (unitsToSUnit (KE7 h2 n) (SnE7 h2 n) a))

theorem coe_unitH0 (a : (𝓞 (KE7 h2 n))ˣ) :
    ((((unitH0 h2 n a : MS S).toMul : (OS S)ˣ) : OS S) : KS S) =
      (((a : 𝓞 (KE7 h2 n)) : KE7 h2 n) : KS S) := rfl

/-- A square root `b` of the invariant unit attached to `a` (NSW (8.3.4)). -/
def sqrtMS (a : (𝓞 (KE7 h2 n))ˣ) : MS S :=
  Additive.ofMul (hL1 ((unitH0 h2 n a : MS S).toMul)).choose

theorem sqMS_sqrtMS (a : (𝓞 (KE7 h2 n))ˣ) :
    sqMS S (sqrtMS h2 n hL1 a) = (unitH0 h2 n a : MS S) := by
  rw [sqMS_apply, sqrtMS, ← ofMul_pow, (hL1 _).choose_spec]
  rfl

theorem coe_sqrtMS_sq (a : (𝓞 (KE7 h2 n))ˣ) :
    ((((sqrtMS h2 n hL1 a).toMul : (OS S)ˣ) : OS S) : KS S) ^ 2 =
      (((a : 𝓞 (KE7 h2 n)) : KE7 h2 n) : KS S) := by
  rw [← coe_unitH0 h2 n a, ← sqMS_sqrtMS h2 n hL1 a, sqMS_apply, ← SubmonoidClass.coe_pow,
    ← Units.val_pow_eq_pow_val]
  rfl

/-- **The Kummer cocycle** `α(σ) = [σ √a ≠ √a]`. -/
def kummerCocycle (a : (𝓞 (KE7 h2 n))ˣ) : HE7 h2 n → ZMod 2 := by
  classical
  exact fun g => if g • sqrtMS h2 n hL1 a = sqrtMS h2 n hL1 a then 0 else 1

theorem inclMu_kummerCocycle (a : (𝓞 (KE7 h2 n))ˣ) (g : HE7 h2 n) :
    inclMu S (kummerCocycle h2 n hL1 a g) = g • sqrtMS h2 n hL1 a - sqrtMS h2 n hL1 a := by
  classical
  unfold kummerCocycle
  split_ifs with h
  · rw [h, sub_self, map_zero]
  · have hk : sqMS S (g • sqrtMS h2 n hL1 a - sqrtMS h2 n hL1 a) = 0 := by
      rw [map_sub, sqMS_apply, sqMS_apply, two_nsmul, two_nsmul, ← smul_add, ← two_nsmul,
        ← sqMS_apply, sqMS_sqrtMS]
      have hfix := (unitH0 h2 n a).2 g
      rw [hfix, sub_self]
    obtain ⟨k, hk'⟩ := (sqMS_eq_zero_iff S _).1 hk
    rcases zmod_two_cases k with rfl | rfl
    · rw [map_zero] at hk'
      exact absurd (sub_eq_zero.1 hk'.symm) h
    · exact hk'

/-- **`δ⁰(a)` is the class of the Kummer cocycle.** -/
theorem kummerCocycle_mem_Z1 (a : (𝓞 (KE7 h2 n))ˣ) :
    kummerCocycle h2 n hL1 a ∈ Z1 (HE7 h2 n) (ZMod 2) :=
  mem_Z1_of_injective_comp_eq_d0 (inclMu_injective S)
    (fun (g : HE7 h2 n) (k : ZMod 2) => (smul_inclMu S (g : GS S) k).symm)
    (inclMu_kummerCocycle h2 n hL1 a)

theorem delta0_unitH0 (a : (𝓞 (KE7 h2 n))ˣ) :
    (kummerSES h2 n hL1).explicitDelta0 (unitH0 h2 n a) =
      H1pi (HE7 h2 n) (ZMod 2) ⟨_, kummerCocycle_mem_Z1 h2 n hL1 a⟩ :=
  (kummerSES h2 n hL1).explicitDelta0_apply _ (sqMS_sqrtMS h2 n hL1 a)
    (inclMu_kummerCocycle h2 n hL1 a)

/-- **The restriction of `δ⁰(a)` to `⟨c_q⟩` is the sign of `a` at `ι ∘ q.out⁻¹`.** -/
theorem kummerCocycle_cE7 (a : (𝓞 (KE7 h2 n))ˣ) (q : GS S ⧸ HE7 h2 n) :
    kummerCocycle h2 n hL1 a (cE7 h2 n q) =
      if (iotaE7 S (q.out⁻¹ (((a : 𝓞 (KE7 h2 n)) : KE7 h2 n) : KS S))).re < 0 then 1 else 0 := by
  classical
  have ha0 : (((a : 𝓞 (KE7 h2 n)) : KE7 h2 n) : KS S) ≠ 0 := by
    intro h0
    have h1 : ((a : 𝓞 (KE7 h2 n)) : KE7 h2 n) = 0 := Subtype.ext h0
    have hu := (Units.map (algebraMap (𝓞 (KE7 h2 n)) (KE7 h2 n)).toMonoidHom a).ne_zero
    exact hu h1
  have hiff := conj_sqrt_iff h2 n q.out (y := (((a : 𝓞 (KE7 h2 n)) : KE7 h2 n) : KS S))
    ((a : 𝓞 (KE7 h2 n)) : KE7 h2 n).2 (coe_sqrtMS_sq h2 n hL1 a) ha0
  have hsmul : (cE7 h2 n q • sqrtMS h2 n hL1 a = sqrtMS h2 n hL1 a) ↔
      (q.out * conjE7 S * q.out⁻¹)
        ((((sqrtMS h2 n hL1 a).toMul : (OS S)ˣ) : OS S) : KS S) =
        ((((sqrtMS h2 n hL1 a).toMul : (OS S)ˣ) : OS S) : KS S) := by
    constructor
    · intro h
      exact congrArg (fun z : MS S => (((z.toMul : (OS S)ˣ) : OS S) : KS S)) h
    · intro h
      apply Additive.toMul.injective
      apply Units.ext
      apply Subtype.ext
      exact h
  unfold kummerCocycle
  by_cases hpos : 0 < (iotaE7 S (q.out⁻¹ (((a : 𝓞 (KE7 h2 n)) : KE7 h2 n) : KS S))).re
  · rw [ite_eq_left (hsmul.2 (hiff.2 hpos)), ite_eq_right (not_lt.2 hpos.le)]
  · rw [ite_eq_right (fun h => hpos (hiff.1 (hsmul.1 h)))]
    have hne : (iotaE7 S (q.out⁻¹ (((a : 𝓞 (KE7 h2 n)) : KE7 h2 n) : KS S))).re ≠ 0 := by
      intro h0
      have hreal := Complex.conj_eq_iff_re.1 (iotaE7_real h2 (map_mem_KE7 h2 q.out⁻¹
        ((a : 𝓞 (KE7 h2 n)) : KE7 h2 n).2))
      rw [h0, Complex.ofReal_zero] at hreal
      have : q.out⁻¹ (((a : 𝓞 (KE7 h2 n)) : KE7 h2 n) : KS S) = 0 :=
        iotaE7_injective S (by rw [← hreal, map_zero])
      exact ha0 ((map_eq_zero_iff _ q.out⁻¹.injective).1 this)
    rw [ite_eq_left (lt_of_le_of_ne (not_lt.1 hpos) hne)]

include hL1 in
/-- **Degree-one real surjectivity** (explicit model): for every `ε : G_S ⧸ H_n → 𝔽₂` there is
`x ∈ H¹(H_n, 𝔽₂)` whose restriction to `⟨c_q⟩` is `ε q` for every `q`. -/
theorem real_surj_H1 (ε : GS S ⧸ HE7 h2 n → ZMod 2) :
    ∃ χ : Z1 (HE7 h2 n) (ZMod 2), ∀ q : GS S ⧸ HE7 h2 n,
      h1C (cE7_sq h2 n q) (cE7_ne_one h2 n q)
        (explicitRes1 (HE7 h2 n) (ZMod 2) (Subgroup.zpowers (cE7 h2 n q))
          (χ : H1 (HE7 h2 n) (ZMod 2))) = ε q := by
  obtain ⟨a, ha⟩ := exists_unit_sign_quot h2 n ε
  refine ⟨⟨_, kummerCocycle_mem_Z1 h2 n hL1 a⟩, fun q => ?_⟩
  rw [h1C_res]
  change kummerCocycle h2 n hL1 a (cE7 h2 n q) = ε q
  rw [kummerCocycle_cE7, ha q]

include hL1 in
/-- **Degree-two real surjectivity** (explicit model), by the cup square. -/
theorem real_surj_H2 (ε : GS S ⧸ HE7 h2 n → ZMod 2) :
    ∃ y : H2 (HE7 h2 n) (ZMod 2), ∀ q : GS S ⧸ HE7 h2 n,
      h2C (cE7_sq h2 n q) (cE7_ne_one h2 n q)
        (explicitRes2 (HE7 h2 n) (ZMod 2) (Subgroup.zpowers (cE7 h2 n q)) y) = ε q := by
  obtain ⟨χ, hχ⟩ := real_surj_H1 h2 n hL1 ε
  refine ⟨(sqZ2 χ : H2 (HE7 h2 n) (ZMod 2)), fun q => ?_⟩
  rw [h2C_apply, h2C_res_sqZ2, ← hχ q, h1C_res]

end Kummer

end ZInQ.Manuscript.RC.Even.E7
