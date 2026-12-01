import Mathlib
import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Ternary.Characteristic

/-!
# Ternary diagonal theta series with a periodic weight

Fix positive integers `c₁, c₂, c₃`, a modulus `M ≥ 1`, and a weight `F : (ℤ/M)³ → ℂ`. For the
positive diagonal ternary form `Q(x) = c₁ x₁² + c₂ x₂² + c₃ x₃²` put

  `Θ_F(τ) = ∑_{x ∈ ℤ³} F(x mod M) e(Q(x) τ)`.

* **(a) Theta with characteristics** (`hasSum_thetaT`): the series converges absolutely on `ℍ` and
  equals the finite combination
  `∑_{ρ ∈ (ℤ/M)³} F(ρ) ϑ_{c₁,M,ρ₁}(τ) ϑ_{c₂,M,ρ₂}(τ) ϑ_{c₃,M,ρ₃}(τ)` (`thetaT`) of products of
  three unary theta series with characteristics, each an exponential times a `jacobiTheta₂` value.
  It is holomorphic on `ℍ` (`mdifferentiable_thetaT`).
* **(b) The transformation law** (`thetaT_transform`): for `γ = [a b; C d] ∈ Γ₀(4 c₁ c₂ c₃ M²)`
  with `d > 0`,
  `Θ_F(γτ) = (c₁/d)(c₂/d)(c₃/d) j(γ, τ)³ Θ_{F(d ·)}(τ)`.
  Each factor obeys `thC_transform`; the characteristic `ρ` becomes `a ρ`, and the substitution
  `ρ ↦ d ρ` (`a d ≡ 1 mod M`) moves the scaling onto the weight.
-/

noncomputable section

open Complex
open scoped MatrixGroups UpperHalfPlane Manifold

namespace ZInQ.Contrib.OneProof.Ms3HalfWeight.Ternary

open ZInQ.Contrib.OneProof.Ms3HalfWeight
open ZInQ.Contrib.OneProof.Ms7Mx.R2

variable {M : ℕ} [NeZero M]

/-- The finite combination of products of unary theta series with characteristics. -/
def thetaT (c₁ c₂ c₃ : ℕ) (F : ZMod M × ZMod M × ZMod M → ℂ) (τ : ℂ) : ℂ :=
  ∑ ρ : ZMod M × ZMod M × ZMod M,
    F ρ * (thZ c₁ M ρ.1 τ * (thZ c₂ M ρ.2.1 τ * thZ c₃ M ρ.2.2 τ))

/-- The restriction of `n ↦ e(c n² τ)` to one residue class modulo `M`. -/
def resTerm (c : ℕ) (ρ : ZMod M) (τ : ℂ) (n : ℤ) : ℂ :=
  if ((n : ZMod M) = ρ) then eC (c * n ^ 2 * τ) else 0

theorem hasSum_resTerm {c : ℕ} (hc : 0 < c) (ρ : ZMod M) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (resTerm c ρ τ) (thZ c M ρ τ) := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  set g : ℤ → ℤ := fun m => M * m + (ρ.val : ℤ) with hg
  have hinj : Function.Injective g := by
    intro m₁ m₂ h
    simp only [hg] at h
    have : (M : ℤ) * m₁ = M * m₂ := by linarith
    exact mul_left_cancel₀ (by exact_mod_cast hM.ne') this
  have hcomp : resTerm c ρ τ ∘ g = fun m : ℤ => eC (c * (M * m + (ρ.val : ℤ)) ^ 2 * τ) := by
    funext m
    have hc' : (((M * m + (ρ.val : ℤ) : ℤ)) : ZMod M) = ρ := by push_cast; simp
    simp only [Function.comp_apply, resTerm, hg, hc', ↓reduceIte]
    push_cast; ring_nf
  rw [← hinj.hasSum_iff, hcomp]
  · unfold thZ
    exact hasSum_thC hc hM _ hτ
  · intro x hx
    simp only [resTerm]
    rw [ite_eq_right_iff]
    intro hxr
    refine absurd ?_ hx
    refine ⟨(x - ρ.val) / M, ?_⟩
    simp only [hg]
    have hmod : (M : ℤ) ∣ x - ρ.val := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hxr, ZMod.natCast_zmod_val, sub_self]
    rw [Int.mul_ediv_cancel' hmod]
    ring

theorem summable_norm_eC {c : ℕ} (hc : 0 < c) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable (fun n : ℤ => ‖eC (c * n ^ 2 * τ)‖) := by
  have him : 0 < (2 * ((c : ℂ) * τ)).im := by
    rw [show (2 * ((c : ℂ) * τ)) = ((2 * c : ℝ) : ℂ) * τ by push_cast; ring,
      Complex.im_ofReal_mul]
    positivity
  have h := (summable_jacobiTheta₂_term_iff 0 (2 * ((c : ℂ) * τ))).2 him
  rw [← summable_norm_iff] at h
  convert h using 2 with n
  unfold eC jacobiTheta₂_term
  congr 2
  ring

omit [NeZero M] in
theorem summable_norm_resTerm {c : ℕ} (hc : 0 < c) (ρ : ZMod M) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable (fun n : ℤ => ‖resTerm c ρ τ n‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (summable_norm_eC hc hτ)
  unfold resTerm
  split_ifs <;> simp

/-- **(a) The ternary series with characteristics**: the lattice series converges absolutely to
the finite combination `thetaT`. -/
theorem hasSum_thetaT {c₁ c₂ c₃ : ℕ} (h₁ : 0 < c₁) (h₂ : 0 < c₂) (h₃ : 0 < c₃)
    (F : ZMod M × ZMod M × ZMod M → ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun x : ℤ × ℤ × ℤ =>
        F ((x.1 : ZMod M), (x.2.1 : ZMod M), (x.2.2 : ZMod M)) *
          eC ((c₁ * x.1 ^ 2 + c₂ * x.2.1 ^ 2 + c₃ * x.2.2 ^ 2 : ℂ) * τ))
      (thetaT c₁ c₂ c₃ F τ) := by
  have hρ : ∀ ρ : ZMod M × ZMod M × ZMod M, HasSum (fun x : ℤ × ℤ × ℤ =>
      resTerm c₁ ρ.1 τ x.1 * (resTerm c₂ ρ.2.1 τ x.2.1 * resTerm c₃ ρ.2.2 τ x.2.2))
      (thZ c₁ M ρ.1 τ * (thZ c₂ M ρ.2.1 τ * thZ c₃ M ρ.2.2 τ)) := by
    intro ρ
    have h23 : HasSum (fun q : ℤ × ℤ => resTerm c₂ ρ.2.1 τ q.1 * resTerm c₃ ρ.2.2 τ q.2)
        (thZ c₂ M ρ.2.1 τ * thZ c₃ M ρ.2.2 τ) :=
      (hasSum_resTerm h₂ _ hτ).mul (hasSum_resTerm h₃ _ hτ)
        (summable_mul_of_summable_norm (summable_norm_resTerm h₂ _ hτ)
          (summable_norm_resTerm h₃ _ hτ))
    have hn23 : Summable (fun q : ℤ × ℤ =>
        ‖resTerm c₂ ρ.2.1 τ q.1 * resTerm c₃ ρ.2.2 τ q.2‖) :=
      (summable_norm_resTerm h₂ _ hτ).mul_norm (summable_norm_resTerm h₃ _ hτ)
    have hs : Summable (fun x : ℤ × (ℤ × ℤ) => resTerm c₁ ρ.1 τ x.1 *
        (resTerm c₂ ρ.2.1 τ x.2.1 * resTerm c₃ ρ.2.2 τ x.2.2)) :=
      summable_mul_of_summable_norm (f := resTerm c₁ ρ.1 τ)
        (g := fun q : ℤ × ℤ => resTerm c₂ ρ.2.1 τ q.1 * resTerm c₃ ρ.2.2 τ q.2)
        (summable_norm_resTerm h₁ _ hτ) hn23
    exact HasSum.mul (f := resTerm c₁ ρ.1 τ)
      (g := fun q : ℤ × ℤ => resTerm c₂ ρ.2.1 τ q.1 * resTerm c₃ ρ.2.2 τ q.2)
      (hasSum_resTerm h₁ _ hτ) h23 hs
  have hsum := hasSum_sum (s := Finset.univ) (fun ρ _ => (hρ ρ).mul_left (F ρ))
  unfold thetaT
  convert hsum using 1
  funext x
  rw [Finset.sum_eq_single ((x.1 : ZMod M), (x.2.1 : ZMod M), (x.2.2 : ZMod M))]
  · simp only [resTerm, ↓reduceIte]
    rw [show ((c₁ * x.1 ^ 2 + c₂ * x.2.1 ^ 2 + c₃ * x.2.2 ^ 2 : ℂ) * τ) =
      c₁ * (x.1 : ℂ) ^ 2 * τ + (c₂ * (x.2.1 : ℂ) ^ 2 * τ + c₃ * (x.2.2 : ℂ) ^ 2 * τ) by ring,
      eC_add, eC_add]
  · intro ρ _ hne
    simp only [resTerm]
    by_cases e1 : ((x.1 : ZMod M) = ρ.1)
    · by_cases e2 : ((x.2.1 : ZMod M) = ρ.2.1)
      · by_cases e3 : ((x.2.2 : ZMod M) = ρ.2.2)
        · exact absurd (by rw [e1, e2, e3]) hne
        · simp [e3]
      · simp [e2]
    · simp [e1]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ## Holomorphy -/

theorem differentiableAt_thC (c M' : ℕ) (r : ℤ) {τ : ℂ} (hc : 0 < c) (hM : 0 < M')
    (hτ : 0 < τ.im) : DifferentiableAt ℂ (thC c M' r) τ := by
  have him : 0 < (2 * ((c : ℂ) * M' ^ 2 * τ)).im := by
    rw [show (2 * ((c : ℂ) * M' ^ 2 * τ)) = ((2 * c * M' ^ 2 : ℝ) : ℂ) * τ by push_cast; ring,
      Complex.im_ofReal_mul]
    positivity
  have hJ := (hasFDerivAt_jacobiTheta₂ (2 * ((c : ℂ) * M' * r * τ)) him).differentiableAt
  have hlin : DifferentiableAt ℂ (fun t : ℂ =>
      ((2 * ((c : ℂ) * M' * r * t)), (2 * ((c : ℂ) * M' ^ 2 * t)))) τ := by fun_prop
  have hcomp := hJ.comp τ hlin
  unfold thC thJ eC
  exact (by fun_prop : DifferentiableAt ℂ (fun t : ℂ => cexp (2 * Real.pi * I * (c * r ^ 2 * t)))
    τ).mul hcomp

/-- **Holomorphy of `Θ_F` on `ℍ`.** -/
theorem mdifferentiable_thetaT {c₁ c₂ c₃ : ℕ} (h₁ : 0 < c₁) (h₂ : 0 < c₂) (h₃ : 0 < c₃)
    (F : ZMod M × ZMod M × ZMod M → ℂ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ : ℍ => thetaT c₁ c₂ c₃ F τ) := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro τ hτ
  have hτ' : 0 < τ.im := hτ
  have hd : DifferentiableAt ℂ (thetaT c₁ c₂ c₃ F) τ := by
    unfold thetaT thZ
    apply DifferentiableAt.fun_sum
    intro ρ _
    exact (differentiableAt_const _).mul ((differentiableAt_thC _ _ _ h₁ hM hτ').mul
      ((differentiableAt_thC _ _ _ h₂ hM hτ').mul (differentiableAt_thC _ _ _ h₃ hM hτ')))
  exact hd.differentiableWithinAt.congr
    (fun t ht => by simp [Function.comp, UpperHalfPlane.ofComplex_apply_of_im_pos ht])
    (by simp [Function.comp, UpperHalfPlane.ofComplex_apply_of_im_pos hτ])

/-! ## (b) The transformation law -/

theorem mem_Gamma0_of_dvd {N N' : ℕ} (h : N' ∣ N) {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 N) : γ ∈ CongruenceSubgroup.Gamma0 N' := by
  rw [CongruenceSubgroup.Gamma0_mem] at hγ ⊢
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hγ ⊢
  exact dvd_trans (by exact_mod_cast h) hγ

theorem thZ_transform {c : ℕ} (hc : 0 < c) (γ : SL(2, ℤ))
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 (4 * c * M ^ 2)) (hd : 0 < γ 1 1) (ρ : ZMod M)
    (τ : ℍ) :
    thZ c M ρ (γ • τ : ℍ) =
      (jacobiSym c (γ 1 1).toNat : ℂ) * jTheta γ τ * thZ c M ((γ 0 0 : ZMod M) * ρ) τ := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  unfold thZ
  rw [thC_transform hc hM γ hγ hd, thC_eq_thZ hc _ τ.im_pos]
  unfold thZ
  push_cast
  rw [ZMod.natCast_zmod_val]

omit [NeZero M] in
/-- `a d ≡ 1 mod M` for `γ ∈ Γ₀(M')` with `M ∣ M'`. -/
theorem ad_eq_one {N : ℕ} (h : M ∣ N) {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 N) :
    (γ 0 0 : ZMod M) * (γ 1 1 : ZMod M) = 1 := by
  have h0 : ((γ 1 0 : ℤ) : ZMod M) = 0 := by
    have := CongruenceSubgroup.Gamma0_mem.1 (mem_Gamma0_of_dvd h hγ)
    exact this
  have hdet := congrArg (fun t : ℤ => (t : ZMod M)) (det_entries γ)
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_one, h0, mul_zero, sub_zero] at hdet
  exact hdet

/-- **(b) The transformation law of `Θ_F`** on `Γ₀(4 c₁ c₂ c₃ M²)`. -/
theorem thetaT_transform {c₁ c₂ c₃ : ℕ} (h₁ : 0 < c₁)
    (h₂ : 0 < c₂) (h₃ : 0 < c₃) (F : ZMod M × ZMod M × ZMod M → ℂ) (γ : SL(2, ℤ))
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 (4 * (c₁ * c₂ * c₃) * M ^ 2)) (hd : 0 < γ 1 1)
    (τ : ℍ) :
    thetaT c₁ c₂ c₃ F (γ • τ : ℍ) =
      ((jacobiSym c₁ (γ 1 1).toNat * jacobiSym c₂ (γ 1 1).toNat *
        jacobiSym c₃ (γ 1 1).toNat : ℤ) : ℂ) * jTheta γ τ ^ 3 *
      thetaT c₁ c₂ c₃ (fun ρ => F ((γ 1 1 : ZMod M) * ρ.1, (γ 1 1 : ZMod M) * ρ.2.1,
        (γ 1 1 : ZMod M) * ρ.2.2)) τ := by
  have hg : ∀ {c : ℕ}, c ∣ c₁ * c₂ * c₃ → γ ∈ CongruenceSubgroup.Gamma0 (4 * c * M ^ 2) :=
    fun hc => mem_Gamma0_of_dvd (Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_left 4 hc) _) hγ
  have hg₁ := hg (c := c₁) ⟨c₂ * c₃, by ring⟩
  have hg₂ := hg (c := c₂) ⟨c₁ * c₃, by ring⟩
  have hg₃ := hg (c := c₃) ⟨c₁ * c₂, by ring⟩
  have had := ad_eq_one (M := M) (N := 4 * (c₁ * c₂ * c₃) * M ^ 2)
    ⟨4 * (c₁ * c₂ * c₃) * M, by ring⟩ hγ
  set a : ZMod M := (γ 0 0 : ZMod M) with ha
  set d : ZMod M := (γ 1 1 : ZMod M) with hdd
  unfold thetaT
  simp only [thZ_transform h₁ γ hg₁ hd, thZ_transform h₂ γ hg₂ hd,
    thZ_transform h₃ γ hg₃ hd]
  rw [Finset.mul_sum]
  let e : ZMod M × ZMod M × ZMod M ≃ ZMod M × ZMod M × ZMod M :=
    { toFun := fun ρ => (d * ρ.1, d * ρ.2.1, d * ρ.2.2)
      invFun := fun ρ => (a * ρ.1, a * ρ.2.1, a * ρ.2.2)
      left_inv := fun ρ => by
        simp only [← mul_assoc, had, one_mul]
      right_inv := fun ρ => by
        simp only [← mul_assoc, mul_comm d a, had, one_mul] }
  have key : ∀ x : ZMod M, ((γ 0 0 : ℤ) : ZMod M) * (d * x) = x := by
    intro x; rw [← mul_assoc, ← ha, had, one_mul]
  refine (Fintype.sum_equiv e _ _ (fun σ => ?_)).symm
  simp only [e, Equiv.coe_fn_mk, key]
  push_cast
  ring

end ZInQ.Contrib.OneProof.Ms3HalfWeight.Ternary
