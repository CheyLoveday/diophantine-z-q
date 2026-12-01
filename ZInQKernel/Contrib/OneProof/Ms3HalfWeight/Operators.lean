import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Jacobi

/-!
# The operators `V_t` and `U_{p²}` on weight `3/2` (manuscript tex 9500–9548)

* `Wt32.V`: "Write the old level as `4A` … For `γ ∈ Γ₀(4Ap)` one has `βγβ⁻¹ = (a, pb; c/p, d)
  ∈ Γ₀(4A)`. The square-root factor in the theta multiplier is unchanged on evaluating the latter
  matrix at `pτ`. The quotient of its arithmetic factor by that of `γ` is `(p/d)`. Cubing the
  multiplier leaves this quadratic factor unchanged. Hence `V_p g` has level `4Ap` and character
  `ψ(p/·)`." Done here for every `t ≥ 1`.
* `Wt32.uSq`: "At this level the normalized sum `U_{p²} h(τ) = p⁻² ∑_{r mod p²} h((τ+r)/p²)`
  preserves the same weight and character": `α_r γ = γ'_r α_{r'}`, `r ↦ r'` a permutation,
  `d' ≡ d mod 4Ap`, `(p²c/d') = (c/d)`, the square-root factor is `(cτ+d)^{1/2}`, and holomorphy
  at the cusps is preserved by the finite rational translates.

PROVED here (no printed leaf is used: only Jacobi-symbol identities).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3HalfWeight

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups Manifold

theorem sl_smul_coe (γ : SL(2, ℤ)) (z : ℍ) :
    ((γ • z : ℍ) : ℂ) = ((γ 0 0 : ℂ) * z + γ 0 1) / ((γ 1 0 : ℂ) * z + γ 1 1) := by
  rw [coe_specialLinearGroup_apply]; simp

theorem sl_det (γ : SL(2, ℤ)) : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  have := γ.2; rwa [Matrix.det_fin_two] at this

theorem autDen_ne_zero (γ : SL(2, ℤ)) (z : ℍ) : autDen γ z ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  simp [autDen] at him hre
  rcases him with h1 | h1
  · rw [h1] at hre; simp at hre
    have := sl_det γ; rw [h1, hre] at this; simp at this
  · exact (ne_of_gt z.im_pos) h1

/-- An element of `SL(2, ℤ)` from its entries. -/
def mkSL (a b c d : ℤ) (h : a * d - b * c = 1) : SL(2, ℤ) :=
  ⟨!![a, b; c, d], by rw [Matrix.det_fin_two_of]; exact h⟩

@[simp] theorem mkSL_00 (a b c d : ℤ) (h) : mkSL a b c d h 0 0 = a := rfl
@[simp] theorem mkSL_01 (a b c d : ℤ) (h) : mkSL a b c d h 0 1 = b := rfl
@[simp] theorem mkSL_10 (a b c d : ℤ) (h) : mkSL a b c d h 1 0 = c := rfl
@[simp] theorem mkSL_11 (a b c d : ℤ) (h) : mkSL a b c d h 1 1 = d := rfl

theorem changeLevel_intCast {n m : ℕ} (hm : n ∣ m) (χ : DirichletCharacter ℂ n) (d : ℤ)
    (hd : IsUnit (d : ZMod m)) :
    DirichletCharacter.changeLevel hm χ (d : ZMod m) = χ (d : ZMod n) := by
  obtain ⟨u, hu⟩ := hd
  rw [← hu, DirichletCharacter.changeLevel_eq_cast_of_dvd, hu, ZMod.cast_intCast hm]

theorem isUnit_d_of_mem {n : ℕ} (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 n) :
    IsUnit ((γ 1 1 : ℤ) : ZMod n) := by
  rw [Gamma0_mem] at hγ
  refine IsUnit.of_mul_eq_one (b := ((γ 0 0 : ℤ) : ZMod n)) ?_
  have := congrArg (fun x : ℤ => (x : ZMod n)) (sl_det γ)
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_one, hγ, mul_zero, sub_zero] at this
  rw [mul_comm]; exact this

theorem jTheta_one (k : ℤ) (z : ℍ) : jTheta (mkSL 1 k 0 1 (by ring)) z = 1 := by
  simp [jTheta, epsInv, autDen, jacobiSym.one_right]

theorem Wt32.periodic {N : ℕ} {ψ : DirichletCharacter ℂ (4 * N)} (f : Wt32 N ψ) (w w' : ℍ) (k : ℤ)
    (h : (w' : ℂ) = w + k) : f.toFun w' = f.toFun w := by
  have hw : w' = mkSL 1 k 0 1 (by ring) • w := by
    ext1; rw [sl_smul_coe, h]; simp
  rw [hw, f.transform _ (by rw [Gamma0_mem]; simp) (by simp), jTheta_one]
  simp


theorem cusp_gen (F : ℍ → ℂ)
    (hF : ∀ γ : SL(2, ℤ), ∃ c A : ℝ, ∀ z : ℍ, A ≤ z.im →
      ‖F (γ • z)‖ ≤ c * ‖autDen γ z‖ ^ ((3 : ℝ) / 2))
    (a b c d : ℤ) (hdet : 0 < a * d - b * c) (φ : ℍ → ℍ)
    (hφ : ∀ z, (φ z : ℂ) = ((a : ℂ) * z + b) / ((c : ℂ) * z + d)) :
    ∃ C A : ℝ, ∀ z : ℍ, A ≤ z.im → ‖F (φ z)‖ ≤ C * ‖(c : ℂ) * z + d‖ ^ ((3 : ℝ) / 2) := by
  set g : ℤ := (Int.gcd a c : ℤ) with hg
  have hg0 : 0 < g := by
    rw [hg]; apply Int.natCast_pos.mpr; apply Int.gcd_pos_iff.mpr
    by_contra hh; push Not at hh; rw [hh.1, hh.2] at hdet; simp at hdet
  have hα : a / g * g = a := Int.ediv_mul_cancel (Int.gcd_dvd_left a c)
  have hβ : c / g * g = c := Int.ediv_mul_cancel (Int.gcd_dvd_right a c)
  set α := a / g
  set β := c / g
  set v := Int.gcdA a c
  set u := -Int.gcdB a c
  have hbez : α * v - u * β = 1 := by
    have h1 := Int.gcd_eq_gcd_ab a c
    rw [← hg] at h1
    apply mul_right_cancel₀ hg0.ne'
    linear_combination v * hα - u * hβ - h1
  set b' := v * b - u * d
  set d' := α * d - β * b
  have hgd : g * d' = a * d - b * c := by
    rw [← hα, ← hβ]; ring
  have hd' : 0 < d' := by
    by_contra hh; push Not at hh
    have : g * d' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hg0.le hh
    linarith
  have hb1 : α * b' + u * d' = b := by linear_combination b * hbez
  have hb2 : β * b' + v * d' = d := by linear_combination d * hbez
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg0
  have hdR : (0 : ℝ) < d' := by exact_mod_cast hd'
  have hdC : (d' : ℂ) ≠ 0 := by exact_mod_cast hd'.ne'
  let w : ℍ → ℍ := fun z => ⟨((g : ℂ) * z + b') / d', by
    have : (((g : ℂ) * z + b') / (d' : ℂ)).im = g * z.im / d' := by simp
    rw [this]; exact div_pos (mul_pos hgR z.im_pos) hdR⟩
  have hwim : ∀ z, (w z).im = g * z.im / d' := fun z => by
    show (((g : ℂ) * z + b') / (d' : ℂ)).im = _
    simp
  have hwc : ∀ z, ((w z : ℍ) : ℂ) = ((g : ℂ) * z + b') / d' := fun z => rfl
  set γ'' := mkSL α u β v hbez
  have hnum : ∀ z, (α : ℂ) * (w z) + u = ((a : ℂ) * z + b) / d' := fun z => by
    rw [hwc]; field_simp
    have e1 : ((α * g : ℤ) : ℂ) = a := by rw [hα]
    have e2 : ((α * b' + u * d' : ℤ) : ℂ) = b := by rw [hb1]
    push_cast at e1 e2
    linear_combination (z : ℂ) * e1 + e2
  have hden : ∀ z, autDen γ'' (w z) = ((c : ℂ) * z + d) / d' := fun z => by
    simp only [autDen, γ'', mkSL_10, mkSL_11]
    rw [hwc]; field_simp
    have e1 : ((β * g : ℤ) : ℂ) = c := by rw [hβ]
    have e2 : ((β * b' + v * d' : ℤ) : ℂ) = d := by rw [hb2]
    push_cast at e1 e2
    linear_combination (z : ℂ) * e1 + e2
  have hφw : ∀ z, φ z = γ'' • w z := fun z => by
    ext1
    rw [hφ, sl_smul_coe]
    have := hden z
    simp only [autDen, γ'', mkSL_10, mkSL_11, mkSL_00, mkSL_01] at this ⊢
    rw [hnum, this, div_div_div_cancel_right₀ hdC]
  obtain ⟨C0, A0, hb⟩ := hF γ''
  refine ⟨C0 / (d' : ℝ) ^ ((3 : ℝ) / 2), A0 * d' / g, fun z hz => ?_⟩
  have hz' : A0 ≤ (w z).im := by
    rw [hwim, le_div_iff₀ hdR]
    rw [div_le_iff₀ hgR] at hz
    linarith
  rw [hφw]
  refine (hb _ hz').trans (le_of_eq ?_)
  rw [hden, norm_div, Real.div_rpow (norm_nonneg _) (norm_nonneg _)]
  have : ‖(d' : ℂ)‖ = d' := by
    rw [Complex.norm_intCast, abs_of_pos hdR]
  rw [this]; ring


theorem mdiff_comp_affine (F : ℍ → ℂ) (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) (φ : ℍ → ℍ)
    (α β : ℂ) (hφ : ∀ z, (φ z : ℂ) = α * z + β) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z => F (φ z)) := by
  rw [mdifferentiable_iff] at *
  have hmaps : Set.MapsTo (fun z : ℂ => α * z + β) {z | 0 < z.im} {z | 0 < z.im} := by
    intro z hz
    have := (φ ⟨z, hz⟩).im_pos
    simp only [Set.mem_ofPred_eq]
    rw [← hφ ⟨z, hz⟩]; exact this
  have hd : DifferentiableOn ℂ ((F ∘ ofComplex) ∘ (fun z : ℂ => α * z + β)) {z | 0 < z.im} :=
    hF.comp (by fun_prop) hmaps
  refine hd.congr ?_
  intro z hz
  have hz' : 0 < (α * z + β).im := hmaps hz
  simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos hz']
  congr 1
  ext1
  rw [hφ]

theorem mem_Gamma0_of_dvd {n m : ℕ} (h : n ∣ m) (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 m) :
    γ ∈ Gamma0 n := by
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at *
  exact (Int.natCast_dvd_natCast.mpr h).trans hγ

variable {N : ℕ} {ψ : DirichletCharacter ℂ (4 * N)}

/-- The zero form (for an even character). -/
def Wt32.zero (hψ : ψ (-1) = 1) : Wt32 N ψ where
  toFun := fun _ => 0
  holo := mdifferentiable_const
  transform := by intros; simp
  cusp := by intro γ; exact ⟨0, 0, fun z _ => by simp⟩
  even := hψ

def Wt32.add (f g : Wt32 N ψ) : Wt32 N ψ where
  toFun := f.toFun + g.toFun
  holo := f.holo.add g.holo
  transform := by
    intro γ hγ hd z
    simp only [Pi.add_apply, f.transform γ hγ hd z, g.transform γ hγ hd z]; ring
  cusp := by
    intro γ
    obtain ⟨c1, A1, h1⟩ := f.cusp γ
    obtain ⟨c2, A2, h2⟩ := g.cusp γ
    refine ⟨c1 + c2, max A1 A2, fun z hz => ?_⟩
    simp only [Pi.add_apply]
    refine (norm_add_le _ _).trans ?_
    have := h1 z (le_of_max_le_left hz)
    have := h2 z (le_of_max_le_right hz)
    linarith
  even := f.even

def Wt32.smul (c : ℂ) (f : Wt32 N ψ) : Wt32 N ψ where
  toFun := c • f.toFun
  holo := f.holo.const_smul c
  transform := by
    intro γ hγ hd z
    simp only [Pi.smul_apply, smul_eq_mul, f.transform γ hγ hd z]; ring
  cusp := by
    intro γ
    obtain ⟨c1, A1, h1⟩ := f.cusp γ
    refine ⟨‖c‖ * c1, A1, fun z hz => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h1 z hz) (norm_nonneg _)
  even := f.even

/-- Raising the level: `Γ₀(4M) ⊆ Γ₀(4N)` for `N ∣ M`. -/
def Wt32.levelRaise {M : ℕ} (h : N ∣ M) (f : Wt32 N ψ) :
    Wt32 M (DirichletCharacter.changeLevel (Nat.mul_dvd_mul_left 4 h) ψ) where
  toFun := f.toFun
  holo := f.holo
  transform := by
    intro γ hγ hd z
    rw [changeLevel_intCast _ _ _ (isUnit_d_of_mem γ hγ)]
    exact f.transform γ (mem_Gamma0_of_dvd (Nat.mul_dvd_mul_left 4 h) γ hγ) hd z
  cusp := f.cusp
  even := by
    have := changeLevel_intCast (Nat.mul_dvd_mul_left 4 h) ψ (-1)
      (by push_cast; exact isUnit_one.neg)
    push_cast at this
    rw [this]; exact f.even


/-- Transport along an equality of characters. -/
def Wt32.ofEq {ψ' : DirichletCharacter ℂ (4 * N)} (h : ψ = ψ') (f : Wt32 N ψ) : Wt32 N ψ' where
  toFun := f.toFun
  holo := f.holo
  transform := by subst h; exact f.transform
  cusp := f.cusp
  even := by subst h; exact f.even

theorem lvl_left (N t : ℕ) : 4 * N ∣ 4 * (N * t) := Nat.mul_dvd_mul_left 4 (dvd_mul_right N t)
theorem lvl_right (N t : ℕ) : 4 * t ∣ 4 * (N * t) := Nat.mul_dvd_mul_left 4 (dvd_mul_left t N)

theorem changeLevel_neg_one {n m : ℕ} (hm : n ∣ m) (χ : DirichletCharacter ℂ n) :
    DirichletCharacter.changeLevel hm χ (-1) = χ (-1) := by
  have := changeLevel_intCast hm χ (-1) (by push_cast; exact isUnit_one.neg)
  push_cast at this
  exact this

@[simp] theorem mulH_coe (t : ℕ) [NeZero t] (z : ℍ) : ((mulH t z : ℍ) : ℂ) = t * z := rfl
@[simp] theorem affH_coe (m : ℕ) [NeZero m] (r : ℤ) (z : ℍ) :
    ((affH m r z : ℍ) : ℂ) = ((z : ℂ) + r) / m := rfl

theorem isCoprime_cd (γ : SL(2, ℤ)) : IsCoprime (γ 1 0) (γ 1 1) :=
  ⟨-γ 0 1, γ 0 0, by linear_combination sl_det γ⟩

/-- **`V_t`: level `4Nt`, character `ψ (t/·)`** (tex 9500–9511). -/
def Wt32.V (t : ℕ) [NeZero t] (f : Wt32 N ψ) :
    Wt32 (N * t) (DirichletCharacter.changeLevel (lvl_left N t) ψ *
      DirichletCharacter.changeLevel (lvl_right N t) (jacChar t)) where
  toFun := vOp t f.toFun
  holo := mdiff_comp_affine f.toFun f.holo (mulH t) t 0 (fun z => by simp)
  transform := by
    intro γ hγ hd z
    show f.toFun (mulH t (γ • z)) = _ * _ * f.toFun (mulH t z)
    have hc := hγ
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hc
    obtain ⟨k, hk⟩ := hc
    set c' : ℤ := 4 * N * k
    have hc' : γ 1 0 = t * c' := by rw [hk]; push_cast; ring
    have hdet : γ 0 0 * γ 1 1 - t * γ 0 1 * c' = 1 := by
      linear_combination sl_det γ + γ 0 1 * hc'
    set γ' := mkSL (γ 0 0) (t * γ 0 1) c' (γ 1 1) hdet
    have hmem : γ' ∈ Gamma0 (4 * N) := by
      rw [Gamma0_mem]; simp only [γ', mkSL_10, c']; push_cast
      rw [show ((4 : ZMod (4 * N)) * N * k) = ((4 * N : ℕ) : ZMod (4 * N)) * k by push_cast; ring,
        ZMod.natCast_self, zero_mul]
    have hcC : ((γ 1 0 : ℤ) : ℂ) = t * c' := by rw [hc']; push_cast; ring
    have hden := autDen_ne_zero γ z
    have hpt : mulH t (γ • z) = γ' • mulH t z := by
      ext1
      rw [mulH_coe, sl_smul_coe, sl_smul_coe, mulH_coe]
      simp only [γ', mkSL_00, mkSL_01, mkSL_10, mkSL_11]
      unfold autDen at hden
      rw [hcC] at hden ⊢
      push_cast
      field_simp
    rw [hpt, f.transform γ' hmem hd (mulH t z)]
    have hdn : ((γ 1 1).toNat : ℤ) = γ 1 1 := Int.toNat_of_nonneg hd.le
    have hcop : IsCoprime (t : ℤ) (γ 1 1) := by
      have := isCoprime_cd γ
      rw [hc'] at this
      exact this.of_mul_left_left
    set J : ℂ := ((jacobiSym t (γ 1 1).toNat : ℤ) : ℂ)
    have hsq : J ^ 2 = 1 := by
      have := jacobiSym.sq_one (a := (t : ℤ)) (b := (γ 1 1).toNat)
        (by rw [hdn]; exact Int.isCoprime_iff_gcd_eq_one.mp hcop)
      simp only [J]; exact_mod_cast this
    have hj : jTheta γ z = J * jTheta γ' (mulH t z) := by
      have ha : autDen γ' (mulH t z) = autDen γ z := by
        simp only [autDen, γ', mkSL_10, mkSL_11, mulH_coe]; rw [hcC]; ring
      unfold jTheta
      rw [ha]
      simp only [γ', mkSL_10, mkSL_11]
      rw [hc', jacobiSym.mul_left]
      simp only [J]; push_cast; ring
    have hχ : (DirichletCharacter.changeLevel (lvl_left N t) ψ *
        DirichletCharacter.changeLevel (lvl_right N t) (jacChar t))
        ((γ 1 1 : ℤ) : ZMod (4 * (N * t)))
        = ψ ((γ 1 1 : ℤ) : ZMod (4 * N)) * J := by
      rw [MulChar.mul_apply, changeLevel_intCast _ _ _ (isUnit_d_of_mem γ hγ),
        changeLevel_intCast _ _ _ (isUnit_d_of_mem γ hγ)]
      congr 1
      apply jacChar_apply t _ hd
      have := isCoprime_cd γ
      rw [hk] at this
      have h4 : IsCoprime ((4 * t : ℕ) : ℤ) (γ 1 1) :=
        this.of_mul_left_left.of_isCoprime_of_dvd_left
          (Int.natCast_dvd_natCast.mpr (lvl_right N t))
      push_cast at h4
      exact h4.symm
    simp only [mkSL_11, γ'] at *
    rw [hχ, hj]
    linear_combination (-(ψ ((γ 1 1 : ℤ) : ZMod (4 * N)) * jTheta γ' (mulH t z) ^ 3 *
      f.toFun (mulH t z)) * (J ^ 2 + 1)) * hsq
  cusp := by
    intro γ
    obtain ⟨C, A, h⟩ := cusp_gen f.toFun f.cusp (t * γ 0 0) (t * γ 0 1) (γ 1 0) (γ 1 1)
      (by have := sl_det γ; have ht : (0 : ℤ) < t := by
            exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne t)
          nlinarith)
      (fun z => mulH t (γ • z))
      (fun z => by
        rw [mulH_coe, sl_smul_coe]; push_cast; ring)
    exact ⟨C, A, h⟩
  even := by
    rw [MulChar.mul_apply, changeLevel_neg_one, changeLevel_neg_one, f.even, jacChar_neg_one,
      one_mul]


theorem odd_toNat_of_coprime (c d : ℤ) (hd : 0 < d) (h2 : 2 ∣ c) (hcop : IsCoprime c d) :
    Odd d.toNat := by
  by_contra h
  rw [Nat.not_odd_iff_even] at h
  have h2d : (2 : ℤ) ∣ d := by
    rw [← Int.toNat_of_nonneg hd.le]; exact_mod_cast (even_iff_two_dvd.mp h)
  have := hcop.isUnit_of_dvd' h2 h2d
  rw [Int.isUnit_iff] at this; omega

theorem jac_aux (c d d' q : ℤ) (hd : 0 < d) (hd' : 0 < d') (hc4 : 4 ∣ c) (hqc : q ∣ c)
    (hcop : IsCoprime c d) (hcop' : IsCoprime c d') (hdd : c ∣ d' - d) :
    jacobiSym (q ^ 2 * c) d'.toNat = jacobiSym c d.toNat := by
  have hdn : ((d.toNat : ℕ) : ℤ) = d := Int.toNat_of_nonneg hd.le
  have hdn' : ((d'.toNat : ℕ) : ℤ) = d' := Int.toNat_of_nonneg hd'.le
  have h2c : (2 : ℤ) ∣ c := (show (2 : ℤ) ∣ 4 by norm_num).trans hc4
  have ho := odd_toNat_of_coprime c d hd h2c hcop
  have ho' := odd_toNat_of_coprime c d' hd' h2c hcop'
  rw [jacobiSym.mul_left, jacobiSym.sq_one' (by
    rw [hdn']; exact Int.isCoprime_iff_gcd_eq_one.mp (hcop'.of_isCoprime_of_dvd_left hqc)), one_mul]
  obtain ⟨c₀, rfl⟩ := hc4
  have h2 : ∀ n : ℤ, 0 < n → IsCoprime (4 * c₀) n →
      jacobiSym (4 * c₀) n.toNat = jacobiSym c₀ n.toNat := by
    intro n hn hcn
    rw [show (4 : ℤ) * c₀ = 2 ^ 2 * c₀ by norm_num, jacobiSym.mul_left, jacobiSym.sq_one' (by
      rw [Int.toNat_of_nonneg hn.le]
      exact Int.isCoprime_iff_gcd_eq_one.mp (hcn.of_isCoprime_of_dvd_left h2c)), one_mul]
  rw [h2 d' hd' hcop', h2 d hd hcop, jacobiSym.mod_right _ ho', jacobiSym.mod_right _ ho]
  congr 1
  apply Int.natCast_inj.mp
  push_cast [Int.natCast_mod, hdn, hdn']
  have : ((4 * c₀.natAbs : ℕ) : ℤ) ∣ d' - d := by
    rw [← Int.natAbs_dvd] at hdd
    rw [show 4 * c₀.natAbs = (4 * c₀).natAbs by rw [Int.natAbs_mul]; rfl]
    exact hdd
  push_cast at this
  exact ((Int.modEq_iff_dvd.mpr this)).symm


theorem uSq_term (p : ℕ) [NeZero p] (hp : p ∣ N) (f : Wt32 N ψ) (γ : SL(2, ℤ))
    (hγ : γ ∈ Gamma0 (4 * N)) (hd : 0 < γ 1 1) (z : ℍ) (r s : ℤ) (hs0 : 0 ≤ s)
    (hcong : (p : ℤ) ^ 2 ∣ (γ 0 0 + r * γ 1 0) * s - (γ 0 1 + r * γ 1 1)) :
    f.toFun (affH (p ^ 2) r (γ • z)) =
      ψ (γ 1 1 : ZMod (4 * N)) * jTheta γ z ^ 3 * f.toFun (affH (p ^ 2) s z) := by
  set a := γ 0 0
  set b := γ 0 1
  set c := γ 1 0
  set d := γ 1 1
  have hdet : a * d - b * c = 1 := sl_det γ
  have hc := hγ
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hc
  have hc0 : ((c : ℤ) : ZMod (4 * N)) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hc
  set m : ℤ := (p : ℤ) ^ 2
  have hm1 : 1 ≤ m := by
    have : (1 : ℤ) ≤ p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
    nlinarith
  set r' : ℤ := s - c * (s + 1) * m
  set d' : ℤ := d - c * r'
  obtain ⟨B, hB⟩ : m ∣ b + r * d - (a + r * c) * r' := by
    have : b + r * d - (a + r * c) * r' =
        -((a + r * c) * s - (b + r * d)) + m * ((a + r * c) * c * (s + 1)) := by ring
    rw [this]; exact (dvd_neg.mpr hcong).add (dvd_mul_right _ _)
  have hdet' : (a + r * c) * d' - B * (m * c) = 1 := by
    linear_combination hdet + c * hB
  set γ' := mkSL (a + r * c) B (m * c) d' hdet'
  have hmem : γ' ∈ Gamma0 (4 * N) := by
    rw [Gamma0_mem]; simp only [γ', mkSL_10]; push_cast; rw [hc0, mul_zero]
  have hcc : 0 ≤ c * (c - 1) := by
    rcases le_or_gt c 0 with h | h
    · nlinarith
    · nlinarith
  have hd' : 0 < d' := by
    have e : d' = d - c * s + c ^ 2 * (s + 1) * m := by simp only [d', r']; ring
    rw [e]
    nlinarith [mul_nonneg hcc hs0, sq_nonneg c,
      mul_nonneg (mul_nonneg (sq_nonneg c) (by linarith : (0:ℤ) ≤ s + 1))
        (by linarith : (0:ℤ) ≤ m - 1)]
  have hpC : ((p ^ 2 : ℕ) : ℂ) = (m : ℂ) := by simp [m]
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hden := autDen_ne_zero γ z
  unfold autDen at hden
  have hBC : (b : ℂ) + r * d - (a + r * c) * r' = m * B := by exact_mod_cast hB
  have hd'C : (d' : ℂ) = d - c * r' := by simp [d']
  have hdw : (((m * c : ℤ) : ℂ)) * (affH (p ^ 2) r' z : ℂ) + (d' : ℂ) = c * z + d := by
    rw [affH_coe, hpC, hd'C]; push_cast; field_simp; ring
  have hpt : affH (p ^ 2) r (γ • z) = γ' • affH (p ^ 2) r' z := by
    ext1
    rw [sl_smul_coe]
    simp only [γ', mkSL_00, mkSL_01, mkSL_10, mkSL_11]
    have hsm : ((γ • z : ℍ) : ℂ) = ((a : ℂ) * z + b) / ((c : ℂ) * z + d) := sl_smul_coe γ z
    have hden' : (c : ℂ) * z + d ≠ 0 := hden
    rw [hdw, affH_coe, affH_coe, hsm, hpC]
    have hB' : (B : ℂ) = ((b : ℂ) + r * d - (a + r * c) * r') / m := by
      rw [hBC]; field_simp
    rw [hB']
    push_cast
    have hinv : ((z : ℂ) * c + d) * ((z : ℂ) * c + d)⁻¹ = 1 :=
      mul_inv_cancel₀ (by intro h; apply hden'; linear_combination h)
    field_simp
    linear_combination (-(r : ℂ)) * hinv
  rw [hpt, f.transform γ' hmem hd' _]
  have hψ : ψ ((d' : ℤ) : ZMod (4 * N)) = ψ ((d : ℤ) : ZMod (4 * N)) := by
    congr 1; simp only [d']; push_cast; rw [hc0]; ring
  have hcop' : IsCoprime (m * c) d' := by
    have := isCoprime_cd γ'; simpa [γ'] using this
  have hj : jTheta γ' (affH (p ^ 2) r' z) = jTheta γ z := by
    unfold jTheta
    have he : epsInv d' = epsInv d := by
      obtain ⟨k, hk⟩ := (show (4 : ℤ) ∣ c from
        (dvd_mul_right 4 (N : ℤ)).trans (by exact_mod_cast hc))
      have : d' = d + 4 * (-(k * r')) := by simp only [d']; rw [hk]; ring
      unfold epsInv; rw [this, Int.add_mul_emod_self_left]
    have hJ : jacobiSym (m * c) d'.toNat = jacobiSym c d.toNat := by
      apply jac_aux c d d' p hd hd'
      · exact (dvd_mul_right 4 (N : ℤ)).trans (by exact_mod_cast hc)
      · exact (Int.natCast_dvd_natCast.mpr hp).trans
          ((dvd_mul_left (N : ℤ) 4).trans (by exact_mod_cast hc))
      · exact isCoprime_cd γ
      · exact hcop'.of_mul_left_right
      · exact ⟨-r', by simp only [d']; ring⟩
    have ha : autDen γ' (affH (p ^ 2) r' z) = autDen γ z := by
      unfold autDen; simp only [γ', mkSL_10, mkSL_11]; exact hdw
    simp only [γ', mkSL_10, mkSL_11] at ha ⊢
    rw [he, hJ, ha]
  simp only [γ', mkSL_11] at hψ ⊢
  rw [hψ, hj]
  congr 1
  refine f.periodic _ _ (-(c * (s + 1))) ?_
  rw [affH_coe, affH_coe, hpC]
  simp only [r']; push_cast; field_simp; ring


/-- **`U_{p²}` at a level divisible by `p`** (tex 9513–9541). -/
def Wt32.uSq (p : ℕ) [NeZero p] (hp : p ∣ N) (f : Wt32 N ψ) : Wt32 N ψ where
  toFun := uOpN (p ^ 2) f.toFun
  holo := by
    have hr : ∀ r : ℕ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z => f.toFun (affH (p ^ 2) r z)) :=
      fun r => mdiff_comp_affine f.toFun f.holo (affH (p ^ 2) r) ((p ^ 2 : ℕ) : ℂ)⁻¹
        ((r : ℂ) / (p ^ 2 : ℕ)) (fun z => by rw [affH_coe]; push_cast; ring)
    have hr' := fun r => UpperHalfPlane.mdifferentiable_iff.mp (hr r)
    rw [UpperHalfPlane.mdifferentiable_iff]
    have := (DifferentiableOn.sum (u := Finset.range (p ^ 2)) fun r _ => hr' r).const_mul
      ((p ^ 2 : ℕ) : ℂ)⁻¹
    convert this using 1
    ext y
    simp [uOpN, Finset.sum_apply]
  transform := by
    intro γ hγ hd z
    show ((p ^ 2 : ℕ) : ℂ)⁻¹ * ∑ r ∈ Finset.range (p ^ 2), f.toFun (affH (p ^ 2) r (γ • z)) =
      _ * _ * (((p ^ 2 : ℕ) : ℂ)⁻¹ * ∑ r ∈ Finset.range (p ^ 2), f.toFun (affH (p ^ 2) r z))
    set a := γ 0 0
    set b := γ 0 1
    set c := γ 1 0
    set d := γ 1 1
    have hc := hγ
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hc
    obtain ⟨e, he⟩ : (p : ℤ) ∣ c :=
      (Int.natCast_dvd_natCast.mpr hp).trans ((dvd_mul_left (N : ℤ) 4).trans (by exact_mod_cast hc))
    have hcsq : ((c : ℤ) : ZMod (p ^ 2)) * (c : ZMod (p ^ 2)) = 0 := by
      rw [he]; push_cast
      rw [show (p : ZMod (p ^ 2)) * e * (p * e) = ((p ^ 2 : ℕ) : ZMod (p ^ 2)) * (e * e) by
        push_cast; ring, ZMod.natCast_self, zero_mul]
    have hdetZ : ((a : ℤ) : ZMod (p ^ 2)) * d - b * c = 1 := by
      have := congrArg (fun x : ℤ => (x : ZMod (p ^ 2))) (sl_det γ)
      push_cast at this; exact this
    have hu : ∀ r : ℕ, IsUnit (((a + r * c : ℤ)) : ZMod (p ^ 2)) := by
      intro r
      refine IsUnit.of_mul_eq_one (b := ((d : ℤ) : ZMod (p ^ 2)) * (1 - c * (b + r * d))) ?_
      push_cast
      linear_combination (1 - (c : ZMod (p ^ 2)) * (b + r * d)) * hdetZ
        - ((b : ZMod (p ^ 2)) + r * d) ^ 2 * hcsq
    let X : ℕ → ZMod (p ^ 2) := fun r =>
      (((b + r * d : ℤ)) : ZMod (p ^ 2)) * ((a + r * c : ℤ) : ZMod (p ^ 2))⁻¹
    have hX : ∀ r : ℕ, X r * ((a + r * c : ℤ) : ZMod (p ^ 2)) =
        ((b + r * d : ℤ) : ZMod (p ^ 2)) := by
      intro r
      simp only [X]
      rw [mul_assoc, ZMod.inv_mul_of_unit _ (hu r), mul_one]
    let σ : ℕ → ℕ := fun r => (X r).val
    have hcong : ∀ r : ℕ,
        (p : ℤ) ^ 2 ∣ (a + (r : ℤ) * c) * ((σ r : ℕ) : ℤ) - (b + (r : ℤ) * d) := by
      intro r
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd
        ((a + (r : ℤ) * c) * ((σ r : ℕ) : ℤ) - (b + (r : ℤ) * d)) (p ^ 2)).mp
      push_cast at this
      apply this
      simp only [σ, ZMod.natCast_zmod_val]
      have h := hX r
      push_cast at h
      rw [mul_comm, h, sub_self]
    rw [Finset.sum_congr rfl (fun (r : ℕ) _ =>
      uSq_term p hp f γ hγ hd z (r : ℤ) (σ r) (by positivity) (hcong r))]
    rw [← Finset.mul_sum]
    have hinj : Set.InjOn σ (Finset.range (p ^ 2) : Set ℕ) := by
      intro r1 h1 r2 h2 heq
      simp only [Finset.coe_range, Set.mem_Iio] at h1 h2
      have hXe : X r1 = X r2 := ZMod.val_injective _ heq
      have e1 := hX r1
      have e2 := hX r2
      rw [hXe] at e1
      push_cast at e1 e2
      have hr : ((r1 : ℕ) : ZMod (p ^ 2)) = r2 := by
        linear_combination (-((a : ZMod (p ^ 2)) + r1 * c)) * e1
          + ((a : ZMod (p ^ 2)) + r1 * c) * e2
          - ((r1 : ZMod (p ^ 2)) - r2) * hdetZ + ((r1 : ZMod (p ^ 2)) - r2) * c * e1
      rw [ZMod.natCast_eq_natCast_iff'] at hr
      rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hr
    have himg : (Finset.range (p ^ 2)).image σ = Finset.range (p ^ 2) := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        simp only [Finset.mem_image] at hx
        obtain ⟨r, _, rfl⟩ := hx
        simp only [Finset.mem_range, σ]
        exact ZMod.val_lt _
      · rw [Finset.card_image_of_injOn hinj]
    have hre : ∑ r ∈ Finset.range (p ^ 2), f.toFun (affH (p ^ 2) ((σ r : ℕ) : ℤ) z) =
        ∑ r ∈ Finset.range (p ^ 2), f.toFun (affH (p ^ 2) (r : ℤ) z) := by
      rw [← Finset.sum_image (f := fun r : ℕ => f.toFun (affH (p ^ 2) (r : ℤ) z)) hinj, himg]
    rw [hre]; ring
  cusp := by
    intro γ
    have key : ∀ r : ℕ, ∃ C A : ℝ, ∀ z : ℍ, A ≤ z.im →
        ‖f.toFun (affH (p ^ 2) r (γ • z))‖ ≤ C * ‖autDen γ z‖ ^ ((3 : ℝ) / 2) := by
      intro r
      obtain ⟨C, A, h⟩ := cusp_gen f.toFun f.cusp (γ 0 0 + r * γ 1 0) (γ 0 1 + r * γ 1 1)
        ((p : ℤ) ^ 2 * γ 1 0) ((p : ℤ) ^ 2 * γ 1 1)
        (by
          have h1 := sl_det γ
          have h2 : (0 : ℤ) < (p : ℤ) ^ 2 := by
            have : (0 : ℤ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
            positivity
          nlinarith)
        (fun z => affH (p ^ 2) r (γ • z))
        (fun z => by
          have hden := autDen_ne_zero γ z
          unfold autDen at hden
          rw [affH_coe, sl_smul_coe, div_add' _ _ _ hden, div_div]
          push_cast
          congr 1 <;> ring)
      refine ⟨C * ((p : ℝ) ^ 2) ^ ((3 : ℝ) / 2), A, fun z hz => (h z hz).trans (le_of_eq ?_)⟩
      rw [show (((p : ℤ) ^ 2 * γ 1 0 : ℤ) : ℂ) * z + (((p : ℤ) ^ 2 * γ 1 1 : ℤ) : ℂ) =
          (p : ℂ) ^ 2 * autDen γ z by unfold autDen; push_cast; ring,
        norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      simp only [norm_pow, Complex.norm_natCast]
      ring
    choose C A hCA using key
    refine ⟨((p ^ 2 : ℕ) : ℝ)⁻¹ * ∑ r ∈ Finset.range (p ^ 2), |C r|,
      ∑ r ∈ Finset.range (p ^ 2), |A r|, fun z hz => ?_⟩
    show ‖((p ^ 2 : ℕ) : ℂ)⁻¹ * ∑ r ∈ Finset.range (p ^ 2), f.toFun (affH (p ^ 2) r (γ • z))‖ ≤ _
    rw [norm_mul, mul_assoc, norm_inv, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun r hr => ?_
    have hAr : A r ≤ z.im :=
      (le_abs_self _).trans ((Finset.single_le_sum (fun i _ => abs_nonneg (A i)) hr).trans hz)
    exact (hCA r z hAr).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  even := f.even

end ZInQ.Contrib.OneProof.Ms3HalfWeight
