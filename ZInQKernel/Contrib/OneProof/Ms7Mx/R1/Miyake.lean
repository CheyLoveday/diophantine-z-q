import ZInQKernel.Contrib.OneProof.Ms7Mx.R1.MiyakePrints
import ZInQKernel.Contrib.OneProof.MsAppFLocal.Source
import ZInQKernel.Contrib.TauCeti.NumberTheory.ModularForms.HeckeSlash.BadPrime.Eigenvector
import ZInQKernel.Contrib.TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Eigenvector
import ZInQKernel.Contrib.TauCeti.NumberTheory.ModularForms.HeckeSlash.Operators
import ZInQKernel.Contrib.TauCeti.NumberTheory.ModularForms.Newforms.FullEigenform
import ZInQKernel.Contrib.TauCeti.NumberTheory.ModularForms.Newforms.Fricke

/-!
# `|a(q)| = √q` from Ogg's Theorems 3 and 4 and the functional equation of a newform

The row `MiyakeThm4617` (a weight-two newform `f` of level `N`, a prime `q ∣ N` with the
character of `f` not defined modulo `N/q`: then `|a_q(f)| = √q`) is derived here from two
print-form statements of `MiyakePrints`, Ogg's Theorem 3 (p. 105) and Theorem 4 (p. 107), and the
functional equation `f|H_N = γ f|K` of a newform. The argument is Ogg's proof of his Corollary 1
(p. 107), with the functional equation in place of Ogg's Lemma 7 (which needs a character of exact
conductor `N`). The functional equation is proved here (`oggFE_proved`) from the tree's Fricke
involution `W_N f = η_f f^ρ`, with `f^ρ = f|K`; it also follows from Li's statement on p. 296
(`oggFE_of_li`), which the final adapter does not use.

Steps proved here:

* the dictionary from the tree's newforms: the character space is Ogg's `M(2, N, ε)` and Li's
  `C_ε(N, 1)`; Ogg's `T(n)` is the tree's upper-triangular sum, so `T(q^j) f = a_q^j f` from the
  tree's `U_q`-eigenvalue `a_q`; the `T_p`-eigenvalues `p ∤ N` in Li's coefficient form;
* `K` commutes with `T(n)` on periodic functions, `K K = 1`, and `H_N` is injective;
* the functional equation `f|H_N = γ f|K`;
* with `e = ord_q N`: `a_q ≠ 0` (Theorem 3 for `e ≥ 2`, Theorem 4 for `e = 1`), and Theorem 4
  gives `|a_q|^{2e} = q |a_q|^{2e-2}`.

Main result: **`miyakeThm4617_of_ogg : OggThm3 → OggThm4 → MiyakeThm4617`**.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R1

open UpperHalfPlane CongruenceSubgroup Matrix HeckeRing.GL2
open scoped ComplexConjugate MatrixGroups ModularForm

section Operators

theorem ofComplex_eq_of_coe {τ : ℍ} {z : ℂ} (h : z = τ) : UpperHalfPlane.ofComplex z = τ := by
  subst h
  exact UpperHalfPlane.ofComplex_apply τ

theorem coe_ofComplex {z : ℂ} (hz : 0 < z.im) : ((UpperHalfPlane.ofComplex z : ℍ) : ℂ) = z := by
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz]

/-- Ogg's `T(n)` is the tree's upper-triangular sum. -/
theorem oggT_eq_heckeSlashUpperTri (k : ℤ) (n : ℕ) (hn : n ≠ 0) (f : ℍ → ℂ) :
    oggT k n f = heckeSlashUpperTri k n f := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  funext τ
  rw [heckeSlashUpperTri_apply, oggT, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [slash_upperTriRep_apply]
  unfold oggSlash
  have hpt : UpperHalfPlane.ofComplex ((((1 : ℝ) : ℂ) * τ + (((b : ℕ) : ℝ) : ℂ)) /
      (((0 : ℝ) : ℂ) * τ + (((n : ℕ) : ℝ) : ℂ))) =
      (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ)) (upperTriRep n b) • τ := by
    apply ofComplex_eq_of_coe
    rw [coe_upperTriRep_smul]
    push_cast
    ring
  rw [hpt]
  simp only [Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_natCast]
  rw [← mul_assoc, ← zpow_add₀ hn']
  congr 1
  rw [show k - 1 + -k = -1 by ring, _root_.zpow_neg_one]

theorem heckeSlashUpperTri_pow_eigen (k : ℤ) (p : ℕ) (f : ℍ → ℂ) (c : ℂ)
    (h : heckeSlashUpperTri k p f = c • f) (e : ℕ) :
    heckeSlashUpperTri k (p ^ e) f = c ^ e • f := by
  induction e with
  | zero => simp [heckeSlashUpperTri_one]
  | succ e ih =>
    rw [pow_succ, ← heckeSlashUpperTri_heckeSlashUpperTri, ih, heckeSlashUpperTri_smul, h,
      smul_smul, pow_succ]

theorem oggT_smul (k : ℤ) (n : ℕ) (c : ℂ) (f : ℍ → ℂ) : oggT k n (c • f) = c • oggT k n f := by
  funext τ
  simp only [oggT, oggSlash, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem oggT_zero (k : ℤ) (n : ℕ) : oggT k n 0 = 0 := by
  funext τ
  simp [oggT, oggSlash]

theorem oggT_one (k : ℤ) (f : ℍ → ℂ) : oggT k 1 f = f := by
  funext τ
  simp only [oggT, oggSlash, Nat.cast_one, _root_.one_zpow, one_mul, Finset.univ_unique,
    Finset.sum_singleton, Fin.default_eq_zero, Fin.val_zero, Nat.cast_zero, Complex.ofReal_zero,
    Complex.ofReal_one, zero_mul, zero_add, add_zero, div_one]
  rw [ofComplex_eq_of_coe rfl]

theorem oggH_smul (k : ℤ) (N : ℕ) (c : ℂ) (f : ℍ → ℂ) : oggH k N (c • f) = c • oggH k N f := by
  funext τ
  simp only [oggH, oggSlash, Pi.smul_apply, smul_eq_mul]
  ring

theorem oggH_zero (k : ℤ) (N : ℕ) : oggH k N 0 = 0 := by
  funext τ
  simp [oggH, oggSlash]

theorem oggK_smul (c : ℂ) (f : ℍ → ℂ) : oggK (c • f) = conj c • oggK f := by
  funext τ
  simp [oggK]

theorem neg_conj_im_pos (τ : ℍ) : 0 < (-(conj (τ : ℂ))).im := by
  simpa using τ.im_pos

theorem oggK_oggK (f : ℍ → ℂ) : oggK (oggK f) = f := by
  funext τ
  simp only [oggK, Complex.conj_conj]
  congr 1
  apply ofComplex_eq_of_coe
  rw [coe_ofComplex (neg_conj_im_pos τ)]
  simp

theorem oggK_ne_zero {f : ℍ → ℂ} (hf : f ≠ 0) : oggK f ≠ 0 := by
  intro h
  apply hf
  rw [← oggK_oggK f, h]
  funext τ
  simp [oggK]

theorem inv_neg_im_pos (N : ℕ) (hN : 0 < N) (τ : ℍ) : 0 < (-1 / ((N : ℂ) * τ)).im := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hw : ((N : ℂ) * τ).im = N * τ.im := by simp
  have hw0 : (N : ℂ) * τ ≠ 0 := mul_ne_zero (by exact_mod_cast hN.ne') τ.ne_zero
  rw [neg_div, one_div, Complex.neg_im, Complex.inv_im, hw, neg_div, neg_neg]
  exact div_pos (mul_pos hN' τ.im_pos) (Complex.normSq_pos.mpr hw0)

/-- `H_N` is injective. -/
theorem oggH_ne_zero (k : ℤ) {N : ℕ} (hN : 0 < N) {f : ℍ → ℂ} (hf : f ≠ 0) : oggH k N f ≠ 0 := by
  intro h
  apply hf
  funext τ
  set σ : ℍ := UpperHalfPlane.ofComplex (-1 / ((N : ℂ) * τ))
  have hσ : (σ : ℂ) = -1 / ((N : ℂ) * τ) := coe_ofComplex (inv_neg_im_pos N hN τ)
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
  have e := congrFun h σ
  simp only [oggH, oggSlash, Pi.zero_apply, Complex.ofReal_zero, Complex.ofReal_natCast,
    Complex.ofReal_neg, Complex.ofReal_one, zero_mul, zero_add, add_zero] at e
  have hpt : UpperHalfPlane.ofComplex (-1 / ((N : ℂ) * σ)) = τ := by
    apply ofComplex_eq_of_coe
    rw [hσ]
    field_simp
  rw [hpt] at e
  have hden : ((N : ℂ) * σ) ^ (-k) ≠ 0 :=
    zpow_ne_zero _ (mul_ne_zero hN0 σ.ne_zero)
  exact (mul_eq_zero.mp e).resolve_left hden

/-- Ogg's `T(n)` pointwise: `n⁻¹ ∑_{l < n} f((τ + l)/n)`. -/
theorem oggT_apply (k : ℤ) (n : ℕ) (hn : n ≠ 0) (f : ℍ → ℂ) (τ : ℍ) :
    oggT k n f τ = (n : ℂ)⁻¹ * ∑ l : Fin n,
      f (UpperHalfPlane.ofComplex (((τ : ℂ) + (((l : ℕ) : ℝ) : ℂ)) / (n : ℂ))) := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp only [oggT, oggSlash, Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_natCast,
    zero_mul, zero_add, one_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← mul_assoc, ← zpow_add₀ hn', show k - 1 + -k = -1 by ring, _root_.zpow_neg_one]

/-- `K` commutes with `T(n)` on a function of period one. -/
theorem oggT_oggK (k : ℤ) (n : ℕ) (hn : 0 < n) (f : ℍ → ℂ)
    (hper : ∀ z : ℂ, 0 < z.im →
      f (UpperHalfPlane.ofComplex (z + 1)) = f (UpperHalfPlane.ofComplex z)) :
    oggT k n (oggK f) = oggK (oggT k n f) := by
  have : NeZero n := ⟨hn.ne'⟩
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  funext τ
  set w : ℂ := -(conj (τ : ℂ)) with hw
  have hwim : 0 < w.im := neg_conj_im_pos τ
  have hcw : ((UpperHalfPlane.ofComplex w : ℍ) : ℂ) = w := coe_ofComplex hwim
  have hdivim : ∀ z : ℂ, 0 < z.im → 0 < (z / (n : ℂ)).im := by
    intro z hz
    rw [Complex.div_natCast_im]
    exact div_pos hz hnR
  rw [oggT_apply k n hn.ne', oggK, oggT_apply k n hn.ne', map_mul, map_sum, map_inv₀,
    Complex.conj_natCast]
  congr 1
  refine Fintype.sum_equiv (Equiv.neg (Fin n)) _ _ (fun l => ?_)
  simp only [oggK, Equiv.neg_apply]
  congr 1
  rw [hcw]
  have hl : 0 < (((τ : ℂ) + (((l : ℕ) : ℝ) : ℂ)) / (n : ℂ)).im :=
    hdivim _ (by simpa using τ.im_pos)
  rw [coe_ofComplex hl]
  have hconj : -(conj (((τ : ℂ) + (((l : ℕ) : ℝ) : ℂ)) / (n : ℂ))) =
      (w - ((l : ℕ) : ℂ)) / (n : ℂ) := by
    rw [hw, map_div₀, map_add, Complex.conj_ofReal, Complex.conj_natCast]
    push_cast
    ring
  rw [hconj]
  by_cases hl0 : l = 0
  · subst hl0
    simp
  · have hlpos : 0 < (l : ℕ) := Nat.pos_of_ne_zero (fun h => hl0 (Fin.ext h))
    have hneg : ((((-l : Fin n) : ℕ) : ℝ) : ℂ) = (n : ℂ) - ((l : ℕ) : ℂ) := by
      rw [Fin.val_neg', Nat.mod_eq_of_lt (by omega)]
      push_cast [Nat.cast_sub l.isLt.le]
      ring
    rw [hneg]
    have hz : 0 < ((w - ((l : ℕ) : ℂ)) / (n : ℂ)).im := hdivim _ (by simpa using hwim)
    have e2 : (w + ((n : ℂ) - ((l : ℕ) : ℂ))) / (n : ℂ) = (w - ((l : ℕ) : ℂ)) / (n : ℂ) + 1 := by
      field_simp
      ring
    rw [e2, hper _ hz]

end Operators

section Dictionary

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- The functions of the character space are Ogg's `M(k, N, ε)`. -/
theorem oggM_of_mem_charSpace {k : ℤ} {χ : (ZMod N)ˣ →* ℂˣ}
    (F : CuspForm ((Gamma1 N).map (SpecialLinearGroup.mapGL ℝ)) k)
    (hF : F ∈ cuspFormCharSpace k χ) : OggM k N (MulChar.ofUnitHom χ) ⇑F := by
  refine ⟨⟨CuspForm.toModularFormₗ F, funext fun z => CuspForm.toModularFormₗ_apply F z⟩,
    fun γ hγ => ?_⟩
  set g : Gamma0 N := ⟨γ, hγ⟩
  set d : (ZMod N)ˣ := (Gamma0Map N).toHomUnits g
  have hd := coe_diamondOpCusp k d g rfl F
  rw [diamondOpCusp_apply_of_mem_cuspFormCharSpace k χ d hF] at hd
  have hdval : ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ZMod N) = (d : ZMod N) := by
    simp [d, g, Gamma0Map_apply]
  rw [hdval, MulChar.ofUnitHom_coe]
  have hdet : 0 < ((SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ).det := by
    rw [SpecialLinearGroup.mapGL_coe_matrix, ((SpecialLinearGroup.map (algebraMap ℤ ℝ)) γ).2]
    norm_num
  funext τ
  have e := congrFun hd τ
  change (χ d : ℂ) * F τ = SlashAction.map k (SpecialLinearGroup.mapGL ℝ γ) (⇑F) τ at e
  rw [ModularForm.slash_apply_of_det_pos k hdet] at e
  have hdetv : (Matrix.GeneralLinearGroup.det (SpecialLinearGroup.mapGL ℝ γ) : ℝ) = 1 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, SpecialLinearGroup.mapGL_coe_matrix,
      ((SpecialLinearGroup.map (algebraMap ℤ ℝ)) γ).2]
  rw [hdetv, abs_one, Complex.ofReal_one, _root_.one_zpow, mul_one] at e
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [e]
  unfold oggSlash
  rw [mul_comm]
  have hpt : UpperHalfPlane.ofComplex
      (((((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℝ) : ℂ) * τ +
          (((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℝ) : ℂ)) /
        ((((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) : ℂ) * τ +
          (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℝ) : ℂ))) =
      SpecialLinearGroup.mapGL ℝ γ • τ := by
    apply ofComplex_eq_of_coe
    rw [UpperHalfPlane.coe_smul, UpperHalfPlane.σ_eq_refl_of_det_pos hdet]
    simp [UpperHalfPlane.num, UpperHalfPlane.denom, SpecialLinearGroup.mapGL_coe_matrix]
  rw [hpt]
  congr 1

end Dictionary

section Newforms

variable {N : ℕ} [NeZero N]

theorem liSlash_eq_oggSlash_of_det {k : ℤ} {a b c d : ℝ} (h : a * d - b * c = 1) (f : ℍ → ℂ) :
    liSlash k a b c d f = oggSlash k a b c d f := by
  funext τ
  simp only [liSlash, oggSlash, h, Complex.ofReal_one, Complex.one_cpow, one_mul]

/-- In weight two, Li's `H_M` is `M` times Ogg's. -/
theorem liH_two (M : ℕ) (f : ℍ → ℂ) : liH 2 M f = (M : ℂ) • oggH 2 M f := by
  funext τ
  simp only [liH, liSlash, oggH, oggSlash, Pi.smul_apply, smul_eq_mul]
  have h2 : (((2 : ℤ) : ℂ) / 2) = 1 := by norm_num
  have hb : (((0 : ℝ) * 0 - (-1) * (M : ℝ) : ℝ) : ℂ) = (M : ℂ) := by push_cast; ring
  rw [h2, hb, Complex.cpow_one]
  ring

/-- **A tree newform of weight two is a normalized newform in Li's `C_ε(N, 1)`.** -/
theorem liNormalizedNewform_of_newform (f : Newform N 2) :
    LiNormalizedNewform 2 N (MulChar.ofUnitHom f.χ) f.toCuspForm := by
  refine ⟨fun γ hγ => ?_, f.isNew, f.isNorm, fun p hp hpN => ?_⟩
  · have hdet : (((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℝ) *
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℝ) -
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℝ) *
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ)) = 1 := by
      have h := γ.det_coe
      rw [Matrix.det_fin_two] at h
      exact_mod_cast h
    rw [liSlash_eq_oggSlash_of_det hdet]
    exact (oggM_of_mem_charSpace f.toCuspForm f.mem_charSpace).2 γ hγ
  · have hcop : p.Coprime N := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpN
    refine ⟨coeffAt f.toCuspForm p, fun n _ => ?_⟩
    have hT := f.heckeTCuspNat_eq_qExpansion_coeff_smul hp
    have h := (heckeTCuspNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul hp hcop
      f.mem_charSpace _).mp hT n
    have hε : (MulChar.ofUnitHom f.χ) (p : ZMod N) = (f.χ (ZMod.unitOfCoprime p hcop) : ℂ) := by
      rw [← ZMod.coe_unitOfCoprime p hcop, MulChar.ofUnitHom_coe]
    unfold coeffAt
    rw [hε, mul_comm n p]
    split_ifs at h ⊢ <;> linear_combination h

/-- The row's hypothesis on the character is `ε` not a character modulo `N/q`. -/
theorem not_factorsThrough_of_row (f : Newform N 2) {q : ℕ} (hqN : q ∣ N)
    (hχ : ¬ ∃ χ' : (ZMod (N / q))ˣ →* ℂˣ,
      ∀ u, f.χ u = χ' (ZMod.unitsMap (Nat.div_dvd_of_dvd hqN) u)) :
    ¬ DirichletCharacter.FactorsThrough (MulChar.ofUnitHom f.χ : DirichletCharacter ℂ N)
      (N / q) := by
  rintro ⟨h, χ₀, hχ₀⟩
  apply hχ
  refine ⟨MulChar.toUnitHom χ₀, fun u => ?_⟩
  apply Units.ext
  have e1 : ((f.χ u : ℂˣ) : ℂ) = (MulChar.ofUnitHom f.χ) (u : ZMod N) :=
    (MulChar.ofUnitHom_coe _ _).symm
  rw [e1, hχ₀, ← MulChar.coe_toUnitHom, DirichletCharacter.changeLevel_toUnitHom]
  rfl

theorem factorsThrough_of_dvd {n d d' : ℕ} [NeZero n] {χ : DirichletCharacter ℂ n}
    (h : χ.FactorsThrough d) (hdd' : d ∣ d') (hd' : d' ∣ n) : χ.FactorsThrough d' := by
  have hd : d ∣ n := h.dvd
  rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hd']
  rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hd] at h
  intro u hu
  apply h
  rw [MonoidHom.mem_ker] at hu ⊢
  rw [← ZMod.unitsMap_comp hdd' hd', MonoidHom.comp_apply, hu, map_one]

end Newforms

/-- The functional equation in Ogg's form: `f | H_N` is a multiple of `f | K`. -/
def OggFE : Prop :=
  ∀ (N : ℕ) [NeZero N] (f : Newform N 2),
    ∃ γ : ℂ, oggH 2 N ⇑f.toCuspForm = γ • oggK ⇑f.toCuspForm

/-- **`MiyakeThm4617` from Ogg's Theorems 3 and 4 and the functional equation.** -/
theorem miyakeThm4617_of_fe (h3 : OggThm3) (h4 : OggThm4) (hFE : OggFE) :
    ZInQ.Manuscript.RC.MsAppFLocal.MiyakeThm4617 := by
  intro N _ f q hq hqN hχ
  have : NeZero q := ⟨hq.ne_zero⟩
  set F := f.toCuspForm with hFdef
  set ε : DirichletCharacter ℂ N := MulChar.ofUnitHom f.χ with hεdef
  set c : ℂ := (qExpansion 1 F).coeff q with hc
  have hN0 : N ≠ 0 := NeZero.ne N
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
  have hnf : ¬ ε.FactorsThrough (N / q) := not_factorsThrough_of_row f hqN hχ
  have hM : OggM 2 N ε ⇑F := oggM_of_mem_charSpace F f.mem_charSpace
  have hF0 : (⇑F : ℍ → ℂ) ≠ 0 := by
    intro h
    apply f.ne_zero
    exact DFunLike.coe_injective (h.trans FunLike.coe_zero.symm)
  have hU : heckeSlashUpperTri 2 q ⇑F = c • ⇑F := by
    have h1 := congrArg (fun G : CuspForm ((Gamma1 N).map (SpecialLinearGroup.mapGL ℝ)) 2 =>
      (⇑G : ℍ → ℂ)) (f.heckeUCuspNat_eq_qExpansion_coeff_smul hq hqN)
    rw [show heckeUCuspNat 2 q hq hqN = heckeTCuspNat 2 q from rfl,
      heckeTCuspNat_eq_upperTri 2 hqN, coe_heckeSlashUpperTriCuspFormEnd] at h1
    rw [h1, FunLike.coe_smul]
  have hT : ∀ j : ℕ, oggT 2 (q ^ j) ⇑F = c ^ j • ⇑F := fun j => by
    rw [oggT_eq_heckeSlashUpperTri 2 _ (pow_ne_zero _ hq.ne_zero),
      heckeSlashUpperTri_pow_eigen 2 q _ c hU j]
  obtain ⟨γ', hH⟩ := hFE N f
  have hHne : oggH 2 N ⇑F ≠ 0 := oggH_ne_zero 2 hNpos hF0
  have hKne : oggK ⇑F ≠ 0 := oggK_ne_zero hF0
  have hγ0 : γ' ≠ 0 := fun h => hHne (by rw [hH, h, zero_smul])
  have hper : ∀ z : ℂ, 0 < z.im →
      (⇑F) (UpperHalfPlane.ofComplex (z + 1)) = (⇑F) (UpperHalfPlane.ofComplex z) := by
    intro z _
    have hP := SlashInvariantFormClass.periodic_comp_ofComplex F
      (TauCeti.one_mem_strictPeriods_Gamma1_map N)
    simpa using hP z
  have key : ∀ j : ℕ, oggT 2 (q ^ j) (oggH 2 N (oggT 2 (q ^ j) ⇑F)) =
      (c ^ j * γ' * conj c ^ j) • oggK ⇑F := by
    intro j
    rw [hT j, oggH_smul, hH, smul_smul, oggT_smul, oggT_oggK 2 _ (pow_pos hq.pos j) _ hper, hT j,
      oggK_smul, smul_smul, map_pow]
  obtain ⟨e, he_def⟩ : ∃ e, e = N.factorization q := ⟨_, rfl⟩
  obtain ⟨M, hM_def⟩ : ∃ M, M = N / q ^ e := ⟨_, rfl⟩
  have he : 0 < e := he_def ▸ hq.factorization_pos_of_dvd hN0 hqN
  have hNM : N = q ^ e * M := by
    rw [hM_def, he_def]
    exact (Nat.ordProj_mul_ordCompl_eq_self N q).symm
  have hqM : ¬ q ∣ M := by
    rw [hM_def, he_def]
    exact Nat.not_dvd_ordCompl hq hN0
  have hMdvd : M ∣ N / q := by
    refine ⟨q ^ (e - 1), ?_⟩
    have hqe : q ^ e = q * q ^ (e - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [hNM, hqe, mul_assoc, Nat.mul_div_cancel_left _ hq.pos, mul_comm]
  have hnfM : ¬ ε.FactorsThrough M := fun h =>
    hnf (factorsThrough_of_dvd h hMdvd (Nat.div_dvd_of_dvd hqN))
  have h4e := h4 2 N q e M hq ε (by norm_num) hNM he hqM hnfM ⇑F hM
  have hT1 : oggT 2 q ⇑F = c • ⇑F := by
    have := hT 1
    rwa [pow_one, pow_one] at this
  have hc0 : c ≠ 0 := by
    intro hc0
    by_cases he2 : 2 ≤ e
    · have hsq : q ^ 2 ∣ N := (hq.pow_dvd_iff_le_factorization hN0).mpr (he_def ▸ he2)
      have := (h3 2 N q hq hqN ε ⇑F c (by norm_num) hsq hM hF0
        (fun ⟨ε', hε', _⟩ => hnf ⟨Nat.div_dvd_of_dvd hqN, ε', hε'⟩) hT1).mp hc0
      exact hnf this
    · have he1 : e = 1 := by omega
      rw [he1, pow_one, Nat.sub_self, pow_zero, oggT_one, oggT_one, hT1, hc0, zero_smul,
        oggH_zero, oggT_zero] at h4e
      apply hHne
      have hq0 : ((q : ℂ) ^ ((2 : ℤ) - 1)) ≠ 0 := zpow_ne_zero _ (by exact_mod_cast hq.ne_zero)
      exact (smul_eq_zero.mp h4e.symm).resolve_left hq0
  rw [key e, key (e - 1)] at h4e
  obtain ⟨τ0, hτ0⟩ : ∃ τ, oggK (⇑F) τ ≠ 0 := by
    by_contra h
    push Not at h
    exact hKne (funext h)
  have h5 := congrFun h4e τ0
  simp only [Pi.smul_apply, smul_eq_mul] at h5
  have hcc : c * conj c = q := by
    have hne : c ^ (e - 1) * γ' * conj c ^ (e - 1) * oggK (⇑F) τ0 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc0) hγ0)
        (pow_ne_zero _ ((map_ne_zero _).mpr hc0))) hτ0
    have hpow : ∀ x : ℂ, x ^ e = x * x ^ (e - 1) := fun x => by
      rw [← pow_succ']
      congr 1
      omega
    rw [hpow c, hpow (conj c)] at h5
    have hzq : ((q : ℂ) ^ ((2 : ℤ) - 1)) = q := by norm_num
    rw [hzq] at h5
    apply mul_right_cancel₀ hne
    linear_combination h5
  have hnorm : Complex.normSq c = q := by
    rw [Complex.mul_conj] at hcc
    exact_mod_cast hcc
  have hsq : ‖c‖ ^ 2 = q := by rw [Complex.sq_norm, hnorm]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Li's functional equation gives Ogg's form of it. -/
theorem oggFE_of_li (hL : LiNewformFE) : OggFE := by
  intro N _ f
  obtain ⟨γ, hγ⟩ := hL 2 N _ f.toCuspForm (by norm_num) (liNormalizedNewform_of_newform f)
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  refine ⟨(N : ℂ)⁻¹ * γ, ?_⟩
  have h1 := liH_two N ⇑f.toCuspForm
  rw [hγ] at h1
  funext τ
  have e := congrFun h1 τ
  simp only [Pi.smul_apply, smul_eq_mul] at e ⊢
  field_simp
  linear_combination -e

/-- **The functional equation of a newform, from the tree's Fricke involution** (PROVED):
`W_N f = η_f · f^ρ` with `f^ρ = f | K`. -/
theorem oggFE_proved : OggFE := by
  intro N _ f
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hc := TauCeti.atkinLehnerNormalizer_ne_zero (NeZero.ne N) 2
  have hW := congrArg (fun G : CuspForm ((Gamma1 N).map (SpecialLinearGroup.mapGL ℝ)) 2 =>
    (⇑G : ℍ → ℂ)) (Newform.normalizedFrickeOperatorCusp_eq_frickePseudoEigenvalue_smul f)
  simp only [TauCeti.coe_normalizedFrickeOperatorCusp, FunLike.coe_smul] at hW
  refine ⟨(N : ℂ)⁻¹ * ((TauCeti.atkinLehnerNormalizer N 2)⁻¹ * f.frickePseudoEigenvalue), ?_⟩
  have hdet : 0 < ((TauCeti.frickeGL ℝ N : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]
    exact TauCeti.val_det_frickeGL_pos
  funext τ
  have e := congrFun hW τ
  simp only [Pi.smul_apply, smul_eq_mul] at e
  rw [ModularForm.slash_apply_of_det_pos 2 hdet, TauCeti.val_det_frickeGL,
    Newform.toCuspForm_conj, CuspForm.conj_apply] at e
  have hJ : UpperHalfPlane.ofComplex (-(conj (τ : ℂ))) = UpperHalfPlane.J • τ :=
    ofComplex_eq_of_coe (by rw [UpperHalfPlane.coe_J_smul])
  have hg : UpperHalfPlane.ofComplex ((((0 : ℝ) : ℂ) * τ + ((-1 : ℝ) : ℂ)) /
      ((((N : ℝ)) : ℂ) * τ + ((0 : ℝ) : ℂ))) = TauCeti.frickeGL ℝ N • τ := by
    apply ofComplex_eq_of_coe
    rw [UpperHalfPlane.coe_smul, UpperHalfPlane.σ_eq_refl_of_det_pos hdet]
    simp [UpperHalfPlane.num, UpperHalfPlane.denom, TauCeti.coe_frickeGL]
  have hden : UpperHalfPlane.denom (TauCeti.frickeGL ℝ N) τ = (N : ℂ) * τ := by
    simp [UpperHalfPlane.denom, TauCeti.coe_frickeGL]
  simp only [Pi.smul_apply, smul_eq_mul, oggH, oggSlash, oggK]
  rw [hJ, hg]
  rw [hden] at e
  have habs : ((|((N : ℕ) : ℝ)| : ℝ) : ℂ) ^ ((2 : ℤ) - 1) = (N : ℂ) := by
    rw [abs_of_nonneg (Nat.cast_nonneg N), show (2 : ℤ) - 1 = 1 by norm_num, zpow_one,
      Complex.ofReal_natCast]
  rw [habs] at e
  push_cast
  rw [add_zero]
  set A := f.toCuspForm (TauCeti.frickeGL ℝ N • τ)
  set B := conj (f.toCuspForm (UpperHalfPlane.J • τ))
  set c := TauCeti.atkinLehnerNormalizer N 2
  set w := f.frickePseudoEigenvalue
  apply mul_left_cancel₀ (mul_ne_zero hc hN0)
  rw [show c * N * ((N : ℂ)⁻¹ * (c⁻¹ * w) * B) = (c * c⁻¹) * ((N : ℂ) * (N : ℂ)⁻¹) * (w * B) by
    ring, mul_inv_cancel₀ hc, mul_inv_cancel₀ hN0, one_mul, one_mul, ← e]
  ring

/-- **`MiyakeThm4617` from Ogg's Theorems 3 and 4 and Li's functional equation** (PROVED from
the three print-form rows; kept for the record, superseded by `miyakeThm4617_of_ogg`). -/
theorem miyakeThm4617_of_prints (h3 : OggThm3) (h4 : OggThm4) (hL : LiNewformFE) :
    ZInQ.Manuscript.RC.MsAppFLocal.MiyakeThm4617 :=
  miyakeThm4617_of_fe h3 h4 (oggFE_of_li hL)

/-- **`MiyakeThm4617` from Ogg's Theorems 3 and 4 alone** (PROVED; the functional equation is
`oggFE_proved`). -/
theorem miyakeThm4617_of_ogg (h3 : OggThm3) (h4 : OggThm4) :
    ZInQ.Manuscript.RC.MsAppFLocal.MiyakeThm4617 :=
  miyakeThm4617_of_fe h3 h4 oggFE_proved

end ZInQ.Contrib.OneProof.Ms7Mx.R1
