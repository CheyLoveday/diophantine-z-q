import ZInQKernel.Contrib.TauCeti.NumberTheory.ModularForms.Degeneracy
import ZInQKernel.Contrib.TauCeti.NumberTheory.ModularForms.TrivialNebentypus
import Mathlib.Analysis.Fourier.ZMod

/-!
# Route C: the twist of a cusp form of trivial character by a function on `ℤ/m`

For a cusp form `g` of weight `k` and level `Γ₀(N)`, and a function `ψ : ℤ/m → ℂ` invariant under
multiplication by squares of units, the finite Fourier sum
`h(τ) = ∑_{u mod m} c_u g(τ + u/m)` with `c_u = m⁻¹ 𝓕ψ(u)`
is a cusp form of level `Γ₀(N m²)` with `aₙ(h) = ψ(n) aₙ(g)` for every `n`
(the classical twist, e.g. Shimura, *Introduction to the arithmetic theory of automorphic
functions*, Prop. 3.64, here for any `ψ` with the square invariance).

* `transGL x`: the translation `τ ↦ τ + x` in `GL(2, ℝ)`; `slash_transGL` (PROVED).
* `conjTrans`, `transGL_mul_mapGL` (PROVED): for `γ ∈ SL(2, ℤ)` with `N m² ∣ γ₁₀` and integers
  `u, u'` with `u γ₁₁ ≡ u' γ₀₀ (mod m)`, `T_{u/m} γ = γ' T_{u'/m}` with `γ' ∈ Γ₀(N)`.
* `transForm` (definition): `τ ↦ g(τ + u/m)`, a cusp form of level `Γ₁(N m²)`.
* `twistForm` (definition): `∑_u c_u g(τ + u/m)`; its `q`-expansion
  (`qExpansion_twistForm_coeff`, PROVED) and its invariance under `Γ₀(N m²)` when `c` is
  invariant under squares of units (`twistForm_slash_Gamma0`, PROVED).
* `sum_dft_mul_stdAddChar`, `dft_sq_mul` (PROVED): Fourier inversion on `ℤ/m`, and the
  invariance of `𝓕ψ` under squares of units.
* `exists_cuspForm_twist` (PROVED): the twist, as a cusp form of level `Γ₀(N m²)`.

Kinds: definitions and PROVED.
-/

namespace ZInQ.Manuscript.PoleS12.HRankV1.RouteC

open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm Pointwise

noncomputable section

/-! ### Translations of the upper half-plane -/

/-- The translation `τ ↦ τ + x`, the element `!![1, x; 0, 1]` of `GL(2, ℝ)`. -/
def transGL (x : ℝ) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, x; 0, 1] (by simp [Matrix.det_fin_two_of])

theorem coe_transGL (x : ℝ) :
    ((transGL x : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![1, x; 0, 1] := rfl

theorem det_transGL_pos (x : ℝ) :
    0 < ((transGL x : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det := by
  rw [coe_transGL, Matrix.det_fin_two_of]
  norm_num

theorem transGL_smul (x : ℝ) (τ : ℍ) : transGL x • τ = x +ᵥ τ := by
  apply UpperHalfPlane.ext
  rw [coe_smul_of_det_pos (by rw [Matrix.GeneralLinearGroup.val_det_apply]; exact det_transGL_pos x),
    coe_vadd]
  simp [num, denom, coe_transGL, add_comm]

/-- **Slashing by a translation translates**: `(F ∣[k] T_x) τ = F (τ + x)`. PROVED. -/
theorem slash_transGL (k : ℤ) (F : ℍ → ℂ) (x : ℝ) (τ : ℍ) :
    (F ∣[k] transGL x) τ = F (x +ᵥ τ) := by
  rw [ModularForm.slash_apply, σ_eq_refl_of_det_pos (det_transGL_pos x), transGL_smul]
  simp [denom, coe_transGL, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two_of]

theorem qParam_vadd (x : ℝ) (τ : ℍ) :
    Function.Periodic.qParam 1 ((x +ᵥ τ : ℍ) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * x) * Function.Periodic.qParam 1 (τ : ℂ) := by
  simp only [Function.Periodic.qParam, coe_vadd, Complex.ofReal_one, div_one]
  rw [← Complex.exp_add]
  ring_nf

/-! ### Conjugating `Γ₀(N m²)` by translations -/

/-- For `γ ∈ SL(2, ℤ)` with `γ₁₀ = n m² c` and integers `u, u', w` with `u γ₁₁ - u' γ₀₀ = m w`,
the integral matrix `T_{u/m} γ T_{u'/m}⁻¹`. -/
def conjTrans (γ : SL(2, ℤ)) (n m u u' w c : ℤ) (hc : γ 1 0 = n * m ^ 2 * c)
    (hw : u * γ 1 1 - u' * γ 0 0 = m * w) : SL(2, ℤ) :=
  ⟨!![γ 0 0 + n * m * u * c, γ 0 1 + w - n * u * u' * c; γ 1 0, γ 1 1 - n * m * u' * c], by
    rw [Matrix.det_fin_two_of]
    have hdet := Matrix.det_fin_two (γ : Matrix (Fin 2) (Fin 2) ℤ)
    rw [Matrix.SpecialLinearGroup.det_coe] at hdet
    linear_combination (-1 : ℤ) * hdet + n * m * c * hw + (n * u * u' * c - w) * hc⟩

theorem coe_conjTrans (γ : SL(2, ℤ)) (n m u u' w c : ℤ) (hc : γ 1 0 = n * m ^ 2 * c)
    (hw : u * γ 1 1 - u' * γ 0 0 = m * w) :
    (conjTrans γ n m u u' w c hc hw : Matrix (Fin 2) (Fin 2) ℤ) =
      !![γ 0 0 + n * m * u * c, γ 0 1 + w - n * u * u' * c; γ 1 0, γ 1 1 - n * m * u' * c] :=
  rfl

theorem conjTrans_mem_Gamma0 (γ : SL(2, ℤ)) (N : ℕ) (m u u' w c : ℤ)
    (hc : γ 1 0 = N * m ^ 2 * c) (hw : u * γ 1 1 - u' * γ 0 0 = m * w) :
    conjTrans γ N m u u' w c hc hw ∈ Gamma0 N := by
  have h10 : (conjTrans γ N m u u' w c hc hw : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = γ 1 0 := rfl
  rw [Gamma0_mem, h10, hc]
  push_cast
  simp

/-- **The translation identity** `T_{u/m} γ = γ' T_{u'/m}` with `γ' = conjTrans γ …`. PROVED. -/
theorem transGL_mul_mapGL (γ : SL(2, ℤ)) (N m : ℕ) [NeZero m] (u u' w c : ℤ)
    (hc : γ 1 0 = N * (m : ℤ) ^ 2 * c) (hw : u * γ 1 1 - u' * γ 0 0 = m * w) :
    transGL ((u : ℝ) / m) * mapGL ℝ γ =
      mapGL ℝ (conjTrans γ N m u u' w c hc hw) * transGL ((u' : ℝ) / m) := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hc' : ((γ 1 0 : ℤ) : ℝ) = N * (m : ℝ) ^ 2 * c := by exact_mod_cast hc
  have hw' : (u : ℝ) * (γ 1 1 : ℤ) - u' * (γ 0 0 : ℤ) = m * w := by exact_mod_cast hw
  ext i j
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, mapGL_coe_matrix,
    mapGL_coe_matrix, coe_transGL, coe_transGL]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, coe_conjTrans]
  · rw [hc']
    field_simp
  · field_simp
    linear_combination hw'
  · rw [hc']
    field_simp
    ring

/-! ### Translates of a cusp form -/

variable {N : ℕ} {k : ℤ}

theorem Gamma1_map_le_conj_transGL (m : ℕ) [NeZero m] (u : ℤ) :
    (Gamma1 (N * m ^ 2)).map (mapGL ℝ) ≤
      ConjAct.toConjAct (transGL ((u : ℝ) / m))⁻¹ • (Gamma0 N).map (mapGL ℝ) := by
  intro g hg
  obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hg
  rw [map_inv, Subgroup.mem_inv_pointwise_smul_iff, ConjAct.toConjAct_smul]
  obtain ⟨h00, h11, h10⟩ := (Gamma1_mem _ γ).mp hγ
  obtain ⟨c, hc⟩ : ((N * m ^ 2 : ℕ) : ℤ) ∣ γ 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h10
  obtain ⟨t₀, ht₀⟩ : ((N * m ^ 2 : ℕ) : ℤ) ∣ 1 - γ 0 0 :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub (γ 0 0) 1 (N * m ^ 2)).mp (by rw [Int.cast_one]; exact h00)
  obtain ⟨t₁, ht₁⟩ : ((N * m ^ 2 : ℕ) : ℤ) ∣ 1 - γ 1 1 :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub (γ 1 1) 1 (N * m ^ 2)).mp (by rw [Int.cast_one]; exact h11)
  push_cast at hc ht₀ ht₁
  have hw : u * γ 1 1 - u * γ 0 0 = (m : ℤ) * (u * N * m * (t₀ - t₁)) := by
    linear_combination u * ht₀ - u * ht₁
  refine ⟨conjTrans γ N m u u _ c hc hw, conjTrans_mem_Gamma0 γ N m u u _ c hc hw, ?_⟩
  rw [eq_mul_inv_iff_mul_eq]
  exact (transGL_mul_mapGL γ N m u u _ c hc hw).symm

/-- **The translate `τ ↦ g(τ + u/m)`** of a cusp form `g` of level `Γ₀(N)`, as a cusp form of
level `Γ₁(N m²)`. -/
def transForm (m : ℕ) [NeZero m] (g : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) (u : ℤ) :
    CuspForm ((Gamma1 (N * m ^ 2)).map (mapGL ℝ)) k :=
  CuspForm.restrict (Gamma1_map_le_conj_transGL m u)
    (CuspForm.translate g (transGL ((u : ℝ) / m)))

theorem coe_transForm (m : ℕ) [NeZero m] (g : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) (u : ℤ) :
    ⇑(transForm m g u) = ⇑g ∣[k] transGL ((u : ℝ) / m) := by
  rw [transForm, CuspForm.coe_restrict, CuspForm.coe_translate]

theorem transForm_apply (m : ℕ) [NeZero m] (g : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) (u : ℤ)
    (τ : ℍ) : transForm m g u τ = g (((u : ℝ) / m) +ᵥ τ) := by
  rw [coe_transForm, slash_transGL]

theorem hasSum_transForm (m : ℕ) [NeZero m] (g : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) (u : ℤ)
    (τ : ℍ) :
    HasSum (fun n : ℕ => (qExpansion 1 g).coeff n *
      (Complex.exp (2 * Real.pi * Complex.I * ((u : ℝ) / m : ℝ)) ^ n *
        Function.Periodic.qParam 1 (τ : ℂ) ^ n)) (transForm m g u τ) := by
  have : Fact (IsCusp OnePoint.infty ((Gamma0 N).map (mapGL ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos (TauCeti.one_mem_strictPeriods_Gamma0_map N)⟩
  rw [transForm_apply]
  refine (ModularForm.hasSum_qExpansion g one_pos (TauCeti.one_mem_strictPeriods_Gamma0_map N)
    (((u : ℝ) / m) +ᵥ τ)).congr_fun fun n => ?_
  rw [qParam_vadd, mul_pow]

/-! ### The twist -/

/-- **The twist** `∑_{u mod m} c_u g(τ + u/m)`, a cusp form of level `Γ₁(N m²)`. -/
def twistForm (m : ℕ) [NeZero m] (g : CuspForm ((Gamma0 N).map (mapGL ℝ)) k)
    (c : ZMod m → ℂ) : CuspForm ((Gamma1 (N * m ^ 2)).map (mapGL ℝ)) k :=
  ∑ u : ZMod m, c u • transForm m g (u.val : ℤ)

theorem coe_twistForm (m : ℕ) [NeZero m] (g : CuspForm ((Gamma0 N).map (mapGL ℝ)) k)
    (c : ZMod m → ℂ) :
    ⇑(twistForm m g c) = ∑ u : ZMod m, c u • ⇑(transForm m g (u.val : ℤ)) := by
  rw [twistForm, FunLike.coe_sum]
  exact Finset.sum_congr rfl fun u _ => FunLike.coe_smul _ _

theorem twistForm_apply (m : ℕ) [NeZero m] (g : CuspForm ((Gamma0 N).map (mapGL ℝ)) k)
    (c : ZMod m → ℂ) (τ : ℍ) :
    twistForm m g c τ = ∑ u : ZMod m, c u * transForm m g (u.val : ℤ) τ := by
  rw [coe_twistForm, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]

theorem exp_pow_eq_stdAddChar (m : ℕ) [NeZero m] (u : ZMod m) (n : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (((u.val : ℤ) : ℝ) / m : ℝ)) ^ n =
      ZMod.stdAddChar ((n : ZMod m) * u) := by
  rw [ZMod.stdAddChar_apply,
    show (n : ZMod m) * u = ((n * u.val : ℕ) : ZMod m) by push_cast; rw [ZMod.natCast_zmod_val],
    ZMod.toCircle_natCast, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- **The `q`-expansion of the twist**: `aₙ(∑_u c_u g(· + u/m)) = (∑_u c_u e(nu/m)) aₙ(g)`.
PROVED. -/
theorem qExpansion_twistForm_coeff (m : ℕ) [NeZero m]
    (g : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) (c : ZMod m → ℂ) (n : ℕ) :
    (qExpansion 1 (twistForm m g c)).coeff n =
      (∑ u : ZMod m, c u * ZMod.stdAddChar ((n : ZMod m) * u)) * (qExpansion 1 g).coeff n := by
  have key : ∀ τ : ℍ, HasSum (fun n : ℕ =>
      ((∑ u : ZMod m, c u * ZMod.stdAddChar ((n : ZMod m) * u)) * (qExpansion 1 g).coeff n) •
        Function.Periodic.qParam 1 (τ : ℂ) ^ n) (twistForm m g c τ) := by
    intro τ
    rw [twistForm_apply]
    refine (hasSum_sum (s := Finset.univ) fun u _ =>
      (hasSum_transForm m g (u.val : ℤ) τ).mul_left (c u)).congr_fun fun n => ?_
    rw [smul_eq_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [exp_pow_eq_stdAddChar]
    ring
  exact (ModularFormClass.qExpansion_coeff_unique one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map _) key n).symm

/-! ### Fourier inversion on `ℤ/m` -/

theorem sum_dft_mul_stdAddChar (m : ℕ) [NeZero m] (ψ : ZMod m → ℂ) (n : ZMod m) :
    ∑ u : ZMod m, (m : ℂ)⁻¹ * ZMod.dft ψ u * ZMod.stdAddChar (n * u) = ψ n := by
  have h := congrFun (ZMod.dft_dft ψ) (-n)
  rw [ZMod.dft_apply (ZMod.dft ψ), neg_neg] at h
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have h' : ∑ u : ZMod m, ZMod.dft ψ u * ZMod.stdAddChar (n * u) = (m : ℂ) * ψ n := by
    rw [← smul_eq_mul (a := (m : ℂ)), ← h]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [smul_eq_mul, mul_comm, mul_neg, neg_neg, mul_comm u n]
  calc ∑ u : ZMod m, (m : ℂ)⁻¹ * ZMod.dft ψ u * ZMod.stdAddChar (n * u)
      = (m : ℂ)⁻¹ * ∑ u : ZMod m, ZMod.dft ψ u * ZMod.stdAddChar (n * u) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ => by ring
    _ = ψ n := by rw [h', ← mul_assoc, inv_mul_cancel₀ hm, one_mul]

theorem dft_sq_mul (m : ℕ) [NeZero m] (ψ : ZMod m → ℂ)
    (hψ : ∀ (s : (ZMod m)ˣ) (t : ZMod m), ψ ((s : ZMod m) ^ 2 * t) = ψ t)
    (s : (ZMod m)ˣ) (v : ZMod m) : ZMod.dft ψ ((s : ZMod m) ^ 2 * v) = ZMod.dft ψ v := by
  rw [ZMod.dft_apply, ZMod.dft_apply]
  refine Fintype.sum_equiv (Units.mulLeft (s ^ 2)) _ _ fun j => ?_
  simp only [Units.mulLeft_apply, Units.val_pow_eq_pow_val, hψ s j]
  congr 2
  ring

/-! ### Invariance of the twist under `Γ₀(N m²)` -/

theorem sum_smul_slash (A : GL (Fin 2) ℝ) (hA : 0 < (A : Matrix (Fin 2) (Fin 2) ℝ).det)
    {ι : Type*} (s : Finset ι) (c : ι → ℂ) (F : ι → ℍ → ℂ) :
    (∑ i ∈ s, c i • F i) ∣[k] A = ∑ i ∈ s, c i • (F i ∣[k] A) := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty, SlashAction.zero_slash]
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, SlashAction.add_slash, ih, ModularForm.smul_slash,
      σ_eq_refl_of_det_pos hA, ContinuousAlgEquiv.refl_apply]

theorem slash_transForm_Gamma0 (m : ℕ) [NeZero m] (g : CuspForm ((Gamma0 N).map (mapGL ℝ)) k)
    (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 (N * m ^ 2)) (u u' : ℤ)
    (hu : ((u * γ 1 1 - u' * γ 0 0 : ℤ) : ZMod m) = 0) :
    ⇑(transForm m g u) ∣[k] mapGL ℝ γ = ⇑(transForm m g u') := by
  obtain ⟨c, hc⟩ : ((N * m ^ 2 : ℕ) : ℤ) ∣ γ 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγ)
  obtain ⟨w, hw⟩ : (m : ℤ) ∣ u * γ 1 1 - u' * γ 0 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hu
  have hc' : γ 1 0 = (N : ℤ) * (m : ℤ) ^ 2 * c := by rw [hc]; push_cast; ring
  rw [coe_transForm, coe_transForm, ← SlashAction.slash_mul,
    transGL_mul_mapGL γ N m u u' w c hc' hw, SlashAction.slash_mul,
    SlashInvariantForm.slash_action_eqn g _
      (Subgroup.mem_map_of_mem _ (conjTrans_mem_Gamma0 γ N m u u' w c hc' hw))]

/-- **The twist is invariant under `Γ₀(N m²)`** when `c` is invariant under multiplication by
squares of units. PROVED. -/
theorem twistForm_slash_Gamma0 (m : ℕ) [NeZero m] (g : CuspForm ((Gamma0 N).map (mapGL ℝ)) k)
    (c : ZMod m → ℂ) (hc : ∀ (s : (ZMod m)ˣ) (v : ZMod m), c ((s : ZMod m) ^ 2 * v) = c v)
    (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 (N * m ^ 2)) :
    ⇑(twistForm m g c) ∣[k] mapGL ℝ γ = ⇑(twistForm m g c) := by
  obtain ⟨c₀, hc₀⟩ : ((N * m ^ 2 : ℕ) : ℤ) ∣ γ 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγ)
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have h := Matrix.det_fin_two (γ : Matrix (Fin 2) (Fin 2) ℤ)
    rw [Matrix.SpecialLinearGroup.det_coe] at h
    exact h.symm
  have h10 : ((γ 1 0 : ℤ) : ZMod m) = 0 := by
    rw [hc₀]
    push_cast
    simp
  have had : ((γ 0 0 : ℤ) : ZMod m) * ((γ 1 1 : ℤ) : ZMod m) = 1 := by
    have h1 : ((γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 : ℤ) : ZMod m) = 1 := by rw [hdet, Int.cast_one]
    push_cast at h1
    rw [h10, mul_zero, sub_zero] at h1
    exact h1
  let d : (ZMod m)ˣ :=
    ⟨((γ 1 1 : ℤ) : ZMod m), ((γ 0 0 : ℤ) : ZMod m), by rw [mul_comm]; exact had, had⟩
  have hd : (d : ZMod m) = ((γ 1 1 : ℤ) : ZMod m) := rfl
  have hdetA : 0 < ((mapGL ℝ γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det := by
    rw [mapGL_coe_matrix, Matrix.SpecialLinearGroup.det_coe]
    exact one_pos
  have hstep : ∀ u : ZMod m, ⇑(transForm m g (u.val : ℤ)) ∣[k] mapGL ℝ γ =
      ⇑(transForm m g ((((d : ZMod m) ^ 2 * u).val : ℕ) : ℤ)) := fun u =>
    slash_transForm_Gamma0 m g γ hγ _ _ (by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hd]
      linear_combination (-(u * ((γ 1 1 : ℤ) : ZMod m))) * had)
  rw [coe_twistForm, sum_smul_slash _ hdetA Finset.univ]
  calc ∑ u : ZMod m, c u • (⇑(transForm m g (u.val : ℤ)) ∣[k] mapGL ℝ γ)
      = ∑ u : ZMod m, c ((d : ZMod m) ^ 2 * u) •
          ⇑(transForm m g ((((d : ZMod m) ^ 2 * u).val : ℕ) : ℤ)) :=
        Finset.sum_congr rfl fun u _ => by rw [hstep u, hc d u]
    _ = ∑ v : ZMod m, c v • ⇑(transForm m g (v.val : ℤ)) :=
        Fintype.sum_equiv (Units.mulLeft (d ^ 2)) _ _ fun u => by
          simp only [Units.mulLeft_apply, Units.val_pow_eq_pow_val]

theorem twistForm_mem_cuspFormCharSpace_one (m : ℕ) [NeZero m]
    (g : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) (c : ZMod m → ℂ)
    (hc : ∀ (s : (ZMod m)ˣ) (v : ZMod m), c ((s : ZMod m) ^ 2 * v) = c v) :
    twistForm m g c ∈ cuspFormCharSpace k 1 := by
  rw [mem_cuspFormCharSpace_iff_nebentypus]
  intro γ
  rw [twistForm_slash_Gamma0 m g c hc γ.1 γ.2]
  simp

/-! ### The twist as a cusp form of level `Γ₀(N m²)` -/

/-- **The twist of a cusp form of trivial character.** For `g` a cusp form of weight `k` and
level `Γ₀(N)`, and `ψ : ℤ/m → ℂ` invariant under multiplication by squares of units, there is a
cusp form `h` of level `Γ₀(N m²)` with `aₙ(h) = ψ(n) aₙ(g)` for every `n`. PROVED. -/
theorem exists_cuspForm_twist (N m : ℕ) [NeZero N] [NeZero m] (k : ℤ) (ψ : ZMod m → ℂ)
    (hψ : ∀ (s : (ZMod m)ˣ) (t : ZMod m), ψ ((s : ZMod m) ^ 2 * t) = ψ t)
    (g : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) :
    ∃ h : CuspForm ((Gamma0 (N * m ^ 2)).map (mapGL ℝ)) k,
      ∀ n : ℕ, (qExpansion 1 h).coeff n = ψ (n : ZMod m) * (qExpansion 1 g).coeff n := by
  have : NeZero (N * m ^ 2) := ⟨mul_ne_zero (NeZero.ne N) (pow_ne_zero 2 (NeZero.ne m))⟩
  have hc : ∀ (s : (ZMod m)ˣ) (v : ZMod m),
      (m : ℂ)⁻¹ * ZMod.dft ψ ((s : ZMod m) ^ 2 * v) = (m : ℂ)⁻¹ * ZMod.dft ψ v := fun s v => by
    rw [dft_sq_mul m ψ hψ s v]
  refine ⟨TauCeti.cuspFormCharSpaceOneEquiv (N * m ^ 2) k
    ⟨twistForm m g (fun u => (m : ℂ)⁻¹ * ZMod.dft ψ u),
      twistForm_mem_cuspFormCharSpace_one m g _ hc⟩, fun n => ?_⟩
  rw [congrArg (qExpansion 1) (TauCeti.coe_cuspFormCharSpaceOneEquiv_apply _),
    qExpansion_twistForm_coeff, sum_dft_mul_stdAddChar]

end

end ZInQ.Manuscript.PoleS12.HRankV1.RouteC
