import ZInQKernel.Contrib.OneProof.MsAppFLocal.Cells
import ZInQKernel.Contrib.OneProof.MsAppFLocal.Smooth
import ZInQKernel.Contrib.OneProof.MsAppFLocal.CellVec
import ZInQKernel.Contrib.OneProof.MsAppFLocal.Average
import ZInQKernel.Contrib.OneProof.RC.O12Local.Support

/-!
# The principal series with one ramified character

For an unramified `ν₁` and a `ν₂` of conductor one, the unnormalized principal series
`indAction ν₁ ν₂` over a field of characteristic zero is smooth, admissible, irreducible
and infinite-dimensional, and its cell vector of level one is a nonzero `K₁(p)`-fixed
vector (the newvector of tex 9836).

Irreducibility is proved directly. A nonzero invariant subspace contains a vector whose
restriction to the lower unipotents is nonzero; translating it by a lower unipotent and a
diagonal element makes it constant on `N⁻(pℤ_p)`; the average over `K₁(p)/K(p^N)` of that
translate is then a nonzero multiple of the newvector (Iwahori factorization of `K₁(p)`).
Conversely the newvector generates: its dilates are the cell vectors of every level, and
every vector of level `N` is a finite combination of right translates of the cell vector
of level `N` by representatives of `GL₂(ℤ_p)/K(p^N)`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.MsAppFLocal

open Matrix ZInQ.Manuscript.RC.O12Local

variable {p : ℕ} [Fact p.Prime] {E : Type} [Field E]

section Elementary

theorem princ_lowerU {n : ℕ} {y : ℚ_[p]} (hy : ‖y‖ ≤ ((p : ℝ)⁻¹) ^ n) : princ p n (lowerU p y) := by
  have hp : ((p : ℝ)⁻¹) ^ n ≤ 1 := pow_le_one₀ (by positivity)
    (inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [lowerU, hy.trans hp]
  · simp [lowerU, det_fin_two]
  · have hy' : ‖y‖ ≤ ((p : ℝ) ^ n)⁻¹ := by rwa [inv_pow] at hy
    intro i j
    fin_cases i <;> fin_cases j <;> simp [lowerU, hy']

theorem princ_upper_one {n : ℕ} {x : ℚ_[p]} (hx : ‖x‖ ≤ ((p : ℝ)⁻¹) ^ n) :
    princ p n (upper 1 1 x) := by
  have hp : ((p : ℝ)⁻¹) ^ n ≤ 1 := pow_le_one₀ (by positivity)
    (inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [upper, hx.trans hp]
  · simp [upper, det_fin_two]
  · have hx' : ‖x‖ ≤ ((p : ℝ) ^ n)⁻¹ := by rwa [inv_pow] at hx
    intro i j
    fin_cases i <;> fin_cases j <;> simp [upper, hx']

theorem lowerU_mul_lowerU (y t : ℚ_[p]) : lowerU p y * lowerU p t = lowerU p (y + t) := by
  apply GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [lowerU, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

theorem lowerU_mul_diag (z : ℚ_[p]) (s : ℚ_[p]ˣ) :
    lowerU p z * upper s 1 0 = upper s 1 0 * lowerU p (z * s) := by
  apply GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [lowerU, upper, Matrix.mul_apply, Fin.sum_univ_two]

theorem inCell_lowerU_iff (n : ℕ) (y : ℚ_[p]) :
    InCell p n (lowerU p y) ↔ ‖y‖ ≤ ((p : ℝ)⁻¹) ^ n := by
  simp [InCell, lowerU]

theorem norm_p_pow (n : ℕ) : ‖((p : ℚ_[p]) ^ n)‖ = ((p : ℝ)⁻¹) ^ n := by
  rw [norm_pow, Padic.norm_p, inv_pow]

theorem one_inCell (n : ℕ) : InCell p n 1 := by
  simp [InCell]

/-- On `GL₂(ℤ_p)` the level-`n` cell is the lower-left congruence `|c| ≤ p^{-n}`. -/
theorem inCell_iff_of_integral {n : ℕ} (hn : 1 ≤ n) {x : GL (Fin 2) ℚ_[p]} (hx : atK1 p 0 x) :
    InCell p n x ↔ ‖(x : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0‖ ≤ ((p : ℝ)⁻¹) ^ n := by
  obtain ⟨hint, hdet, -⟩ := hx
  have hpn : ((p : ℝ)⁻¹) ^ n < 1 := pow_lt_one₀ (by positivity)
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)) (by omega)
  constructor
  · rintro ⟨-, h⟩
    exact h.trans (mul_le_of_le_one_right (by positivity) (hint 1 1))
  · intro h
    have hd : ‖(x : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1‖ = 1 := by
      apply le_antisymm (hint 1 1)
      by_contra! hlt
      have h1 : ‖(x : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 0 * (x : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1‖ < 1 := by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hint 0 0)).trans_lt hlt
      have h2 : ‖(x : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 1 * (x : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0‖ < 1 := by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hint 0 1)).trans_lt (h.trans_lt hpn)
      have : ‖(x : Matrix (Fin 2) (Fin 2) ℚ_[p]).det‖ < 1 := by
        rw [det_fin_two, sub_eq_add_neg]
        exact (Padic.nonarchimedean _ _).trans_lt (by simpa using max_lt h1 h2)
      exact this.ne hdet
    refine ⟨fun h0 => by simp [h0] at hd, by rwa [hd, mul_one]⟩

theorem inCell_mul_of_integral {n : ℕ} (hn : 1 ≤ n) {x y : GL (Fin 2) ℚ_[p]} (hx : atK1 p 0 x)
    (hy : atK1 p 0 y) (hcx : InCell p n x) (hcy : InCell p n y) : InCell p n (x * y) := by
  rw [inCell_iff_of_integral hn (atK1_zero_mul hx hy)]
  rw [inCell_iff_of_integral hn hx] at hcx
  rw [inCell_iff_of_integral hn hy] at hcy
  have e : ((x * y : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0 =
      (x : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0 * (y : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 0 +
        (x : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 * (y : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [e]
  refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hy.1 0 0)).trans hcx
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hx.1 1 1)).trans hcy

theorem inCell_inv_of_integral {n : ℕ} (hn : 1 ≤ n) {x : GL (Fin 2) ℚ_[p]} (hx : atK1 p 0 x)
    (hcx : InCell p n x) : InCell p n x⁻¹ := by
  rw [inCell_iff_of_integral hn (atK1_zero_inv hx)]
  rw [inCell_iff_of_integral hn hx] at hcx
  have hdet := hx.2.1
  have e : ((x⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0 =
      -((x : Matrix (Fin 2) (Fin 2) ℚ_[p]).det)⁻¹ * (x : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0 := by
    rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.adjugate_fin_two]
    simp [Ring.inverse_eq_inv']
  rw [e, norm_mul, norm_neg, norm_inv, hdet, inv_one, one_mul]
  exact hcx

end Elementary

variable {ν₁ ν₂ : LocalCharacter p E}


/-- Every vector of the principal series is invariant under a principal congruence
subgroup. -/
theorem indSpace_smooth (f : (indSpace p E ν₁ ν₂)) : ∃ n, ∀ g h, princ p n h → f.1 (g * h) = f.1 g := by
  obtain ⟨n, hn⟩ := uniform_of_isLocallyConstant f.1 (indSpace_locallyConstant f)
  refine ⟨n, fun g h hh => ?_⟩
  obtain ⟨a, d, x, k, hk, rfl⟩ := iwasawa g
  rw [mul_assoc, indSpace_covariant f a d x (k * h), indSpace_covariant f a d x k, hn k hk h hh]

theorem indSpace_smooth_ge (f : (indSpace p E ν₁ ν₂)) (m : ℕ) :
    ∃ n, m ≤ n ∧ ∀ g h, princ p n h → f.1 (g * h) = f.1 g := by
  obtain ⟨n, hn⟩ := indSpace_smooth f
  exact ⟨max n m, le_max_right _ _, fun g h hh => hn g h (princ_mono (le_max_left _ _) hh)⟩

theorem indAction_fix_of {f : (indSpace p E ν₁ ν₂)} {n : ℕ} (hf : ∀ g h, princ p n h → f.1 (g * h) = f.1 g)
    {h : GL (Fin 2) ℚ_[p]} (hh : princ p n h) : (indAction ν₁ ν₂) h f = f :=
  Subtype.ext (funext fun g => hf g h hh)

/-- The vectors fixed by the principal congruence subgroup of level `p^n`. -/
def princSpace (n : ℕ) : Submodule E (indSpace p E ν₁ ν₂) where
  carrier := {f | ∀ g, princ p n g → (indAction ν₁ ν₂) g f = f}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw g hg
    rw [map_add, hv g hg, hw g hg]
  smul_mem' := by
    intro c v hv g hg
    rw [map_smul, hv g hg]

variable [CharZero E] (hν₁ : charTrivialAt p ν₁ 0) (hν₂ : charConductor p ν₂ 1)
include hν₁ hν₂

/-- The cell vector of level `n ≥ 1` as a vector of the principal series. -/
def cellVecV (n : ℕ) (hn : 1 ≤ n) : (indSpace p E ν₁ ν₂) :=
  ⟨cellVec p E ν₁ ν₂ n,
    isLocallyConstant_of_princ _ n (fun g h hh => cellVec_princ hν₁ hν₂.1 hn g h hh),
    cellVec_covariant n⟩

/-- **The newvector** (tex 9836): supported on `B K₀(p)`, value one at the identity. -/
def newvec : (indSpace p E ν₁ ν₂) := cellVecV hν₁ hν₂ 1 le_rfl

theorem newvec_apply (g : GL (Fin 2) ℚ_[p]) :
    (newvec hν₁ hν₂ : (indSpace p E ν₁ ν₂)).1 g = cellVec p E ν₁ ν₂ 1 g := rfl

theorem newvec_fixed : newvec hν₁ hν₂ ∈ levelSpace p (indAction ν₁ ν₂) 1 := fun k hk =>
  Subtype.ext (funext fun x => cellVec_K1 hν₁ hν₂.1 x k hk)

theorem newvec_one : (newvec hν₁ hν₂ : (indSpace p E ν₁ ν₂)).1 1 = 1 := cellVec_one 1

theorem newvec_ne_zero : newvec hν₁ hν₂ ≠ 0 := by
  intro h
  have := newvec_one hν₁ hν₂
  rw [h] at this
  exact zero_ne_one this

omit hν₁ hν₂ in
/-- **Admissibility.** -/
theorem princSpace_finiteDimensional (n : ℕ) :
    FiniteDimensional E (princSpace (ν₁ := ν₁) (ν₂ := ν₂) n) := by
  classical
  obtain ⟨R, hR, hcover⟩ := finite_reps (p := p) n
  let L : princSpace (ν₁ := ν₁) (ν₂ := ν₂) n →ₗ[E] (↥R → E) :=
    { toFun := fun f r => (f : (indSpace p E ν₁ ν₂)).1 (r : GL (Fin 2) ℚ_[p])
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
  have hL : ∀ f, L f = 0 → f = 0 := by
    intro f hf
    apply Subtype.ext
    apply Subtype.ext
    funext g
    obtain ⟨a, d, x, k, hk, rfl⟩ := iwasawa g
    obtain ⟨r, hr, h, hh, rfl⟩ := hcover k hk
    have hfr : (f : (indSpace p E ν₁ ν₂)).1 r = 0 := congrFun hf ⟨r, hr⟩
    have hfix := congrArg (fun w : (indSpace p E ν₁ ν₂) => w.1 r) (f.2 h hh)
    simp only [indAction_apply] at hfix
    change (f : (indSpace p E ν₁ ν₂)).1 (upper a d x * (r * h)) = 0
    rw [indSpace_covariant (f : (indSpace p E ν₁ ν₂)) a d x (r * h), hfix, hfr, mul_zero]
  have hinj : Function.Injective L := by
    intro f₁ f₂ h12
    have h0 : L (f₁ - f₂) = 0 := by
      funext r
      change (f₁ : (indSpace p E ν₁ ν₂)).1 r - (f₂ : (indSpace p E ν₁ ν₂)).1 r = 0
      rw [show (f₁ : (indSpace p E ν₁ ν₂)).1 r = (f₂ : (indSpace p E ν₁ ν₂)).1 r from congrFun h12 r, sub_self]
    exact sub_eq_zero.mp (hL _ h0)
  exact Module.Finite.of_injective L hinj

/-- **Infinite dimension.** -/
theorem indSpace_not_finiteDimensional : ¬ FiniteDimensional E (indSpace p E ν₁ ν₂) := by
  classical
  intro hfin
  let b := Module.finBasis E (indSpace p E ν₁ ν₂)
  choose n hn using fun i => indSpace_smooth (b i)
  let N := Finset.univ.sup n
  have hall : ∀ f : (indSpace p E ν₁ ν₂), f ∈ princSpace (ν₁ := ν₁) (ν₂ := ν₂) N := by
    intro f
    have hspan : Submodule.span E (Set.range b) ≤ princSpace (ν₁ := ν₁) (ν₂ := ν₂) N := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩ g hg
      exact indAction_fix_of (hn i) (princ_mono (Finset.le_sup (Finset.mem_univ i)) hg)
    exact hspan (b.span_eq ▸ Submodule.mem_top)
  let e := cellVecV hν₁ hν₂ (N + 1) (by omega)
  have hfix := congrArg (fun w : (indSpace p E ν₁ ν₂) => w.1 1)
    (hall e (lowerU p ((p : ℚ_[p]) ^ N)) (princ_lowerU (norm_p_pow N).le))
  simp only [indAction_apply, one_mul] at hfix
  change cellVec p E ν₁ ν₂ (N + 1) (lowerU p ((p : ℚ_[p]) ^ N)) = cellVec p E ν₁ ν₂ (N + 1) 1 at hfix
  rw [cellVec_one, cellVec_of_not_inCell] at hfix
  · exact zero_ne_one hfix
  · rw [inCell_lowerU_iff, norm_p_pow]
    intro h
    have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have : ((p : ℝ)⁻¹) ^ (N + 1) < ((p : ℝ)⁻¹) ^ N :=
      pow_lt_pow_right_of_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hp) (by omega)
    linarith

/-- A `K₁(p)`-fixed vector vanishing at the identity is zero. -/
theorem eq_zero_of_fixed_of_one {w : (indSpace p E ν₁ ν₂)} (hw : w ∈ levelSpace p (indAction ν₁ ν₂) 1) (h1 : w.1 1 = 0) : w = 0 := by
  apply Subtype.ext
  funext g
  exact (canonicalModel ν₁ ν₂).support_and_evaluation (fun _ _ => rfl) hν₂ hw g (Or.inr h1)

/-- A `K₁(p)`-fixed vector is its value at the identity times the newvector. -/
theorem fixed_eq_smul_newvec {w : (indSpace p E ν₁ ν₂)} (hw : w ∈ levelSpace p (indAction ν₁ ν₂) 1) :
    w = w.1 1 • newvec hν₁ hν₂ := by
  have h := eq_zero_of_fixed_of_one hν₁ hν₂
    (Submodule.sub_mem _ hw (Submodule.smul_mem _ (w.1 1) (newvec_fixed hν₁ hν₂)))
    (by
      change w.1 1 - w.1 1 * (newvec hν₁ hν₂ : (indSpace p E ν₁ ν₂)).1 1 = 0
      rw [newvec_one, mul_one, sub_self])
  exact sub_eq_zero.mp h

/-- **Every nonzero invariant subspace contains the newvector.** -/
theorem newvec_mem_of_invariant (W : Submodule E (indSpace p E ν₁ ν₂)) (hW : ∀ g, ∀ x ∈ W, (indAction ν₁ ν₂) g x ∈ W)
    (hne : W ≠ ⊥) : newvec hν₁ hν₂ ∈ W := by
  classical
  obtain ⟨f, hfW, hf0⟩ := (Submodule.ne_bot_iff W).mp hne
  obtain ⟨n, hn⟩ := indSpace_smooth f
  -- a lower unipotent where `f` does not vanish
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, f.1 (lowerU p y₀) ≠ 0 := by
    by_contra! hall
    apply hf0
    have hcell : ∀ g : GL (Fin 2) ℚ_[p], (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 ≠ 0 → f.1 g = 0 := by
      intro g hg
      obtain ⟨a, d, x, he⟩ := factor_in_cell g hg
      rw [he, indSpace_covariant f a d x, hall, mul_zero]
    apply Subtype.ext
    funext g
    change f.1 g = 0
    by_cases hg : (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 = 0
    · have hc : (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0 ≠ 0 := by
        intro hc
        apply det_ne_zero_GL p g
        rw [det_fin_two, hc, hg]
        ring
      rw [← hn g (upper 1 1 ((p : ℚ_[p]) ^ n)) (princ_upper_one (norm_p_pow n).le)]
      apply hcell
      have e : ((g * upper 1 1 ((p : ℚ_[p]) ^ n) : GL (Fin 2) ℚ_[p]) :
          Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 =
          (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0 * (p : ℚ_[p]) ^ n +
            (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 := by
        simp [upper, Matrix.mul_apply, Fin.sum_univ_two]
      rw [e, hg, add_zero]
      exact mul_ne_zero hc (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
    · exact hcell g hg
  set v := f.1 (lowerU p y₀)
  have hloc : ∀ y, ‖y - y₀‖ ≤ ((p : ℝ)⁻¹) ^ n → f.1 (lowerU p y) = v := by
    intro y hy
    have := hn (lowerU p y₀) (lowerU p (y - y₀)) (princ_lowerU hy)
    rwa [lowerU_mul_lowerU, add_sub_cancel] at this
  -- translate so that the vector is constant on `N⁻(pℤ_p)`
  let s : ℚ_[p]ˣ := uniformizer p ^ ((n : ℤ) - 1)
  have hs : ‖(s : ℚ_[p])‖ = ((p : ℝ)⁻¹) ^ n * p := by
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    simp only [s, Units.val_zpow_eq_zpow_val, uniformizer, Units.val_mk0, norm_zpow, Padic.norm_p]
    rw [zpow_sub₀ (inv_ne_zero hp0), zpow_one, zpow_natCast, div_eq_mul_inv, inv_inv]
  let t : ℚ_[p] := y₀ / s
  let F : (indSpace p E ν₁ ν₂) := (indAction ν₁ ν₂) (lowerU p t * upper s 1 0) f
  have hFW : F ∈ W := hW _ f hfW
  have hFlow : ∀ y : ℚ_[p], ‖y‖ ≤ (p : ℝ)⁻¹ → F.1 (lowerU p y) = (ν₁ s : E) * v := by
    intro y hy
    change f.1 (lowerU p y * (lowerU p t * upper s 1 0)) = _
    rw [← mul_assoc, lowerU_mul_lowerU, lowerU_mul_diag, indSpace_covariant f s 1 0,
      map_one, Units.val_one, mul_one]
    congr 1
    apply hloc
    have he : (y + t) * s - y₀ = y * s := by
      simp only [t]
      field_simp
      ring
    rw [he, norm_mul, hs]
    calc ‖y‖ * (((p : ℝ)⁻¹) ^ n * p) ≤ (p : ℝ)⁻¹ * (((p : ℝ)⁻¹) ^ n * p) :=
          mul_le_mul_of_nonneg_right hy (by positivity)
      _ = ((p : ℝ)⁻¹) ^ n := by
          have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
          field_simp
  -- average over `K₁(p) / K(p^N)`
  obtain ⟨N, hN1, hNF⟩ := indSpace_smooth_ge F 1
  obtain ⟨S, hSne, hSK, hSavg⟩ := k1_average (p := p) N hN1
  let P : (indSpace p E ν₁ ν₂) := ∑ σ ∈ S, (indAction ν₁ ν₂) σ F
  have hPW : P ∈ W := Submodule.sum_mem _ fun σ _ => hW σ F hFW
  have hPfix : P ∈ levelSpace p (indAction ν₁ ν₂) 1 := hSavg (indAction ν₁ ν₂) F fun h hh => indAction_fix_of hNF hh
  have hval : ∀ σ ∈ S, F.1 σ = (ν₁ s : E) * v := by
    intro σ hσ
    obtain ⟨a, d, x, y, ha, hd, -, hy, he⟩ := k1_factor (hSK σ hσ)
    rw [he, indSpace_covariant F a d x, hν₁ a ⟨ha, Or.inl rfl⟩, hν₂.1 d hd, hFlow y hy]
    simp
  have hP1 : P.1 1 = (S.card : E) * ((ν₁ s : E) * v) := by
    change (∑ σ ∈ S, (indAction ν₁ ν₂) σ F : (indSpace p E ν₁ ν₂)).1 1 = _
    rw [Submodule.coe_sum, Finset.sum_apply]
    simp only [indAction_apply, one_mul]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
  have hP1ne : P.1 1 ≠ 0 := by
    rw [hP1]
    refine mul_ne_zero (Nat.cast_ne_zero.mpr hSne.card_pos.ne') (mul_ne_zero (ν₁ s).ne_zero hy₀)
  have hPeq := fixed_eq_smul_newvec hν₁ hν₂ hPfix
  set c := P.1 1 with hc
  have : newvec hν₁ hν₂ = c⁻¹ • P := by
    rw [hPeq, smul_smul, inv_mul_cancel₀ hP1ne, one_smul]
  rw [this]
  exact W.smul_mem _ hPW

/-- The cell vector of level `n` is a dilate of the newvector. -/
theorem cellVecV_eq_dilate (n : ℕ) (hn : 1 ≤ n) :
    cellVecV hν₁ hν₂ n hn = (ν₁ (uniformizer p ^ (1 - (n : ℤ))) : E)⁻¹ •
      (indAction ν₁ ν₂) (upper (uniformizer p ^ (1 - (n : ℤ))) 1 0) (newvec hν₁ hν₂) := by
  apply Subtype.ext
  funext g
  change cellVec p E ν₁ ν₂ n g = (ν₁ (uniformizer p ^ (1 - (n : ℤ))) : E)⁻¹ *
    cellVec p E ν₁ ν₂ 1 (g * upper (uniformizer p ^ (1 - (n : ℤ))) 1 0)
  rw [cellVec_dilate n hn, ← mul_assoc, inv_mul_cancel₀ (Units.ne_zero _), one_mul]

open Classical in
/-- The value of the level-`N` cell vector at a translate, against a vector of level `N`. -/
theorem cell_value {N : ℕ} (hN : 1 ≤ N) {f : (indSpace p E ν₁ ν₂)} (hf : ∀ g h, princ p N h → f.1 (g * h) = f.1 g)
    {r r₀ : GL (Fin 2) ℚ_[p]} (hr : atK1 p 0 r) (hr₀ : atK1 p 0 r₀) :
    f.1 r * cellVec p E ν₁ ν₂ N (r₀ * r⁻¹) =
      if InCell p N (r₀ * r⁻¹) then f.1 r₀ else 0 := by
  classical
  split_ifs with hc
  · have hint : atK1 p 0 (r₀ * r⁻¹) := atK1_zero_mul hr₀ (atK1_zero_inv hr)
    obtain ⟨a, d, x, he⟩ := factor_in_cell (r₀ * r⁻¹) hc.1
    set y := ((r₀ * r⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0 /
      ((r₀ * r⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1
    have hy : ‖y‖ ≤ ((p : ℝ)⁻¹) ^ N := by
      rw [norm_div]
      exact div_le_of_le_mul₀ (norm_nonneg _) (by positivity) (by simpa [mul_comm] using hc.2)
    have hcv : cellVec p E ν₁ ν₂ N (r₀ * r⁻¹) = (ν₁ a : E) * (ν₂ d : E) := by
      rw [he, cellVec_covariant N a d x, cellVec_lowerU hy, mul_one]
    have hr₀e : r₀ = upper a d x * (r * (r⁻¹ * lowerU p y * r)) := by
      have h0 : r₀ = (r₀ * r⁻¹) * r := by group
      rw [h0, he]
      group
    rw [hcv, hr₀e, indSpace_covariant f a d x,
      hf r _ (by simpa using princ_conj (atK1_zero_inv hr) (princ_lowerU (n := N) hy))]
    ring
  · rw [cellVec_of_not_inCell hc, mul_zero]

/-- **The newvector generates the principal series.** -/
theorem mem_of_newvec_mem (W : Submodule E (indSpace p E ν₁ ν₂)) (hW : ∀ g, ∀ x ∈ W, (indAction ν₁ ν₂) g x ∈ W)
    (h0 : newvec hν₁ hν₂ ∈ W) (f : (indSpace p E ν₁ ν₂)) : f ∈ W := by
  classical
  obtain ⟨N, hN, hf⟩ := indSpace_smooth_ge f 1
  have heN : cellVecV hν₁ hν₂ N hN ∈ W := by
    rw [cellVecV_eq_dilate]
    exact W.smul_mem _ (hW _ _ h0)
  obtain ⟨R, hR, hcover⟩ := finite_reps (p := p) N
  let m : GL (Fin 2) ℚ_[p] → ℕ := fun r => (R.filter fun r' => InCell p N (r' * r⁻¹)).card
  have hm : ∀ r ∈ R, (m r : E) ≠ 0 := by
    intro r hr
    apply Nat.cast_ne_zero.mpr
    apply (Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, by simpa using one_inCell N⟩⟩).ne'
  have hdecomp : f = ∑ r ∈ R, (f.1 r * (m r : E)⁻¹) • (indAction ν₁ ν₂) r⁻¹ (cellVecV hν₁ hν₂ N hN) := by
    apply Subtype.ext
    funext g
    rw [Submodule.coe_sum, Finset.sum_apply]
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, indAction_apply]
    change f.1 g = ∑ r ∈ R, f.1 r * (m r : E)⁻¹ * cellVec p E ν₁ ν₂ N (g * r⁻¹)
    obtain ⟨a, d, x, k, hk, rfl⟩ := iwasawa g
    obtain ⟨r₀, hr₀, h, hh, rfl⟩ := hcover k hk
    have hterm : ∀ r ∈ R, f.1 r * (m r : E)⁻¹ * cellVec p E ν₁ ν₂ N (upper a d x * (r₀ * h) * r⁻¹) =
        (ν₁ a : E) * (ν₂ d : E) * ((m r : E)⁻¹ * (if InCell p N (r₀ * r⁻¹) then f.1 r₀ else 0)) := by
      intro r hr
      have e : upper a d x * (r₀ * h) * r⁻¹ = upper a d x * ((r₀ * r⁻¹) * (r * h * r⁻¹)) := by group
      rw [e, cellVec_covariant N a d x, cellVec_princ hν₁ hν₂.1 hN _ _ (princ_conj (hR r hr) hh),
        ← cell_value hν₁ hν₂ hN hf (hR r hr) (hR r₀ hr₀)]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, indSpace_covariant f a d x, hf r₀ h hh]
    congr 1
    -- the members of the class of `r₀` all have the same multiplicity
    have hinv : ∀ r ∈ R, InCell p N (r₀ * r⁻¹) → InCell p N (r * r₀⁻¹) := by
      intro r hr hc
      simpa [_root_.mul_inv_rev] using
        inCell_inv_of_integral hN (atK1_zero_mul (hR r₀ hr₀) (atK1_zero_inv (hR r hr))) hc
    have hinv' : ∀ r ∈ R, InCell p N (r * r₀⁻¹) → InCell p N (r₀ * r⁻¹) := by
      intro r hr hc
      simpa [_root_.mul_inv_rev] using
        inCell_inv_of_integral hN (atK1_zero_mul (hR r hr) (atK1_zero_inv (hR r₀ hr₀))) hc
    have hclass : ∀ r ∈ R, InCell p N (r₀ * r⁻¹) → m r = m r₀ := by
      intro r hr hc
      apply congrArg Finset.card
      apply Finset.filter_congr
      intro r' hr'
      constructor
      · intro h'
        have := inCell_mul_of_integral hN (atK1_zero_mul (hR r' hr') (atK1_zero_inv (hR r hr)))
          (atK1_zero_mul (hR r hr) (atK1_zero_inv (hR r₀ hr₀))) h' (hinv r hr hc)
        simpa [mul_assoc] using this
      · intro h'
        have := inCell_mul_of_integral hN (atK1_zero_mul (hR r' hr') (atK1_zero_inv (hR r₀ hr₀)))
          (atK1_zero_mul (hR r₀ hr₀) (atK1_zero_inv (hR r hr))) h' hc
        simpa [mul_assoc] using this
    have hcard : (R.filter fun r => InCell p N (r₀ * r⁻¹)).card = m r₀ := by
      apply congrArg Finset.card
      exact Finset.filter_congr fun r hr => ⟨hinv r hr, hinv' r hr⟩
    have h1 : ∑ r ∈ R.filter (fun r => InCell p N (r₀ * r⁻¹)),
        (m r : E)⁻¹ * (if InCell p N (r₀ * r⁻¹) then f.1 r₀ else 0) =
        ∑ r ∈ R.filter (fun r => InCell p N (r₀ * r⁻¹)), (m r₀ : E)⁻¹ * f.1 r₀ :=
      Finset.sum_congr rfl fun r hr => by
        obtain ⟨hrR, hP⟩ := Finset.mem_filter.mp hr
        rw [if_pos hP, hclass r hrR hP]
    have h2 : ∑ r ∈ R.filter (fun r => ¬ InCell p N (r₀ * r⁻¹)),
        (m r : E)⁻¹ * (if InCell p N (r₀ * r⁻¹) then f.1 r₀ else 0) = 0 :=
      Finset.sum_eq_zero fun r hr => by rw [if_neg (Finset.mem_filter.mp hr).2, mul_zero]
    rw [← Finset.sum_filter_add_sum_filter_not R (fun r => InCell p N (r₀ * r⁻¹)), h1, h2,
      add_zero, Finset.sum_const, nsmul_eq_mul, hcard, ← mul_assoc, mul_inv_cancel₀ (hm r₀ hr₀),
      one_mul]
  rw [hdecomp]
  exact Submodule.sum_mem _ fun r _ => W.smul_mem _ (hW _ _ heN)

/-- **Irreducibility of the principal series.** -/
theorem indAction_irreducible (W : Submodule E (indSpace p E ν₁ ν₂)) (hW : ∀ g, ∀ x ∈ W, (indAction ν₁ ν₂) g x ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases hne : W = ⊥
  · exact Or.inl hne
  · exact Or.inr (eq_top_iff.mpr fun f _ =>
      mem_of_newvec_mem hν₁ hν₂ W hW (newvec_mem_of_invariant hν₁ hν₂ W hW hne) f)

theorem indSpace_nontrivial : Nontrivial (indSpace p E ν₁ ν₂) :=
  ⟨⟨newvec hν₁ hν₂, 0, newvec_ne_zero hν₁ hν₂⟩⟩

end ZInQ.Manuscript.RC.MsAppFLocal
