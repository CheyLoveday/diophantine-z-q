import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Multiplier
import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Ternary.RationalScale
import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Ternary.ClassCoeff

/-!
# The theta series of one class

Let `Q(y) = y₀² + ell y₁² + ell y₂²`, let `L ≥ 1`, and let `W : ℤ³ → ℂ` be periodic modulo `Mp`
with `L ∣ Mp`. With `t₁ = Mp/L` and `t₂ = t₃ = ell Mp/L`, the weight
`F(ρ) = [L ∣ Q(ρ)] W(ρ)` on `(ℤ/Mp)³` gives (`classTheta`)

  `Θ(τ) = ∑_{y ∈ ℤ³, L ∣ Q(y)} W(y) e(Q(y) τ / L)` (`hasSum_classTheta`).

`hasQSeries_of_lattice` regroups an absolutely summable lattice series supported on `L ∣ Q(y)`
into `∑_{n ≥ 0} (∑_{Q(y) = L n} G(y)) qⁿ`. If `W(n y) = α(n) W(y)` for all natural `n` coprime to
`Mp`, then for `γ ∈ Γ₀(4 Mp t₁ t₂ t₃)` with `d > 0`, `classTheta_transform` gives
`Θ(γτ) = (L/d) α((d mod Mp).val) j(γ, τ)³ Θ(τ)`.
-/

noncomputable section

open Complex
open scoped MatrixGroups UpperHalfPlane

namespace ZInQ.Contrib.OneProof.Ms3HalfWeight.Ternary

open ZInQ.Contrib.OneProof.Ms3HalfWeight
open ZInQ.Contrib.OneProof.Ms7Mx.R2

theorem eC_natCast_mul_eq_qH (n : ℕ) (τ : ℍ) : eC (n * (τ : ℂ)) = qH τ ^ n := by
  unfold eC qH Function.Periodic.qParam
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

variable (ell L Mp : ℕ) [NeZero Mp]

/-- The residues of `ρ ∈ (ℤ/Mp)³` as integers. -/
def vals (ρ : ZMod Mp × ZMod Mp × ZMod Mp) : ℤ × ℤ × ℤ :=
  ((ρ.1.val : ℤ), (ρ.2.1.val : ℤ), (ρ.2.2.val : ℤ))

/-- The weight `[L ∣ Q(ρ)] W(ρ)` on `(ℤ/Mp)³`. -/
def classF (W : ℤ × ℤ × ℤ → ℂ) (ρ : ZMod Mp × ZMod Mp × ZMod Mp) : ℂ :=
  if (L : ℤ) ∣ qform ell (vals Mp ρ) then W (vals Mp ρ) else 0

/-- The theta series of one class. -/
def classTheta (W : ℤ × ℤ × ℤ → ℂ) (τ : ℂ) : ℂ :=
  thetaTR (M := Mp) (Mp / L) (ell * (Mp / L)) (ell * (Mp / L)) (classF ell L Mp W) τ

variable {ell L Mp}

omit [NeZero Mp] in
theorem qform_add_smul (y y' : ℤ × ℤ × ℤ) :
    qform ell (y + (Mp : ℤ) • y') ≡ qform ell y [ZMOD Mp] := by
  apply Int.ModEq.symm
  apply (Int.modEq_iff_dvd).2
  refine ⟨2 * (y.1 * y'.1 + ell * y.2.1 * y'.2.1 + ell * y.2.2 * y'.2.2) +
    Mp * (y'.1 ^ 2 + ell * y'.2.1 ^ 2 + ell * y'.2.2 ^ 2), ?_⟩
  simp only [qform, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem vals_cast (y : ℤ × ℤ × ℤ) : ∃ y' : ℤ × ℤ × ℤ,
    y = vals Mp ((y.1 : ZMod Mp), (y.2.1 : ZMod Mp), (y.2.2 : ZMod Mp)) + (Mp : ℤ) • y' := by
  refine ⟨(y.1 / (Mp : ℤ), y.2.1 / (Mp : ℤ), y.2.2 / (Mp : ℤ)), ?_⟩
  simp only [vals, ZMod.val_intCast]
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    linarith [Int.mul_ediv_add_emod y.1 Mp, Int.mul_ediv_add_emod y.2.1 Mp,
      Int.mul_ediv_add_emod y.2.2 Mp]

theorem classF_cast (hL : L ∣ Mp) (W : ℤ × ℤ × ℤ → ℂ)
    (hW : ∀ y y' : ℤ × ℤ × ℤ, W (y + (Mp : ℤ) • y') = W y) (y : ℤ × ℤ × ℤ) :
    classF ell L Mp W ((y.1 : ZMod Mp), (y.2.1 : ZMod Mp), (y.2.2 : ZMod Mp)) =
      if (L : ℤ) ∣ qform ell y then W y else 0 := by
  obtain ⟨y', hy'⟩ := vals_cast (Mp := Mp) y
  unfold classF
  set v := vals Mp ((y.1 : ZMod Mp), (y.2.1 : ZMod Mp), (y.2.2 : ZMod Mp))
  have hq : qform ell y ≡ qform ell v [ZMOD L] := by
    rw [hy']
    exact Int.ModEq.of_dvd (Int.natCast_dvd_natCast.2 hL) (qform_add_smul v y')
  have hdiv : ((L : ℤ) ∣ qform ell v) ↔ ((L : ℤ) ∣ qform ell y) :=
    (Int.ModEq.dvd_iff hq).symm
  have hWv : W y = W v := by rw [hy', hW]
  by_cases h : (L : ℤ) ∣ qform ell y
  · rw [ite_eq_left (hdiv.2 h), ite_eq_left h, hWv]
  · rw [ite_eq_right (fun h' => h (hdiv.1 h')), ite_eq_right h]

/-- **The lattice series of one class.** -/
theorem hasSum_classTheta (hell : 0 < ell) (hL : 0 < L) (hLM : L ∣ Mp) (W : ℤ × ℤ × ℤ → ℂ)
    (hW : ∀ y y' : ℤ × ℤ × ℤ, W (y + (Mp : ℤ) • y') = W y) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun y : ℤ × ℤ × ℤ => (if (L : ℤ) ∣ qform ell y then W y else 0) *
      eC ((qform ell y : ℂ) * τ / L)) (classTheta ell L Mp W τ) := by
  have hMp : 0 < Mp := Nat.pos_of_ne_zero (NeZero.ne Mp)
  have ht : 0 < Mp / L := Nat.div_pos (Nat.le_of_dvd hMp hLM) hL
  have h := hasSum_thetaTR (M := Mp) ht (Nat.mul_pos hell ht) (Nat.mul_pos hell ht)
    (classF ell L Mp W) hτ
  unfold classTheta
  convert h using 1
  funext y
  rw [classF_cast hLM W hW y]
  congr 1
  obtain ⟨s, hs⟩ := hLM
  have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hs0 : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · rw [h0, mul_zero] at hs; exact absurd hs (NeZero.ne Mp)
    · exact h0
  have hdiv : Mp / L = s := by rw [hs]; exact Nat.mul_div_cancel_left s hL
  rw [hdiv, hs]
  unfold qform
  push_cast
  have hs0' : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  field_simp

omit [NeZero Mp] in
theorem qform_nonneg (hell : 0 < ell) (y : ℤ × ℤ × ℤ) : 0 ≤ qform ell y := by
  unfold qform; positivity

/-- **Regrouping a lattice series by the value of `Q / L`.** -/
theorem hasQSeries_of_lattice (hell : 0 < ell) (hL : 0 < L) (G : ℤ × ℤ × ℤ → ℂ)
    (hG : ∀ y, G y ≠ 0 → (L : ℤ) ∣ qform ell y) (f : ℍ → ℂ)
    (hsum : ∀ τ : ℍ, HasSum (fun y => G y * eC ((qform ell y : ℂ) * τ / L)) (f τ))
    (hnorm : ∀ τ : ℍ, Summable (fun y => ‖G y * eC ((qform ell y : ℂ) * τ / L)‖)) :
    HasQSeries f (fun n => ∑ᶠ (y : ℤ × ℤ × ℤ) (_ : y ∈ {y | qform ell y = L * n}), G y) := by
  classical
  intro τ
  set g : ℤ × ℤ × ℤ → ℕ := fun y => (qform ell y / L).toNat with hg
  set term : ℤ × ℤ × ℤ → ℂ := fun y => G y * eC ((qform ell y : ℂ) * τ / L) with hterm
  have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  -- on the support, `Q(y) = L g(y)`
  have hQ : ∀ y, (L : ℤ) ∣ qform ell y → qform ell y = L * g y := by
    intro y ⟨c, hc⟩
    have hc0 : 0 ≤ c := by
      have := qform_nonneg hell y
      rw [hc] at this
      exact (mul_nonneg_iff_of_pos_left (by exact_mod_cast hL)).1 this
    simp only [hg, hc]
    rw [Int.mul_ediv_cancel_left _ (by exact_mod_cast hL.ne'), Int.toNat_of_nonneg hc0]
  have hfib : ∀ n : ℕ, ∀ y, G y ≠ 0 → (g y = n ↔ qform ell y = L * n) := by
    intro n y hy
    have h1 := hQ y (hG y hy)
    constructor
    · intro h; rw [h1, h]
    · intro h; rw [h1] at h
      exact_mod_cast mul_left_cancel₀ (by exact_mod_cast hL.ne' : (L : ℤ) ≠ 0) h
  have hfin : ∀ n : ℕ, {y | qform ell y = L * n}.Finite :=
    fun n => finite_qform ell hell _
  -- the fibre sums
  have hfibsum : ∀ n : ℕ, ∑' b : (g ⁻¹' {n}), term b =
      (∑ᶠ (y : ℤ × ℤ × ℤ) (_ : y ∈ {y | qform ell y = L * n}), G y) * qH τ ^ n := by
    intro n
    have hpt : ∀ b : (g ⁻¹' {n}), term b = G b * qH τ ^ n := by
      intro ⟨b, hb⟩
      simp only [hterm]
      by_cases hb0 : G b = 0
      · rw [hb0, zero_mul, zero_mul]
      · have hbn : g b = n := hb
        have hq := hQ b (hG b hb0)
        rw [hbn] at hq
        rw [hq, ← eC_natCast_mul_eq_qH]
        congr 2
        push_cast
        field_simp
    rw [tsum_congr hpt, tsum_mul_right]
    congr 1
    rw [tsum_subtype (g ⁻¹' {n}) G, finsum_mem_def]
    have hind : (g ⁻¹' {n}).indicator G = {y | qform ell y = L * n}.indicator G := by
      funext y
      by_cases hy : G y = 0
      · simp [Set.indicator, hy]
      · have := hfib n y hy
        simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq,
          this]
        congr
    rw [hind]
    exact tsum_eq_finsum ((hfin n).subset (Set.support_indicator_subset))
  refine ⟨?_, ?_⟩
  · have hn := (hnorm τ).hasSum.tsum_fiberwise g
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hn.summable
    rw [← hfibsum n]
    exact norm_tsum_le_tsum_norm ((hnorm τ).subtype _)
  · have h := (hsum τ).tsum_fiberwise g
    convert h using 1
    funext n
    exact (hfibsum n).symm

/-! ## Absolute convergence -/

omit [NeZero Mp] in
theorem summable_norm_eC_qform (hell : 0 < ell) (hL : 0 < L) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable (fun y : ℤ × ℤ × ℤ => ‖eC ((qform ell y : ℂ) * τ / L)‖) := by
  have hτ' : 0 < (τ / L).im := by
    rw [show τ / (L : ℂ) = Complex.ofReal ((L : ℝ)⁻¹) * τ by push_cast; ring,
      Complex.im_ofReal_mul]
    have : (0 : ℝ) < L := by exact_mod_cast hL
    positivity
  have h1 := summable_norm_eC (c := 1) one_pos hτ'
  have h2 := summable_norm_eC (c := ell) hell hτ'
  have h23 : Summable (fun q : ℤ × ℤ => ‖eC (ell * (q.1 : ℂ) ^ 2 * (τ / L))‖ *
      ‖eC (ell * (q.2 : ℂ) ^ 2 * (τ / L))‖) :=
    summable_mul_of_summable_norm (f := fun n : ℤ => ‖eC (ell * (n : ℂ) ^ 2 * (τ / L))‖)
      (g := fun n : ℤ => ‖eC (ell * (n : ℂ) ^ 2 * (τ / L))‖)
      (by simpa using h2) (by simpa using h2)
  have h123 : Summable (fun y : ℤ × (ℤ × ℤ) => ‖eC ((1 : ℕ) * (y.1 : ℂ) ^ 2 * (τ / L))‖ *
      (‖eC (ell * (y.2.1 : ℂ) ^ 2 * (τ / L))‖ * ‖eC (ell * (y.2.2 : ℂ) ^ 2 * (τ / L))‖)) :=
    summable_mul_of_summable_norm (f := fun n : ℤ => ‖eC ((1 : ℕ) * (n : ℂ) ^ 2 * (τ / L))‖)
      (g := fun q : ℤ × ℤ => ‖eC (ell * (q.1 : ℂ) ^ 2 * (τ / L))‖ *
        ‖eC (ell * (q.2 : ℂ) ^ 2 * (τ / L))‖)
      (by simpa using h1) (by simpa using h23)
  convert h123 using 2 with y
  rw [← norm_mul, ← norm_mul, ← eC_add, ← eC_add]
  congr 2
  unfold qform
  push_cast
  ring

/-! ## The transformation law -/

theorem classF_unit (hLM : L ∣ Mp) (W : ℤ × ℤ × ℤ → ℂ)
    (hW : ∀ y y' : ℤ × ℤ × ℤ, W (y + (Mp : ℤ) • y') = W y) (α : ℕ → ℂ)
    (hα : ∀ n : ℕ, Nat.Coprime n Mp → ∀ y, W ((n : ℤ) • y) = α n * W y)
    (d : ZMod Mp) (hd : IsUnit d) (ρ : ZMod Mp × ZMod Mp × ZMod Mp) :
    classF ell L Mp W (d * ρ.1, d * ρ.2.1, d * ρ.2.2) = α d.val * classF ell L Mp W ρ := by
  have hcop : Nat.Coprime d.val Mp := by
    obtain ⟨u, rfl⟩ := hd
    exact ZMod.val_coe_unit_coprime u
  set v := vals Mp ρ with hv
  have hρ : (d * ρ.1, d * ρ.2.1, d * ρ.2.2) = ((((d.val : ℤ) • v).1 : ZMod Mp),
      (((d.val : ℤ) • v).2.1 : ZMod Mp), (((d.val : ℤ) • v).2.2 : ZMod Mp)) := by
    simp [hv, vals]
  rw [hρ, classF_cast hLM W hW, hα _ hcop]
  unfold classF
  rw [← hv]
  have hq : qform ell ((d.val : ℤ) • v) = (d.val : ℤ) ^ 2 * qform ell v := by
    simp only [qform, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have hcopL : IsCoprime ((L : ℤ)) ((d.val : ℤ) ^ 2) := by
    apply IsCoprime.pow_right
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
    exact Nat.Coprime.coprime_dvd_left hLM hcop.symm
  have hdiv : ((L : ℤ) ∣ qform ell ((d.val : ℤ) • v)) ↔ ((L : ℤ) ∣ qform ell v) := by
    rw [hq]
    exact ⟨fun h => hcopL.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h _⟩
  by_cases h : (L : ℤ) ∣ qform ell v
  · rw [ite_eq_left (hdiv.2 h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hdiv.1 h')), ite_eq_right h, mul_zero]

/-- **The law of the class theta series** on `Γ₀(4 Mp t₁ t₂ t₃)`. -/
theorem classTheta_transform (hell : 0 < ell) (hL : 0 < L) (hLM : L ∣ Mp)
    (W : ℤ × ℤ × ℤ → ℂ) (hW : ∀ y y' : ℤ × ℤ × ℤ, W (y + (Mp : ℤ) • y') = W y) (α : ℕ → ℂ)
    (hα : ∀ n : ℕ, Nat.Coprime n Mp → ∀ y, W ((n : ℤ) • y) = α n * W y)
    (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0
      (4 * (Mp * ((Mp / L) * (ell * (Mp / L)) * (ell * (Mp / L))))))
    (hd : 0 < γ 1 1) (τ : ℍ) :
    classTheta ell L Mp W (γ • τ : ℍ) = (jacobiSym L (γ 1 1).toNat : ℂ) *
      α ((γ 1 1 : ZMod Mp).val) * jTheta γ τ ^ 3 * classTheta ell L Mp W τ := by
  have hMp : 0 < Mp := Nat.pos_of_ne_zero (NeZero.ne Mp)
  obtain ⟨s, hs⟩ := hLM
  have hs0 : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · rw [h0, mul_zero] at hs; exact absurd hs (NeZero.ne Mp)
    · exact h0
  have hdiv : Mp / L = s := by rw [hs]; exact Nat.mul_div_cancel_left s hL
  have ht : 0 < Mp / L := by rw [hdiv]; exact hs0
  -- the support condition
  have hF : ∀ ρ, classF ell L Mp W ρ ≠ 0 → (Mp : ℤ) ∣ ((Mp / L : ℕ) : ℤ) * (ρ.1.val : ℤ) ^ 2 +
      ((ell * (Mp / L) : ℕ) : ℤ) * (ρ.2.1.val : ℤ) ^ 2 +
      ((ell * (Mp / L) : ℕ) : ℤ) * (ρ.2.2.val : ℤ) ^ 2 := by
    intro ρ hρ
    unfold classF at hρ
    by_cases h : (L : ℤ) ∣ qform ell (vals Mp ρ)
    · obtain ⟨c, hc⟩ := h
      refine ⟨c, ?_⟩
      rw [hdiv]
      have : qform ell (vals Mp ρ) = (ρ.1.val : ℤ) ^ 2 + ell * (ρ.2.1.val : ℤ) ^ 2 +
          ell * (ρ.2.2.val : ℤ) ^ 2 := rfl
      rw [this] at hc
      have hMs : (Mp : ℤ) = L * s := by exact_mod_cast hs
      push_cast
      linear_combination (s : ℤ) * hc - c * hMs
    · exact absurd (ite_eq_right h) hρ
  have hmain := thetaTR_transform (M := Mp) ht (Nat.mul_pos hell ht) (Nat.mul_pos hell ht)
    (classF ell L Mp W) hF γ hγ hd τ
  unfold classTheta
  rw [hmain]
  -- the character
  have hdU : IsUnit ((γ 1 1 : ℤ) : ZMod Mp) := by
    have had := ad_eq_one (M := Mp)
      (N := 4 * (Mp * ((Mp / L) * (ell * (Mp / L)) * (ell * (Mp / L))))) ⟨4 * ((Mp / L) *
        (ell * (Mp / L)) * (ell * (Mp / L))), by ring⟩ hγ
    exact ⟨⟨_, _, by rw [mul_comm]; exact had, had⟩, rfl⟩
  have hFd : (fun ρ : ZMod Mp × ZMod Mp × ZMod Mp => classF ell L Mp W
      ((γ 1 1 : ZMod Mp) * ρ.1, (γ 1 1 : ZMod Mp) * ρ.2.1, (γ 1 1 : ZMod Mp) * ρ.2.2)) =
      fun ρ => α ((γ 1 1 : ZMod Mp).val) * classF ell L Mp W ρ := by
    funext ρ
    exact classF_unit ⟨s, hs⟩ W hW α hα _ hdU ρ
  rw [hFd]
  have hlin : thetaTR (M := Mp) (Mp / L) (ell * (Mp / L)) (ell * (Mp / L))
      (fun ρ => α ((γ 1 1 : ZMod Mp).val) * classF ell L Mp W ρ) τ =
      α ((γ 1 1 : ZMod Mp).val) * thetaTR (M := Mp) (Mp / L) (ell * (Mp / L))
        (ell * (Mp / L)) (classF ell L Mp W) τ := by
    unfold thetaTR
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun ρ _ => ?_)
    ring
  rw [hlin]
  -- the Jacobi symbols
  set C := γ 1 0
  set d := γ 1 1
  have hgcd : Int.gcd C d = 1 := gcd_c_d γ
  have hCdvd : ((4 * (Mp * ((Mp / L) * (ell * (Mp / L)) * (ell * (Mp / L)))) : ℕ) : ℤ) ∣ C :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (CongruenceSubgroup.Gamma0_mem.1 hγ)
  rw [hdiv] at hCdvd
  have hJ1 : jacobiSym ((Mp * s : ℕ) : ℤ) d.toNat = jacobiSym L d.toNat := by
    rw [show ((Mp * s : ℕ) : ℤ) = (L : ℤ) * (s : ℤ) ^ 2 by rw [hs]; push_cast; ring,
      jacobiSym.mul_left, jacobiSym.pow_left,
      jacobiSym_sq_of_dvd (C := C) (dvd_trans ⟨4 * L * s * (ell * s) * (ell * s), by
        rw [hs]; push_cast; ring⟩ hCdvd) hd hgcd, mul_one]
  have hJ2 : jacobiSym ((Mp * (ell * s) : ℕ) : ℤ) d.toNat ^ 2 = 1 :=
    jacobiSym_sq_of_dvd (C := C) (dvd_trans ⟨4 * s * (ell * s), by push_cast; ring⟩ hCdvd) hd hgcd
  rw [hdiv, hJ1]
  have hJ2' : ((jacobiSym ((Mp * (ell * s) : ℕ) : ℤ) d.toNat : ℤ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast hJ2
  push_cast at hJ2' ⊢
  linear_combination (((jacobiSym L d.toNat : ℤ) : ℂ) * jTheta γ τ ^ 3 *
    (α ((d : ZMod Mp).val) * thetaTR (M := Mp) s (ell * s) (ell * s) (classF ell L Mp W) τ)) *
    hJ2'

end ZInQ.Contrib.OneProof.Ms3HalfWeight.Ternary
