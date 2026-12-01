import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Operators
import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.QSeries

/-!
# Unit-square-class sieves (finite Fourier idempotents) on weight `3/2`

Manuscript tex 7925–7931: "Apply the finite additive Fourier idempotent for the prescribed
unit-squareclass subset modulo a sufficiently high power of `p`. … Its support condition is
stable under multiplication by unit squares, so it commutes with the unit action and retains a
scalar type, at a possibly deeper level." and tex 9475–9478: "At every additional
coefficient-sieve prime it is imposed by an exact zero-or-retain Fourier sieve."

For `s : ZMod m → ℂ`, `sieveOp m s f (z) = m⁻¹ ∑_{u mod m} ŝ(u) f(z + u/m)` with
`ŝ(u) = ∑_{v mod m} s(v) e(−uv/m)` has `q`-expansion `∑ s(n) a(n) qⁿ` (`HasQSeries.sieveOp`).
If `s(v d²) = s(v)` for every unit `d` modulo `m`, it maps `Wt32 N ψ` to `Wt32 (N m²) ψ`
(`Wt32.sieve`): for `γ ∈ Γ₀(4Nm²)` and `τ_u = (1, u/m; 0, 1)`, `τ_u γ = γ_u τ_{u d²}` with
`γ_u = (a + uc/m, *; c, d − u d² c/m) ∈ Γ₀(4N)`, `d_u ≡ d mod 4Nm`, `(c/d_u) = (c/d)`, the same
square-root factor, and `u ↦ u d²` permutes the residues, under which `ŝ(u d⁻²) = ŝ(u)`.

PROVED here (no printed leaf).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3HalfWeight

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups Manifold

/-- The point `z + u/m` of `ℍ`. -/
def trH (m : ℕ) [NeZero m] (u : ℤ) (z : ℍ) : ℍ :=
  ⟨(z : ℂ) + (u : ℂ) / m, by simpa using z.im_pos⟩

/-- The finite Fourier transform `ŝ(u) = ∑_{v mod m} s(v) e(−uv/m)`. -/
def sieveHat (m : ℕ) [NeZero m] (s : ZMod m → ℂ) (u : ℕ) : ℂ :=
  ∑ v ∈ Finset.range m, s v *
    Complex.exp (-(2 * Real.pi * Complex.I * (u : ℂ) * (v : ℂ) / m))

/-- The sieve `∑ a(n) qⁿ ↦ ∑ s(n) a(n) qⁿ` as an operator on functions. -/
def sieveOp (m : ℕ) [NeZero m] (s : ZMod m → ℂ) (f : ℍ → ℂ) : ℍ → ℂ :=
  fun z => (m : ℂ)⁻¹ * ∑ u ∈ Finset.range m, sieveHat m s u * f (trH m u z)

@[simp] theorem trH_coe (m : ℕ) [NeZero m] (u : ℤ) (z : ℍ) :
    ((trH m u z : ℍ) : ℂ) = (z : ℂ) + (u : ℂ) / m := rfl

theorem sum_range_zmod (m : ℕ) [NeZero m] (G : ZMod m → ℂ) :
    ∑ v ∈ Finset.range m, G v = ∑ x : ZMod m, G x := by
  have hinj : Set.InjOn (Nat.cast : ℕ → ZMod m) (Finset.range m : Set ℕ) := by
    intro v1 h1 v2 h2 h
    simp only [Finset.coe_range, Set.mem_Iio] at h1 h2
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h
    exact h
  rw [← Finset.sum_image (f := G) hinj]
  congr 1
  apply Finset.eq_univ_of_card
  rw [Finset.card_image_of_injOn hinj, Finset.card_range, ZMod.card]

theorem sieveHat_eq (m : ℕ) [NeZero m] (s : ZMod m → ℂ) (u : ℕ) :
    sieveHat m s u = ∑ x : ZMod m, s x * ZMod.stdAddChar (-((u : ZMod m) * x)) := by
  unfold sieveHat
  rw [← sum_range_zmod]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  rw [show -((u : ZMod m) * (v : ZMod m)) = (((-((u : ℤ) * v)) : ℤ) : ZMod m) by push_cast; ring,
    ZMod.stdAddChar_apply, ZMod.toCircle_intCast]
  congr 1; push_cast; ring

theorem qH_trH (m : ℕ) [NeZero m] (u : ℕ) (z : ℍ) :
    qH (trH m u z) = qH z * ZMod.stdAddChar (u : ZMod m) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  simp only [qH, Function.Periodic.qParam, trH_coe]
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

theorem sieve_orth (m : ℕ) [NeZero m] (s : ZMod m → ℂ) (n : ℕ) :
    (m : ℂ)⁻¹ * ∑ u ∈ Finset.range m, sieveHat m s u * ZMod.stdAddChar (u : ZMod m) ^ n = s n := by
  have h1 : ∀ u : ℕ, sieveHat m s u * ZMod.stdAddChar (u : ZMod m) ^ n =
      ∑ x : ZMod m, s x * ZMod.stdAddChar ((u : ZMod m) * ((n : ZMod m) - x)) := by
    intro u
    rw [sieveHat_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← AddChar.map_nsmul_eq_pow, mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2
    rw [nsmul_eq_mul]; ring
  simp_rw [h1]
  rw [sum_range_zmod m (fun u => ∑ x : ZMod m, s x * ZMod.stdAddChar (u * ((n : ZMod m) - x))),
    Finset.sum_comm]
  simp_rw [← Finset.mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar m), sub_eq_zero]
  simp only [ZMod.card]
  rw [Finset.sum_eq_single (n : ZMod m)]
  · simp only [↓reduceIte]
    have : (m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
    field_simp
  · intro x _ hx; simp [Ne.symm hx]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem HasQSeries.sieveOp {f : ℍ → ℂ} {b : ℕ → ℂ} (hf : HasQSeries f b) (m : ℕ) [NeZero m]
    (s : ZMod m → ℂ) : HasQSeries (sieveOp m s f) (fun n => s n * b n) := by
  intro z
  constructor
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      ((hf z).1.mul_left (∑ x : ZMod m, ‖s x‖))
    rw [mul_assoc, norm_mul]
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun x => ‖s x‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ _))
      (norm_nonneg _)
  · have H : HasSum (fun n => (m : ℂ)⁻¹ * ∑ u ∈ Finset.range m,
        sieveHat m s u * (b n * qH (trH m u z) ^ n)) (Ms3HalfWeight.sieveOp m s f z) := by
      unfold Ms3HalfWeight.sieveOp
      apply HasSum.mul_left
      apply hasSum_sum
      intro u _
      exact ((hf _).2).mul_left _
    convert H using 1
    funext n
    simp_rw [qH_trH, mul_pow]
    have : ∑ u ∈ Finset.range m,
          sieveHat m s u * (b n * (qH z ^ n * ZMod.stdAddChar (u : ZMod m) ^ n))
        = b n * qH z ^ n *
          ∑ u ∈ Finset.range m, sieveHat m s u * ZMod.stdAddChar (u : ZMod m) ^ n := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_; ring
    rw [this, ← sieve_orth m s n]; ring


theorem lvl_sq (N m : ℕ) : 4 * N ∣ 4 * (N * m ^ 2) :=
  Nat.mul_dvd_mul_left 4 (dvd_mul_right N (m ^ 2))

variable {N : ℕ} {ψ : DirichletCharacter ℂ (4 * N)}

theorem sieve_term (m : ℕ) [NeZero m] (f : Wt32 N ψ) (γ : SL(2, ℤ))
    (hγ : γ ∈ Gamma0 (4 * (N * m ^ 2))) (hd : 0 < γ 1 1) (z : ℍ) (u w : ℤ) (hw0 : 0 ≤ w)
    (hcong : (m : ℤ) ∣ w - u * γ 1 1 ^ 2) :
    f.toFun (trH m u (γ • z)) =
      ψ (γ 1 1 : ZMod (4 * N)) * jTheta γ z ^ 3 * f.toFun (trH m w z) := by
  set a := γ 0 0
  set b := γ 0 1
  set c := γ 1 0
  set d := γ 1 1
  have hdet : a * d - b * c = 1 := sl_det γ
  have hc := hγ
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hc
  obtain ⟨k, hk⟩ := hc
  set e : ℤ := 4 * N * k
  set c₁ : ℤ := m * e
  have hcc1 : c = m * c₁ := by simp only [c, c₁, e]; rw [hk]; push_cast; ring
  have he4N : (4 * N : ℤ) ∣ c₁ := ⟨m * k, by simp only [c₁, e]; ring⟩
  have hc0 : ((c₁ : ℤ) : ZMod (4 * N)) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact_mod_cast he4N
  have hcN : ((c : ℤ) : ZMod (4 * N)) = 0 := by
    rw [hcc1]; push_cast; rw [hc0, mul_zero]
  have hm1 : (1 : ℤ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  set w' : ℤ := w - c₁ * (w + 1) * m
  set dU : ℤ := d - c₁ * w'
  obtain ⟨t, ht⟩ := hcong
  have hBex : u * d - a * w' - u * c₁ * w' =
      m * (-(u * d * b * c₁) - a * t + a * c₁ * (w + 1) - u * e * w') := by
    linear_combination (-a) * ht - u * d * b * hcc1 - u * d * hdet
  set B : ℤ := -(u * d * b * c₁) - a * t + a * c₁ * (w + 1) - u * e * w'
  have hdet' : (a + u * c₁) * dU - (b + B) * c = 1 := by
    linear_combination hdet + c₁ * hBex - B * hcc1
  set γ' := mkSL (a + u * c₁) (b + B) c dU hdet'
  have hmem : γ' ∈ Gamma0 (4 * N) := by
    rw [Gamma0_mem]; simp only [γ', mkSL_10]; exact hcN
  have hcc : 0 ≤ c₁ * (c₁ - 1) := by
    rcases le_or_gt c₁ 0 with h | h
    · nlinarith
    · nlinarith
  have hdU : 0 < dU := by
    have e' : dU = d - c₁ * w + c₁ ^ 2 * (w + 1) * m := by simp only [dU, w']; ring
    rw [e']
    nlinarith [mul_nonneg hcc hw0, sq_nonneg c₁,
      mul_nonneg (mul_nonneg (sq_nonneg c₁) (by linarith : (0:ℤ) ≤ w + 1))
        (by linarith : (0:ℤ) ≤ m - 1)]
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hden := autDen_ne_zero γ z
  unfold autDen at hden
  have hden' : (c : ℂ) * z + d ≠ 0 := hden
  have hcC : (c : ℂ) = m * c₁ := by exact_mod_cast hcc1
  have hBC : (u : ℂ) * d - a * w' - u * c₁ * w' = m * B := by exact_mod_cast hBex
  have hdUC : (dU : ℂ) = d - c₁ * w' := by simp [dU]
  have hdw : (c : ℂ) * (trH m w' z : ℂ) + (dU : ℂ) = c * z + d := by
    rw [trH_coe, hdUC, hcC]; field_simp; ring
  have hpt : trH m u (γ • z) = γ' • trH m w' z := by
    ext1
    rw [sl_smul_coe]
    simp only [γ', mkSL_00, mkSL_01, mkSL_10, mkSL_11]
    have hsm : ((γ • z : ℍ) : ℂ) = ((a : ℂ) * z + b) / ((c : ℂ) * z + d) := sl_smul_coe γ z
    rw [hdw, trH_coe, trH_coe, hsm]
    have hB' : (B : ℂ) = ((u : ℂ) * d - a * w' - u * c₁ * w') / m := by
      rw [hBC]; field_simp
    push_cast
    rw [hB']
    rw [div_add_div _ _ hden' hmC, div_eq_div_iff (mul_ne_zero hden' hmC) hden']
    rw [hcC] at hden' ⊢
    field_simp
    ring
  rw [hpt, f.transform γ' hmem hdU _]
  have hψ : ψ ((dU : ℤ) : ZMod (4 * N)) = ψ ((d : ℤ) : ZMod (4 * N)) := by
    congr 1; simp only [dU]; push_cast; rw [hc0]; ring
  have hcop' : IsCoprime c dU := by
    have := isCoprime_cd γ'; simpa [γ'] using this
  have hcop : IsCoprime c d := isCoprime_cd γ
  rw [hcc1] at hcop hcop'
  have h4c : (4 : ℤ) ∣ c₁ := (dvd_mul_right 4 (N : ℤ)).trans he4N
  have hj : jTheta γ' (trH m w' z) = jTheta γ z := by
    unfold jTheta
    have he : epsInv dU = epsInv d := by
      obtain ⟨k', hk'⟩ := h4c
      have : dU = d + 4 * (-(k' * w')) := by simp only [dU]; rw [hk']; ring
      unfold epsInv; rw [this, Int.add_mul_emod_self_left]
    have hJ : jacobiSym c dU.toNat = jacobiSym c d.toNat := by
      rw [hcc1, jacobiSym.mul_left (m : ℤ) c₁ dU.toNat, jacobiSym.mul_left (m : ℤ) c₁ d.toNat]
      have h1 : jacobiSym c₁ dU.toNat = jacobiSym c₁ d.toNat := by
        have := jac_aux c₁ d dU 1 hd hdU h4c (one_dvd _) hcop.of_mul_left_right
          hcop'.of_mul_left_right ⟨-w', by simp only [dU]; ring⟩
        simpa using this
      have h2c : (2 : ℤ) ∣ c₁ := (show (2 : ℤ) ∣ 4 by norm_num).trans h4c
      have ho := odd_toNat_of_coprime c₁ d hd h2c hcop.of_mul_left_right
      have ho' := odd_toNat_of_coprime c₁ dU hdU h2c hcop'.of_mul_left_right
      have h2 : jacobiSym (m : ℤ) dU.toNat = jacobiSym (m : ℤ) d.toNat := by
        rw [jacobiSym.mod_right' _ ho, jacobiSym.mod_right' _ ho']
        congr 1
        apply Int.natCast_inj.mp
        push_cast [Int.natCast_mod, Int.toNat_of_nonneg hd.le, Int.toNat_of_nonneg hdU.le]
        have : ((4 * m : ℕ) : ℤ) ∣ dU - d := by
          exact ⟨-(N * k * w'), by simp only [dU, c₁, e]; push_cast; ring⟩
        push_cast at this
        exact ((Int.modEq_iff_dvd.mpr this)).symm
      rw [h1, h2]
    have ha : autDen γ' (trH m w' z) = autDen γ z := by
      unfold autDen; simp only [γ', mkSL_10, mkSL_11]; exact hdw
    simp only [γ', mkSL_10, mkSL_11] at ha ⊢
    rw [he, hJ, ha]
  simp only [γ', mkSL_11] at hψ ⊢
  rw [hψ, hj]
  congr 1
  refine f.periodic _ _ (-(c₁ * (w + 1))) ?_
  rw [trH_coe, trH_coe]
  simp only [w']; push_cast; field_simp; ring


theorem sieveHat_mul_sq (m : ℕ) [NeZero m] (s : ZMod m → ℂ)
    (hs : ∀ (v : ZMod m) (d : (ZMod m)ˣ), s (v * (d : ZMod m) ^ 2) = s v) (D : (ZMod m)ˣ)
    (u u' : ℕ) (h : (u' : ZMod m) = u * (D : ZMod m) ^ 2) : sieveHat m s u' = sieveHat m s u := by
  rw [sieveHat_eq, sieveHat_eq, h]
  refine Fintype.sum_equiv (Units.mulRight (D ^ 2)) _ _ fun x => ?_
  simp only [Units.mulRight_apply, Units.val_pow_eq_pow_val]
  rw [hs x D]
  congr 2; ring

/-- **A unit-square-class sieve preserves weight `3/2` and the character**, at level `4Nm²`. -/
def Wt32.sieve (m : ℕ) [NeZero m] (s : ZMod m → ℂ)
    (hs : ∀ (v : ZMod m) (d : (ZMod m)ˣ), s (v * (d : ZMod m) ^ 2) = s v) (f : Wt32 N ψ) :
    Wt32 (N * m ^ 2) (DirichletCharacter.changeLevel (lvl_sq N m) ψ) where
  toFun := sieveOp m s f.toFun
  holo := by
    have hr : ∀ u : ℕ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z => f.toFun (trH m u z)) :=
      fun u => mdiff_comp_affine f.toFun f.holo (trH m u) 1 ((u : ℂ) / m)
        (fun z => by rw [trH_coe]; push_cast; ring)
    have hr' := fun u => UpperHalfPlane.mdifferentiable_iff.mp (hr u)
    rw [UpperHalfPlane.mdifferentiable_iff]
    have := (DifferentiableOn.sum (u := Finset.range m)
      fun u _ => (hr' u).const_mul (sieveHat m s u)).const_mul ((m : ℂ))⁻¹
    convert this using 1
    ext y
    simp [sieveOp, Finset.sum_apply]
  transform := by
    intro γ hγ hd z
    show (m : ℂ)⁻¹ * ∑ u ∈ Finset.range m, sieveHat m s u * f.toFun (trH m u (γ • z)) =
      _ * _ * ((m : ℂ)⁻¹ * ∑ u ∈ Finset.range m, sieveHat m s u * f.toFun (trH m u z))
    rw [changeLevel_intCast _ _ _ (isUnit_d_of_mem γ hγ)]
    have hmd : m ∣ 4 * (N * m ^ 2) := ⟨4 * N * m, by ring⟩
    have hu := isUnit_d_of_mem γ (mem_Gamma0_of_dvd hmd γ hγ)
    set D := hu.unit
    have hD : (D : ZMod m) = ((γ 1 1 : ℤ) : ZMod m) := IsUnit.unit_spec hu
    let σ : ℕ → ℕ := fun u => ((u : ZMod m) * ((γ 1 1 : ℤ) : ZMod m) ^ 2).val
    have hσ : ∀ u : ℕ, ((σ u : ℕ) : ZMod m) = (u : ZMod m) * (D : ZMod m) ^ 2 := by
      intro u; simp only [σ, ZMod.natCast_zmod_val, hD]
    have hcong : ∀ u : ℕ, (m : ℤ) ∣ ((σ u : ℕ) : ℤ) - (u : ℤ) * γ 1 1 ^ 2 := by
      intro u
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp
      push_cast
      rw [hσ, hD, sub_self]
    have hterm : ∀ u ∈ Finset.range m, sieveHat m s u * f.toFun (trH m u (γ • z)) =
        ψ ((γ 1 1 : ℤ) : ZMod (4 * N)) * jTheta γ z ^ 3 *
          (sieveHat m s (σ u) * f.toFun (trH m ((σ u : ℕ) : ℤ) z)) := by
      intro u _
      rw [sieve_term m f γ hγ hd z u (σ u) (by positivity) (hcong u),
        sieveHat_mul_sq m s hs D u (σ u) (hσ u)]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hinj : Set.InjOn σ (Finset.range m : Set ℕ) := by
      intro u1 h1 u2 h2 heq
      simp only [Finset.coe_range, Set.mem_Iio] at h1 h2
      have e1 := hσ u1
      have e2 := hσ u2
      rw [heq, e2] at e1
      rw [← Units.val_pow_eq_pow_val] at e1
      have hr := (Units.mul_left_inj (D ^ 2)).mp e1.symm
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hr
      exact hr
    have himg : (Finset.range m).image σ = Finset.range m := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        simp only [Finset.mem_image] at hx
        obtain ⟨r, _, rfl⟩ := hx
        simp only [Finset.mem_range, σ]
        exact ZMod.val_lt _
      · rw [Finset.card_image_of_injOn hinj]
    have hre : ∑ u ∈ Finset.range m, sieveHat m s (σ u) * f.toFun (trH m ((σ u : ℕ) : ℤ) z) =
        ∑ u ∈ Finset.range m, sieveHat m s u * f.toFun (trH m (u : ℤ) z) := by
      rw [← Finset.sum_image (f := fun u : ℕ => sieveHat m s u * f.toFun (trH m (u : ℤ) z)) hinj,
        himg]
    rw [hre]; ring
  cusp := by
    intro γ
    have hmR : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
    have key : ∀ u : ℕ, ∃ C A : ℝ, ∀ z : ℍ, A ≤ z.im →
        ‖f.toFun (trH m u (γ • z))‖ ≤ C * ‖autDen γ z‖ ^ ((3 : ℝ) / 2) := by
      intro u
      obtain ⟨C, A, h⟩ := cusp_gen f.toFun f.cusp (m * γ 0 0 + u * γ 1 0) (m * γ 0 1 + u * γ 1 1)
        (m * γ 1 0) (m * γ 1 1)
        (by
          have e : (m * γ 0 0 + u * γ 1 0) * (m * γ 1 1) - (m * γ 0 1 + u * γ 1 1) * (m * γ 1 0)
              = (m : ℤ) ^ 2 * (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0) := by ring
          rw [e, sl_det, mul_one]
          have : (0 : ℤ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
          positivity)
        (fun z => trH m u (γ • z))
        (fun z => by
          have hden := autDen_ne_zero γ z
          unfold autDen at hden
          have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
          rw [trH_coe, sl_smul_coe, div_add_div _ _ hden hmC]
          push_cast
          congr 1 <;> ring)
      refine ⟨C * (m : ℝ) ^ ((3 : ℝ) / 2), A, fun z hz => (h z hz).trans (le_of_eq ?_)⟩
      rw [show (((m : ℤ) * γ 1 0 : ℤ) : ℂ) * z + (((m : ℤ) * γ 1 1 : ℤ) : ℂ) =
          (m : ℂ) * autDen γ z by unfold autDen; push_cast; ring,
        norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      simp only [Complex.norm_natCast]
      ring
    choose C A hCA using key
    refine ⟨(m : ℝ)⁻¹ * ∑ u ∈ Finset.range m, ‖sieveHat m s u‖ * |C u|,
      ∑ u ∈ Finset.range m, |A u|, fun z hz => ?_⟩
    show ‖(m : ℂ)⁻¹ * ∑ u ∈ Finset.range m, sieveHat m s u * f.toFun (trH m u (γ • z))‖ ≤ _
    rw [norm_mul, mul_assoc, norm_inv, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun u hu => ?_
    have hAu : A u ≤ z.im :=
      (le_abs_self _).trans ((Finset.single_le_sum (fun i _ => abs_nonneg (A i)) hu).trans hz)
    rw [norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact (hCA u z hAu).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  even := by
    rw [changeLevel_neg_one, f.even]

end ZInQ.Contrib.OneProof.Ms3HalfWeight
