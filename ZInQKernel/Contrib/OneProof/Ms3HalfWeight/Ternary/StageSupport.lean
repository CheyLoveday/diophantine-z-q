import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Ternary.StageActual

/-!
# The support of the stage weight lies in a coordinate lattice

For a finite adelic unit `z` of the level order, let `Σ` be any finite set of primes such that
`q ∤ N` and `z_q` is a unit of the completed order for every `q ∉ Σ`. There is `D ≥ 1` supported
on `Σ` such that every trace-zero element of the left order of `z` is
`x = (y₀ i + y₁ j + y₂ k)/(2D)` with `y ∈ ℤ³` (`exists_denominator`). Off `Σ` the element is
integral at the explicit order; on `Σ` a power `q^e x` is integral. A rational number integral at
every prime is an integer (`den_eq_one_of_norm_le_one`).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3HalfWeight.Ternary

open ZInQ.Manuscript.RC
open ZInQ.Manuscript.RC.Adelic ZInQ.Manuscript.RC.Eichler ZInQ.Manuscript.RC.ThetaJoin

/-- A rational number integral at every prime is an integer. -/
theorem den_eq_one_of_norm_le_one (r : ℚ) (h : ∀ q : Prime, ‖(r : ℚ_[q.val])‖ ≤ 1) :
    r.den = 1 := by
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have _ : Fact p.Prime := ⟨hp⟩
  have hu := PadicInt.isUnit_den (p := p) r (h ⟨p, hp⟩)
  rw [PadicInt.isUnit_iff] at hu
  have h1 : ‖((r.den : ℕ) : ℚ_[p])‖ = 1 := by exact_mod_cast hu
  have hc := Padic.norm_natCast_eq_one_iff.1 h1
  exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hc hpd)

theorem norm_natCast_le_one'' (p : ℕ) [Fact p.Prime] (n : ℕ) : ‖(n : ℚ_[p])‖ ≤ 1 := by
  have := Padic.norm_int_le_one (p := p) (n : ℤ)
  simpa using this

theorem norm_bound_mul {p : ℕ} [Fact p.Prime] {a c r : ℚ_[p]} (h1 : ‖2 * a * r‖ ≤ 1)
    (h2 : ‖c‖ ≤ 1) : ‖2 * (a * c) * r‖ ≤ 1 := by
  rw [show 2 * (a * c) * r = (2 * a * r) * c by ring, norm_mul]
  exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

variable {ell N : ℕ} [Fact ell.Prime] (h : ell % 4 = 3) (hN : 0 < N)

omit [Fact ell.Prime] in
/-- Bounds from the explicit-order coordinates: if `q^e X` lies in the completed explicit order,
then `2 q^e` times each imaginary coordinate is integral. -/
theorem coords_bound (q : Prime) (e : ℕ) (X : Bp q.val (-1) (-(ell : ℚ)))
    (hmem : (q.val : ℤ_[q.val]) ^ e • X ∈ (explicitOrderAt ell h).completion q.val) :
    ‖2 * (q.val : ℚ_[q.val]) ^ e * X.imI‖ ≤ 1 ∧ ‖2 * (q.val : ℚ_[q.val]) ^ e * X.imJ‖ ≤ 1 ∧
      ‖2 * (q.val : ℚ_[q.val]) ^ e * X.imK‖ ≤ 1 := by
  obtain ⟨v, hv⟩ := (ExplicitSplit.completion_coeffs q.val ell h _).1 hmem
  have hc := congrArg (ExplicitSplit.localCoords q.val (-(ell : ℚ))) hv
  rw [LinearEquiv.apply_symm_apply] at hc
  have h1 := congrFun hc 1
  have h2 := congrFun hc 2
  have h3 := congrFun hc 3
  simp only [ExplicitSplit.localCoords, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    intSmul_eq_ratSmul, QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul,
    QuaternionAlgebra.imK_smul, smul_eq_mul] at h1 h2 h3
  simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.cons_val_three] at h1 h2 h3
  push_cast at h1 h2 h3
  refine ⟨?_, ?_, ?_⟩
  · have : 2 * (q.val : ℚ_[q.val]) ^ e * X.imI = 2 * (v 1 : ℚ_[q.val]) + (v 3 : ℚ_[q.val]) := by
      rw [← h1, ← h3]; ring
    rw [this, show 2 * (v 1 : ℚ_[q.val]) + (v 3 : ℚ_[q.val]) =
      ((v 1 + v 1 + v 3 : ℤ_[q.val]) : ℚ_[q.val]) by push_cast; ring]
    exact PadicInt.norm_le_one _
  · have : 2 * (q.val : ℚ_[q.val]) ^ e * X.imJ = (v 2 : ℚ_[q.val]) := by rw [← h2]; ring
    rw [this]; exact PadicInt.norm_le_one _
  · have : 2 * (q.val : ℚ_[q.val]) ^ e * X.imK = (v 3 : ℚ_[q.val]) := by rw [← h3]; ring
    rw [this]; exact PadicInt.norm_le_one _

/-- **The support lies in a coordinate lattice.** -/
theorem exists_denominator (z : FiniteUnits (levelOrder ell h N hN)) (Sg : Finset Prime)
    (hSg : ∀ q, q ∉ Sg → ¬ q.val ∣ N ∧ z.val q ∈ localUnits (levelOrder ell h N hN) q) :
    ∃ D : ℕ, 0 < D ∧ (∀ p : ℕ, p.Prime → p ∣ D → ∃ q ∈ Sg, q.val = p) ∧
      ∀ x : B (-1) (-(ell : ℚ)), x.re = 0 → x ∈ (fromAdelic z).val.leftRing →
        ∃ y : ℤ × ℤ × ℤ, x = xc (eI ell D) (eJ ell D) (eK ell D) y := by
  classical
  have hs : ∀ q : Prime, ∃ e : ℕ, (q.val : ℤ_[q.val]) ^ e •
      ((z.val q : (Bp q.val (-1) (-(ell : ℚ)))ˣ) : Bp q.val (-1) (-(ell : ℚ))) ∈
        (levelOrder ell h N hN).completion q.val ∧
      (q.val : ℤ_[q.val]) ^ e • (↑(z.val q : (Bp q.val (-1) (-(ell : ℚ)))ˣ)⁻¹ :
        Bp q.val (-1) (-(ell : ℚ))) ∈ (levelOrder ell h N hN).completion q.val := by
    intro q
    obtain ⟨s₁, h₁⟩ := exists_pow_smul_mem h hN q
      ((z.val q : (Bp q.val (-1) (-(ell : ℚ)))ˣ) : Bp q.val (-1) (-(ell : ℚ)))
    obtain ⟨s₂, h₂⟩ := exists_pow_smul_mem h hN q
      (↑(z.val q : (Bp q.val (-1) (-(ell : ℚ)))ˣ)⁻¹ : Bp q.val (-1) (-(ell : ℚ)))
    refine ⟨s₁ + s₂, ?_, ?_⟩
    · rw [add_comm, pow_add, mul_smul]; exact Subalgebra.smul_mem _ h₁ _
    · rw [pow_add, mul_smul]; exact Subalgebra.smul_mem _ h₂ _
  choose e he using hs
  set D : ℕ := ∏ q ∈ Sg, q.val ^ (2 * e q) with hD
  have hDpos : 0 < D := Finset.prod_pos (fun q _ => pow_pos q.prop.pos _)
  refine ⟨D, hDpos, ?_, ?_⟩
  · intro p hp hpD
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hpD
    exact ⟨q, hq, ((Nat.prime_dvd_prime_iff_eq hp q.prop).1 (hp.dvd_of_dvd_pow hpq)).symm⟩
  intro x hx hgate
  rw [mem_leftRing_iff] at hgate
  -- local integrality of `2 D` times the imaginary coordinates
  have hloc : ∀ q : Prime, ‖2 * (D : ℚ_[q.val]) * ((x.imI : ℚ) : ℚ_[q.val])‖ ≤ 1 ∧
      ‖2 * (D : ℚ_[q.val]) * ((x.imJ : ℚ) : ℚ_[q.val])‖ ≤ 1 ∧
      ‖2 * (D : ℚ_[q.val]) * ((x.imK : ℚ) : ℚ_[q.val])‖ ≤ 1 := by
    intro q
    by_cases hq : q ∈ Sg
    · -- `q^{2e} x` is integral
      have hint : (q.val : ℤ_[q.val]) ^ (2 * e q) • toLocal q.val x ∈
          (levelOrder ell h N hN).completion q.val := by
        have hA := hgate q
        set Z := (z.val q : (Bp q.val (-1) (-(ell : ℚ)))ˣ)
        have h1 := (he q).1
        have h2 := (he q).2
        rw [intSmul_eq_ratSmul'] at h1 h2 ⊢
        have hxe : (((q.val : ℤ_[q.val]) ^ (2 * e q) : ℤ_[q.val]) : ℚ_[q.val]) •
            toLocal q.val x =
            ((((q.val : ℤ_[q.val]) ^ e q : ℤ_[q.val]) : ℚ_[q.val]) •
              (Z : Bp q.val (-1) (-(ell : ℚ)))) *
            ((↑Z⁻¹ : Bp q.val (-1) (-(ell : ℚ))) * toLocal q.val x *
              (Z : Bp q.val (-1) (-(ell : ℚ)))) *
            ((((q.val : ℤ_[q.val]) ^ e q : ℤ_[q.val]) : ℚ_[q.val]) •
              (↑Z⁻¹ : Bp q.val (-1) (-(ell : ℚ)))) := by
          rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]
          congr 1
          · push_cast; ring
          · simp only [mul_assoc, Units.mul_inv, mul_one]
            rw [← mul_assoc, Units.mul_inv, one_mul]
        rw [hxe]
        exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ h1 hA) h2
      have hb := coords_bound h q (2 * e q) _
        (completion_le_explicit h hN q hint)
      obtain ⟨b1, b2, b3⟩ := hb
      have hsplit : (D : ℚ_[q.val]) = (q.val : ℚ_[q.val]) ^ (2 * e q) *
          ((∏ q' ∈ Sg.erase q, q'.val ^ (2 * e q') : ℕ) : ℚ_[q.val]) := by
        rw [hD, ← Finset.mul_prod_erase Sg _ hq]; push_cast; ring
      have hcof := norm_natCast_le_one'' q.val (∏ q' ∈ Sg.erase q, q'.val ^ (2 * e q'))
      rw [hsplit]
      exact ⟨norm_bound_mul b1 hcof, norm_bound_mul b2 hcof, norm_bound_mul b3 hcof⟩
    · obtain ⟨hqN, hu⟩ := hSg q hq
      have hA := hgate q
      have hmem : toLocal q.val x ∈ (levelOrder ell h N hN).completion q.val :=
        (localUnit_conj_mem q ⟨z.val q, hu⟩ _).1 hA
      have hb := coords_bound h q 0 _ (by
        rw [pow_zero, one_smul]; exact completion_le_explicit h hN q hmem)
      simp only [pow_zero, mul_one] at hb
      obtain ⟨b1, b2, b3⟩ := hb
      have hDn := norm_natCast_le_one'' q.val D
      have hb' : ∀ r : ℚ_[q.val], ‖2 * r‖ ≤ 1 → ‖2 * (D : ℚ_[q.val]) * r‖ ≤ 1 := by
        intro r hr
        rw [show 2 * (D : ℚ_[q.val]) * r = (2 * r) * D by ring, norm_mul]
        exact (mul_le_mul hr hDn (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      exact ⟨hb' _ b1, hb' _ b2, hb' _ b3⟩
  -- the coordinates
  have hint : ∀ r : ℚ, (∀ q : Prime, ‖2 * (D : ℚ_[q.val]) * ((r : ℚ) : ℚ_[q.val])‖ ≤ 1) →
      ∃ n : ℤ, (n : ℚ) = 2 * D * r := by
    intro r hr
    have hden := den_eq_one_of_norm_le_one (2 * D * r) (fun q => by push_cast; exact hr q)
    exact ⟨(2 * D * r).num, (Rat.den_eq_one_iff _).1 hden⟩
  obtain ⟨n₀, hn₀⟩ := hint x.imI (fun q => (hloc q).1)
  obtain ⟨n₁, hn₁⟩ := hint x.imJ (fun q => (hloc q).2.1)
  obtain ⟨n₂, hn₂⟩ := hint x.imK (fun q => (hloc q).2.2)
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
  refine ⟨(n₀, n₁, n₂), ?_⟩
  ext
  · simp [xc, eI, eJ, eK, hx]
  · simp [xc, eI, eJ, eK, hn₀]; field_simp
  · simp [xc, eI, eJ, eK, hn₁]; field_simp
  · simp [xc, eI, eJ, eK, hn₂]; field_simp

end ZInQ.Contrib.OneProof.Ms3HalfWeight.Ternary
