import ZInQKernel.Contrib.OneProof.RC.ThetaJoin.Global

/-!
# Periodicity of the translated Schwartz products in rational coordinates

Let `R` be an order of `B = (a, b)_ℚ`, `z` a finite adelic unit, and
`f(x) = weightAt A w z x = [x ∈ L_z] ∏_{q ∈ places} w_q(z_q⁻¹ x z_q)`. Fix trace-zero rational
quaternions `e₀, e₁, e₂` and the coordinates `x(y) = y₀ e₀ + y₁ e₁ + y₂ e₂` on `ℤ³` (`xc`).

`weightAt_periodic`: let `Σ ⊇ places` be a finite set of primes with
* `z_q⁻¹ eᵢ z_q` integral at every `q ∉ Σ`;
* `q^{s_q} z_q⁻¹ eᵢ z_q` integral at every `q ∈ Σ`, for some `s_q`;
* at every place, `w_q(X + q^{k_q} Y) = w_q(X)` for integral trace-zero `Y` (uniform local
  constancy), for some `k_q`.

Then `f(x(y + M y')) = f(x(y))` with `M = ∏_{q ∈ Σ} q^{s_q + k_q + 1}`, whose prime divisors
are exactly the primes of `Σ`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3HalfWeight.Ternary

open ZInQ.Manuscript.RC
open ZInQ.Manuscript.RC.Adelic ZInQ.Manuscript.RC.Eichler ZInQ.Manuscript.RC.ThetaJoin

variable {O : Type} [CommRing O] {a b : ℚ} {R : Order a b}

theorem re_mul_comm_local (q : Prime) (x y : Bp q.val a b) : (x * y).re = (y * x).re := by
  simp only [QuaternionAlgebra.re_mul]; ring

theorem re_atRep (z : FiniteUnits R) (q : Prime) (x : B a b) :
    (atRep z q x).re = (toLocal q.val x).re := by
  unfold atRep
  rw [re_mul_comm_local, ← mul_assoc, Units.mul_inv, one_mul]

theorem atRep_add (z : FiniteUnits R) (q : Prime) (x x' : B a b) :
    atRep z q (x + x') = atRep z q x + atRep z q x' := by
  unfold atRep; rw [map_add, mul_add, add_mul]

theorem atRep_zsmul (z : FiniteUnits R) (q : Prime) (n : ℤ) (x : B a b) :
    atRep z q (n • x) = n • atRep z q x := by
  unfold atRep; rw [map_zsmul, mul_smul_comm, smul_mul_assoc]

/-- The rational coordinates `x(y) = y₀ e₀ + y₁ e₁ + y₂ e₂`. -/
def xc (e₀ e₁ e₂ : B a b) (y : ℤ × ℤ × ℤ) : B a b := y.1 • e₀ + y.2.1 • e₁ + y.2.2 • e₂

theorem xc_add (e₀ e₁ e₂ : B a b) (y y' : ℤ × ℤ × ℤ) :
    xc e₀ e₁ e₂ (y + y') = xc e₀ e₁ e₂ y + xc e₀ e₁ e₂ y' := by
  simp only [xc, Prod.fst_add, Prod.snd_add, add_smul]; abel

theorem xc_smul (e₀ e₁ e₂ : B a b) (n : ℤ) (y : ℤ × ℤ × ℤ) :
    xc e₀ e₁ e₂ (n • y) = n • xc e₀ e₁ e₂ y := by
  simp only [xc, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul, smul_add]

theorem atRep_xc (z : FiniteUnits R) (q : Prime) (e₀ e₁ e₂ : B a b) (y : ℤ × ℤ × ℤ) :
    atRep z q (xc e₀ e₁ e₂ y) =
      y.1 • atRep z q e₀ + y.2.1 • atRep z q e₁ + y.2.2 • atRep z q e₂ := by
  simp only [xc, atRep_add, atRep_zsmul]

/-- An integral combination of integral elements is integral. -/
theorem combo_mem (q : Prime) (y : ℤ × ℤ × ℤ) {X₀ X₁ X₂ : Bp q.val a b}
    (h₀ : X₀ ∈ R.completion q.val) (h₁ : X₁ ∈ R.completion q.val)
    (h₂ : X₂ ∈ R.completion q.val) :
    y.1 • X₀ + y.2.1 • X₁ + y.2.2 • X₂ ∈ R.completion q.val :=
  add_mem (add_mem (zsmul_mem h₀ _) (zsmul_mem h₁ _)) (zsmul_mem h₂ _)

theorem combo_smul_mem (q : Prime) (y : ℤ × ℤ × ℤ) (c : ℤ_[q.val]) {X₀ X₁ X₂ : Bp q.val a b}
    (h₀ : c • X₀ ∈ R.completion q.val) (h₁ : c • X₁ ∈ R.completion q.val)
    (h₂ : c • X₂ ∈ R.completion q.val) :
    c • (y.1 • X₀ + y.2.1 • X₁ + y.2.2 • X₂) ∈ R.completion q.val := by
  rw [smul_add, smul_add, smul_comm c y.1, smul_comm c y.2.1, smul_comm c y.2.2]
  exact combo_mem q y h₀ h₁ h₂

theorem xc_re (e₀ e₁ e₂ : B a b) (he : e₀.re = 0 ∧ e₁.re = 0 ∧ e₂.re = 0) (y : ℤ × ℤ × ℤ) :
    (xc e₀ e₁ e₂ y).re = 0 := by
  simp only [xc, QuaternionAlgebra.re_add, QuaternionAlgebra.re_smul, he.1, he.2.1, he.2.2,
    smul_zero, add_zero]

/-- **Periodicity of `weightAt` in rational coordinates.** -/
theorem weightAt_periodic (A : PhaseData O) (w : (q : Prime) → Bp q.val a b → O)
    (z : FiniteUnits R) (e₀ e₁ e₂ : B a b) (he : e₀.re = 0 ∧ e₁.re = 0 ∧ e₂.re = 0)
    (hloc : ∀ (q : Prime) (x : B a b), x.re = 0 → (toLocal q.val x).re = 0)
    (Sg : Finset Prime) (hpl : A.places ⊆ Sg)
    (hgood : ∀ q, q ∉ Sg → atRep z q e₀ ∈ R.completion q.val ∧
      atRep z q e₁ ∈ R.completion q.val ∧ atRep z q e₂ ∈ R.completion q.val)
    (hs : ∀ q ∈ Sg, ∃ s : ℕ, ((q.val : ℤ_[q.val]) ^ s • atRep z q e₀ ∈ R.completion q.val ∧
      (q.val : ℤ_[q.val]) ^ s • atRep z q e₁ ∈ R.completion q.val ∧
      (q.val : ℤ_[q.val]) ^ s • atRep z q e₂ ∈ R.completion q.val))
    (hw : ∀ q ∈ A.places, ∃ k : ℕ, ∀ X Y : Bp q.val a b, Y ∈ R.completion q.val →
      Y.re = 0 → w q (X + (q.val : ℤ_[q.val]) ^ k • Y) = w q X) :
    ∃ M : ℕ, 0 < M ∧ (∀ p : ℕ, p.Prime → p ∣ M → ∃ q ∈ Sg, q.val = p) ∧
      (∀ q ∈ Sg, q.val ∣ M) ∧ ∀ y y' : ℤ × ℤ × ℤ, weightAt A w z (xc e₀ e₁ e₂ (y + (M : ℤ) • y')) =
        weightAt A w z (xc e₀ e₁ e₂ y) := by
  classical
  let s : Prime → ℕ := fun q => if h : q ∈ Sg then (hs q h).choose else 0
  let k : Prime → ℕ := fun q => if h : q ∈ A.places then (hw q h).choose else 0
  have hs' : ∀ q ∈ Sg, (q.val : ℤ_[q.val]) ^ s q • atRep z q e₀ ∈ R.completion q.val ∧
      (q.val : ℤ_[q.val]) ^ s q • atRep z q e₁ ∈ R.completion q.val ∧
      (q.val : ℤ_[q.val]) ^ s q • atRep z q e₂ ∈ R.completion q.val := by
    intro q hq
    simp only [s, hq, ↓reduceDIte]
    exact (hs q hq).choose_spec
  have hw' : ∀ q ∈ A.places, ∀ X Y : Bp q.val a b, Y ∈ R.completion q.val →
      Y.re = 0 → w q (X + (q.val : ℤ_[q.val]) ^ k q • Y) = w q X := by
    intro q hq
    simp only [k, hq, ↓reduceDIte]
    exact (hw q hq).choose_spec
  set M : ℕ := ∏ q ∈ Sg, q.val ^ (s q + k q + 1) with hM
  have hMpos : 0 < M := Finset.prod_pos (fun q _ => pow_pos q.prop.pos _)
  refine ⟨M, hMpos, ?_, fun q hq => ?_, ?_⟩
  · intro p hp hpM
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hpM
    exact ⟨q, hq, ((Nat.prime_dvd_prime_iff_eq hp q.prop).1 (hp.dvd_of_dvd_pow hpq)).symm⟩
  · exact dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero _)) (Finset.dvd_prod_of_mem _ hq)
  intro y y'
  -- the translate is small at every prime
  have hsplit : ∀ q ∈ Sg, ∃ m : ℤ_[q.val],
      ((M : ℤ) : ℤ_[q.val]) = (q.val : ℤ_[q.val]) ^ k q * (m * (q.val : ℤ_[q.val]) ^ s q) := by
    intro q hq
    refine ⟨(q.val : ℤ_[q.val]) *
      ((∏ q' ∈ Sg.erase q, q'.val ^ (s q' + k q' + 1) : ℕ) : ℤ_[q.val]), ?_⟩
    rw [hM, ← Finset.mul_prod_erase Sg _ hq]
    push_cast
    ring
  have hint : ∀ q, atRep z q (xc e₀ e₁ e₂ ((M : ℤ) • y')) ∈ R.completion q.val := by
    intro q
    rw [xc_smul, atRep_zsmul, atRep_xc]
    by_cases hq : q ∈ Sg
    · obtain ⟨m, hm⟩ := hsplit q hq
      obtain ⟨h₀, h₁, h₂⟩ := hs' q hq
      rw [← Int.cast_smul_eq_zsmul ℤ_[q.val], hm, mul_smul, mul_smul]
      exact Subalgebra.smul_mem _ (Subalgebra.smul_mem _ (combo_smul_mem q y' _ h₀ h₁ h₂) _) _
    · obtain ⟨h₀, h₁, h₂⟩ := hgood q hq
      exact zsmul_mem (combo_mem q y' h₀ h₁ h₂) _
  have hgate : xc e₀ e₁ e₂ (y + (M : ℤ) • y') ∈ (fromAdelic z).val.leftRing ↔
      xc e₀ e₁ e₂ y ∈ (fromAdelic z).val.leftRing := by
    rw [mem_leftRing_iff, mem_leftRing_iff]
    refine forall_congr' (fun q => ?_)
    change atRep z q _ ∈ _ ↔ atRep z q _ ∈ _
    rw [xc_add, atRep_add]
    exact ⟨fun h => by simpa using sub_mem h (hint q), fun h => add_mem h (hint q)⟩
  unfold weightAt
  by_cases hx : xc e₀ e₁ e₂ y ∈ (fromAdelic z).val.leftRing
  · rw [ite_eq_left_iff.2 (fun h => absurd (hgate.2 hx) h),
      ite_eq_left_iff.2 (fun h => absurd hx h)]
    refine Finset.prod_congr rfl (fun q hq => ?_)
    obtain ⟨m, hm⟩ := hsplit q (hpl hq)
    obtain ⟨h₀, h₁, h₂⟩ := hs' q (hpl hq)
    rw [xc_add, atRep_add, xc_smul, atRep_zsmul, ← Int.cast_smul_eq_zsmul ℤ_[q.val], hm,
      mul_smul]
    apply hw' q hq
    · rw [mul_smul, atRep_xc]
      exact Subalgebra.smul_mem _ (combo_smul_mem q y' _ h₀ h₁ h₂) _
    · rw [QuaternionAlgebra.re_smul, re_atRep, hloc q _ (xc_re e₀ e₁ e₂ he y'), smul_zero]
  · rw [ite_eq_right_iff.2 (fun h => absurd (hgate.1 h) hx),
      ite_eq_right_iff.2 (fun h => absurd h hx)]

end ZInQ.Contrib.OneProof.Ms3HalfWeight.Ternary
