import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Ternary.StageActual

/-!
# Scalar covariance of the stage weight, and the weight on `(ℤ/M)³`

Let `W(x) = weightAt A w z x` be periodic modulo `M` in the coordinates `x(y)`, every place of `A`
dividing `M`, and let the local factors satisfy the scaling law `w_q(v Y) = α_q(v) w_q(Y)`.

* `weightAt_scale_of_periodic`: `W(x(n y)) = α(n) W(x(y))` for every natural `n` prime to `M`,
  `α(n) = ∏_{q ∈ places} α_q(n)`. Inside the integral gate this is the scaling law. If `x(y)` is
  outside the gate, an inverse of `n` modulo `M` and periodicity force `W(x(n y)) = 0`, even if
  `x(n y)` is inside the gate.
* `stageF`: the weight as a function on `(ℤ/M)³`; `stageF_coe` (it computes `W ∘ x`) and
  `stageF_unit` (`stageF(d ρ) = α(d) stageF(ρ)` for units `d` of `ℤ/M`), the form consumed by the
  ternary transformation law.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3HalfWeight.Ternary

open ZInQ.Manuscript.RC
open ZInQ.Manuscript.RC.Adelic ZInQ.Manuscript.RC.Eichler ZInQ.Manuscript.RC.ThetaJoin

variable {O : Type} [CommRing O] {a b : ℚ} {R : Order a b}

/-- An inverse modulo `M`: `n' n = 1 + M t`. -/
theorem exists_inv_mod (M : ℕ) [NeZero M] (n : ℕ) (hnM : Nat.Coprime n M) :
    ∃ (n' : ℕ) (t : ℤ), ((n' * n : ℕ) : ℤ) = 1 + M * t := by
  let u := ZMod.unitOfCoprime n hnM
  refine ⟨((u⁻¹ : (ZMod M)ˣ) : ZMod M).val, ?_⟩
  have hu : (((((u⁻¹ : (ZMod M)ˣ) : ZMod M).val * n : ℕ)) : ZMod M) = 1 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime n hnM, Units.inv_mul]
  have hz : ((((((u⁻¹ : (ZMod M)ˣ) : ZMod M).val * n : ℕ) : ℤ) - 1 : ℤ) : ZMod M) = 0 := by
    push_cast at hu ⊢
    rw [hu, sub_self]
  obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).1 hz
  exact ⟨t, by linarith⟩

theorem away_of_coprime (A : PhaseData O) (M : ℕ) (hpl : ∀ q ∈ A.places, q.val ∣ M) (n : ℕ)
    (hnM : Nat.Coprime n M) : A.Away n := by
  intro q hq hqn
  have h1 : q.val ∣ Nat.gcd n M := Nat.dvd_gcd hqn (hpl q hq)
  rw [hnM] at h1
  exact q.prop.one_lt.ne' (Nat.dvd_one.1 h1)

/-- **Covariance from periodicity and the local scaling law.** -/
theorem weightAt_scale_of_periodic (A : PhaseData O) (w : (q : Prime) → Bp q.val a b → O)
    (hw : ∀ q ∈ A.places, ∀ (v : ℤ_[q.val]ˣ) (y : Bp q.val a b),
      w q ((v : ℤ_[q.val]) • y) = (A.alpha q v : O) * w q y)
    (z : FiniteUnits R) (e₀ e₁ e₂ : B a b) (M : ℕ) [NeZero M] (hpl : ∀ q ∈ A.places, q.val ∣ M)
    (hper : ∀ y y' : ℤ × ℤ × ℤ, weightAt A w z (xc e₀ e₁ e₂ (y + (M : ℤ) • y')) =
      weightAt A w z (xc e₀ e₁ e₂ y))
    (n : ℕ) (hnM : Nat.Coprime n M) (y : ℤ × ℤ × ℤ) :
    weightAt A w z (xc e₀ e₁ e₂ ((n : ℤ) • y)) =
      (A.scalar n (away_of_coprime A M hpl n hnM) : O) * weightAt A w z (xc e₀ e₁ e₂ y) := by
  classical
  rw [xc_smul, natCast_zsmul]
  by_cases hx : xc e₀ e₁ e₂ y ∈ (fromAdelic z).val.leftRing
  · exact weightAt_scale A w hw z n _ _ hx
  · have h0 : weightAt A w z (xc e₀ e₁ e₂ y) = 0 := by
      unfold weightAt; rw [ite_eq_right_iff.2 (fun h => absurd h hx)]
    rw [h0, mul_zero]
    by_cases hx' : n • xc e₀ e₁ e₂ y ∈ (fromAdelic z).val.leftRing
    · obtain ⟨n', t, ht⟩ := exists_inv_mod M n hnM
      have hn'M : Nat.Coprime n' M := by
        apply Nat.Coprime.symm
        rw [Nat.coprime_comm, Nat.Coprime, ← Nat.dvd_one]
        refine Int.natCast_dvd_natCast.1 ?_
        have h1 : ((Nat.gcd n' M : ℕ) : ℤ) ∣ ((n' * n : ℕ) : ℤ) - M * t :=
          dvd_sub (Int.natCast_dvd_natCast.2 (dvd_mul_of_dvd_left (Nat.gcd_dvd_left n' M) n))
            (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right n' M)) t)
        rw [ht] at h1
        simpa using h1
      have hsc := weightAt_scale A w hw z n' (away_of_coprime A M hpl n' hn'M) _ hx'
      have hvec : n' • (n • xc e₀ e₁ e₂ y) = xc e₀ e₁ e₂ (y + (M : ℤ) • (t • y)) := by
        rw [smul_smul, ← natCast_zsmul, ← xc_smul]
        congr 1
        rw [show ((n' * n : ℕ) : ℤ) = 1 + M * t from ht, add_smul, one_smul, mul_smul]
      rw [hvec, hper, h0] at hsc
      exact ((Units.mul_right_eq_zero _).1 hsc.symm)
    · unfold weightAt; rw [ite_eq_right_iff.2 (fun h => absurd h hx')]

/-! ## The weight on `(ℤ/M)³` -/

/-- The weight as a function of residues modulo `M`. -/
def stageF (M : ℕ) (W : B a b → O) (e₀ e₁ e₂ : B a b) (ρ : ZMod M × ZMod M × ZMod M) : O :=
  W (xc e₀ e₁ e₂ ((ρ.1.val : ℤ), (ρ.2.1.val : ℤ), (ρ.2.2.val : ℤ)))

omit [CommRing O] in
theorem stageF_coe (M : ℕ) [NeZero M] (W : B a b → O) (e₀ e₁ e₂ : B a b)
    (hper : ∀ y y' : ℤ × ℤ × ℤ, W (xc e₀ e₁ e₂ (y + (M : ℤ) • y')) = W (xc e₀ e₁ e₂ y))
    (y : ℤ × ℤ × ℤ) :
    stageF M W e₀ e₁ e₂ ((y.1 : ZMod M), (y.2.1 : ZMod M), (y.2.2 : ZMod M)) =
      W (xc e₀ e₁ e₂ y) := by
  unfold stageF
  simp only [ZMod.val_intCast]
  have hy : y = (y.1 % (M : ℤ), y.2.1 % (M : ℤ), y.2.2 % (M : ℤ)) +
      (M : ℤ) • (y.1 / (M : ℤ), y.2.1 / (M : ℤ), y.2.2 / (M : ℤ)) := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      add_comm (_ % (M : ℤ))] <;> exact (Int.mul_ediv_add_emod _ _).symm
  conv_rhs => rw [hy]
  rw [hper]

theorem stageF_unit (M : ℕ) [NeZero M] (W : B a b → O) (e₀ e₁ e₂ : B a b)
    (hper : ∀ y y' : ℤ × ℤ × ℤ, W (xc e₀ e₁ e₂ (y + (M : ℤ) • y')) = W (xc e₀ e₁ e₂ y))
    (α : ℕ → O)
    (hsc : ∀ n : ℕ, Nat.Coprime n M → ∀ y : ℤ × ℤ × ℤ,
      W (xc e₀ e₁ e₂ ((n : ℤ) • y)) = α n * W (xc e₀ e₁ e₂ y))
    (d : ZMod M) (hd : IsUnit d) (ρ : ZMod M × ZMod M × ZMod M) :
    stageF M W e₀ e₁ e₂ (d * ρ.1, d * ρ.2.1, d * ρ.2.2) = α d.val * stageF M W e₀ e₁ e₂ ρ := by
  have hcop : Nat.Coprime d.val M := by
    obtain ⟨u, rfl⟩ := hd
    exact ZMod.val_coe_unit_coprime u
  have h1 : (d * ρ.1, d * ρ.2.1, d * ρ.2.2) =
      ((((d.val : ℤ) * ρ.1.val : ℤ) : ZMod M), (((d.val : ℤ) * ρ.2.1.val : ℤ) : ZMod M),
        (((d.val : ℤ) * ρ.2.2.val : ℤ) : ZMod M)) := by
    simp
  rw [h1, stageF_coe M W e₀ e₁ e₂ hper
    ((d.val : ℤ) * ρ.1.val, (d.val : ℤ) * ρ.2.1.val, (d.val : ℤ) * ρ.2.2.val)]
  rw [show (((d.val : ℤ) * ρ.1.val, (d.val : ℤ) * ρ.2.1.val, (d.val : ℤ) * ρ.2.2.val) :
      ℤ × ℤ × ℤ) = (d.val : ℤ) • ((ρ.1.val : ℤ), (ρ.2.1.val : ℤ), (ρ.2.2.val : ℤ)) by
      simp [Prod.smul_mk]]
  rw [hsc d.val hcop]
  rfl

end ZInQ.Contrib.OneProof.Ms3HalfWeight.Ternary
