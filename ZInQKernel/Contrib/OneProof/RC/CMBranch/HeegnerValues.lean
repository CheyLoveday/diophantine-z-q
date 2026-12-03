import ZInQKernel.Contrib.OneProof.RC.CMBranch.Primitivity
import ZInQKernel.Contrib.OneProof.RC.CMBranch.ScaledPoints
import ZInQKernel.Contrib.OneProof.RC.HeegnerAnchor.Conductors

/-! Values of the level-`Nℓ` coordinates `j(ℓτ)` and `j(Nℓτ)` at a Heegner point: singular moduli of
the order of conductor `cℓ`. -/

noncomputable section

open ZInQ.Contrib.CloudB3RC53.CST

namespace ZInQ.Manuscript.RC.CMBranch

/-- A gcd of three integers is one when every common prime divisor leads to a contradiction. -/
theorem gcd_three_eq_one {u v w : ℤ}
    (h : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ u → (p : ℤ) ∣ v → (p : ℤ) ∣ w → False) :
    Int.gcd (Int.gcd u v) w = 1 := by
  rw [Nat.eq_one_iff_not_exists_prime_dvd]
  intro p hp hpg
  have hpg' : (p : ℤ) ∣ (Int.gcd (Int.gcd u v) w : ℤ) := by exact_mod_cast hpg
  have h1 : (p : ℤ) ∣ (Int.gcd u v : ℤ) := hpg'.trans (Int.gcd_dvd_left _ _)
  exact h p hp (h1.trans (Int.gcd_dvd_left _ _)) (h1.trans (Int.gcd_dvd_right _ _))
    (hpg'.trans (Int.gcd_dvd_right _ _))

theorem prime_dvd_of_dvd_three {A B C : ℤ} (hprim : Int.gcd (Int.gcd A B) C = 1) {p : ℕ}
    (hp : p.Prime) (hA : (p : ℤ) ∣ A) (hB : (p : ℤ) ∣ B) (hC : (p : ℤ) ∣ C) : False := by
  have : (p : ℤ) ∣ (Int.gcd (Int.gcd A B) C : ℤ) :=
    Int.dvd_coe_gcd (Int.dvd_coe_gcd hA hB) hC
  rw [hprim, Nat.cast_one] at this
  exact (Nat.prime_iff_prime_int.mp hp).not_dvd_one this

theorem dvd_of_dvd_mul_prime {p ℓ : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) (hne : p ≠ ℓ) {x : ℤ}
    (h : (p : ℤ) ∣ ℓ * x) : (p : ℤ) ∣ x := by
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h with h1 | h1
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hp hℓ).mp (by exact_mod_cast h1)) hne
  · exact h1

/-- **Values at a Heegner point.** For a prime `ℓ` dividing neither `A` nor `N`, `j(ℓτ)` and `j(Nℓτ)`
are singular moduli of the order of conductor `cℓ`. -/
theorem scaled_values {K : Type} [Field K] [NumberField K] (hk : Module.finrank ℚ K = 2)
    (hc : NumberField.IsTotallyComplex K) (κ : K →+* ℂ) {c N ℓ : ℕ} [NeZero c] [NeZero N]
    [NeZero ℓ] [NeZero (c * ℓ)] [NeZero (N * ℓ)] (hℓ : ℓ.Prime) {A B C : ℤ}
    (hd : NumberField.discr K * (c : ℤ) ^ 2 < 0)
    (hcop : IsCoprime (NumberField.discr K * (c : ℤ) ^ 2) N)
    (h : IsHeegnerForm N (NumberField.discr K * (c : ℤ) ^ 2) A B C)
    (hℓA : ¬ (ℓ : ℤ) ∣ A) (hℓN : ¬ (ℓ : ℤ) ∣ N) :
    (∃ J, X0Model.analyticJ (X0Model.dilate ℓ (cmPoint A B (NumberField.discr K * (c : ℤ) ^ 2))) =
      CMField2.singularModulus (conductorOrder K (c * ℓ)) hk hc κ J) ∧
    (∃ J, X0Model.analyticJ
        (X0Model.dilate (N * ℓ) (cmPoint A B (NumberField.discr K * (c : ℤ) ^ 2))) =
      CMField2.singularModulus (conductorOrder K (c * ℓ)) hk hc κ J) := by
  set d := NumberField.discr K * (c : ℤ) ^ 2 with hd_def
  obtain ⟨hA, ⟨a, ha⟩, hdisc⟩ := isHeegnerForm_clauses h
  have hprim := heegner_primitive (conductorOrder K c) hk hc
    (HeegnerAnchor.conductorOrder_discr hk c) hd hcop h
  have hBN := CMField2.heegner_middle_coprime hcop h
  have hO' : (conductorOrder K (c * ℓ)).discr = (ℓ : ℤ) ^ 2 * d := by
    rw [HeegnerAnchor.conductorOrder_discr hk (c * ℓ), hd_def]
    push_cast
    ring
  have hℓpos : (0 : ℤ) < ℓ := by exact_mod_cast hℓ.pos
  have hd' : (ℓ : ℤ) ^ 2 * d < 0 := mul_neg_of_pos_of_neg (by positivity) hd
  have hN : (0 : ℤ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hap : 0 < a := by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hN.le hn)) (ha ▸ hA)
  have hℓa : ¬ (ℓ : ℤ) ∣ a := fun h' => hℓA (ha ▸ h'.mul_left _)
  -- the point `ℓτ`
  have hpt1 := dilate_cmPoint_scale ℓ (B := B) hA hd
  refine ⟨?_, ?_⟩
  · have hdisc1 : ((ℓ : ℤ) * B) ^ 2 - 4 * A * ((ℓ : ℤ) ^ 2 * C) = (ℓ : ℤ) ^ 2 * d := by
      rw [← hdisc]
      ring
    obtain ⟨ω, hωO, hgen, hroot, hκω⟩ :=
      CMField2.exists_heegner_generator_in_embedding (conductorOrder K (c * ℓ)) hk hc κ hO' hd'
        hdisc1
    have hgcd : Int.gcd ((Int.gcd A ((ℓ : ℤ) * B) : ℕ) : ℤ) ((ℓ : ℤ) ^ 2 * C) = 1 := by
      apply gcd_three_eq_one
      intro p hp h1 h2 h3
      have hne : p ≠ ℓ := by
        rintro rfl
        exact hℓA h1
      exact prime_dvd_of_dvd_three hprim hp h1 (dvd_of_dvd_mul_prime hp hℓ hne h2)
        (dvd_of_dvd_mul_prime hp hℓ hne (dvd_of_dvd_mul_prime hp hℓ hne (by
          rw [pow_two, mul_assoc] at h3
          exact h3)))
    rw [hpt1]
    exact CMField2.analyticJ_eq_singularModulus_of_generator (conductorOrder K (c * ℓ)) hk hc κ
      (a := A) (B := (ℓ : ℤ) * B) (c := (ℓ : ℤ) ^ 2 * C) (d := (ℓ : ℤ) ^ 2 * d)
      hA hd' ω hωO hgen hroot hκω hgcd
  · have hdisc2 : ((ℓ : ℤ) * B) ^ 2 - 4 * a * ((ℓ : ℤ) ^ 2 * (N * C)) = (ℓ : ℤ) ^ 2 * d := by
      rw [← hdisc, ha]
      ring
    obtain ⟨ω, hωO, hgen, hroot, hκω⟩ :=
      CMField2.exists_heegner_generator_in_embedding (conductorOrder K (c * ℓ)) hk hc κ hO' hd'
        hdisc2
    have hgcd : Int.gcd ((Int.gcd a ((ℓ : ℤ) * B) : ℕ) : ℤ) ((ℓ : ℤ) ^ 2 * (N * C)) = 1 := by
      apply gcd_three_eq_one
      intro p hp h1 h2 h3
      have hne : p ≠ ℓ := by
        rintro rfl
        exact hℓa h1
      have hpB := dvd_of_dvd_mul_prime hp hℓ hne h2
      have hpNC : (p : ℤ) ∣ N * C :=
        dvd_of_dvd_mul_prime hp hℓ hne (dvd_of_dvd_mul_prime hp hℓ hne (by
          rw [pow_two, mul_assoc] at h3
          exact h3))
      have hpN : ¬ (p : ℤ) ∣ N := by
        intro hpN
        obtain ⟨u, v, huv⟩ := hBN
        have : (p : ℤ) ∣ 1 := by
          rw [← huv]
          exact dvd_add (hpB.mul_left u) (hpN.mul_left v)
        exact (Nat.prime_iff_prime_int.mp hp).not_dvd_one this
      have hpC : (p : ℤ) ∣ C :=
        ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hpNC).resolve_left hpN
      exact prime_dvd_of_dvd_three hprim hp (ha ▸ h1.mul_left _) hpB hpC
    rw [dilate_dilate N ℓ, hpt1, CMField2.dilate_cmPoint_eq hA ha hd']
    exact CMField2.analyticJ_eq_singularModulus_of_generator (conductorOrder K (c * ℓ)) hk hc κ
      (a := a) (B := (ℓ : ℤ) * B) (c := (ℓ : ℤ) ^ 2 * (N * C)) (d := (ℓ : ℤ) ^ 2 * d)
      hap hd' ω hωO hgen hroot hκω hgcd

end ZInQ.Manuscript.RC.CMBranch
