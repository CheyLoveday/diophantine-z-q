import ZInQKernel.Contrib.OneProof.K16KatoH2TorsionEll
import ZInQKernel.Contrib.OneProof.K16KatoModularLevel
import ZInQKernel.Contrib.OneProof.RC.Even.EllMilneConstrainedDefs
import ZInQKernel.Contrib.OneProof.RC.Even.EllPlaces

/-! # Good reduction of the twist curves `E_ℓ^{(h)}` and the primes of `2·ellFamilyM ℓ fam`

For the faithfulness reading "`T₂E(χ_x)` is unramified outside `2·ellFamilyM ℓ fam`", applied to the twist
curve `qtwist (Ecurve ℓ) h_x` itself. PROVED:

* `ellWaZ a` (the integral model `y² = x³ + 2a x² − 3a² x`), `ellWaZ_map`, `ellWaZ_Δ` (`Δ = 2304 a⁶`);
* `ellWaZ_map_qtwist`: the literal integral model, `(ellWaZ (ℓh)) ⊗ ℚ = qtwist (Ecurve ℓ) h`
  (`= GaloisPT.ellE ℓ h`, a reducible abbreviation of the same term);
* **(F2a) `padicValRat_qtwist_ecurve_Δ`**: `v_p(Δ(qtwist (Ecurve ℓ) h)) = 0` for every prime `p ∤ 6ℓh`
  (`h ∈ ℤ`), from `Δ(ellWaZ (ℓh)) = 2⁸·3²·(ℓh)⁶`; also in `EllGoodAt` form, `ellGoodAt_qtwist_ecurve`;
* **(F2b) `dvd_two_ellFamilyM`**, `primeFactors_subset_two_ellFamilyM`: every prime dividing `6ℓ·h_x`
  divides `2·ellFamilyM ℓ fam = 6ℓ·familyF fam`, since `|h_x| ∣ familyF fam`;
* `ellGoodAt_qtwist_of_not_mem`: `EllGoodAt (qtwist (Ecurve ℓ) h_x) p` for every prime
  `p ∉ prime(2·ellFamilyM ℓ fam)`;
* `ellUnram_qtwist_of_universal`: the same at every `x` from the universal form
  `∀ E [E.IsElliptic] S, MilneEC2Prop81C E S` of the printed statement (Milne EC2 Prop. 8.1 holds for
  every `E/ℚ`);
* **(F2) consumer `ellUnram_qtwist_of_milne81C`**: from the instance
  `MilneEC2Prop81C (qtwist (Ecurve ℓ) h_x) (2·ellFamilyM ℓ fam).primeFactors` of the printed leaf (Milne,
  *Elliptic Curves*, 2nd ed., Prop. 8.1, constrained form), with its side conditions discharged here (the
  integral model `ellWaZ (ℓ h_x)`, `2 ∈ S`, unit discriminant outside `S`), every `ℚ(E_ℓ^{(h_x)}[2ⁿ])` is
  unramified outside `prime(2·ellFamilyM ℓ fam)`.

Local instances: none.
-/

noncomputable section

namespace ZInQ.Contrib.K16KatoTwist

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.Even ZInQ.Contrib.K16KatoModular
  ZInQ.Contrib.CloudB3RC53 WeierstrassCurve

/-- The integral model `y² = x³ + 2a x² − 3a² x` of `W_a`. -/
def ellWaZ (a : ℤ) : WeierstrassCurve ℤ where
  a₁ := 0
  a₂ := 2 * a
  a₃ := 0
  a₄ := -3 * a ^ 2
  a₆ := 0

theorem ellWaZ_map (a : ℤ) : (ellWaZ a).map (Int.castRingHom ℚ) = ellWa (a : ℚ) := by
  ext <;> simp [ellWaZ, ellWa]

theorem ellWaZ_Δ (a : ℤ) : (ellWaZ a).Δ = 2304 * a ^ 6 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, ellWaZ]
  ring

/-- The literal integral model of the twist curve: `(ellWaZ (ℓh)) ⊗ ℚ = qtwist (Ecurve ℓ) h` (PROVED). -/
theorem ellWaZ_map_qtwist (ℓ : ℕ) (h : ℤ) :
    (ellWaZ (ℓ * h)).map (Int.castRingHom ℚ) = qtwist (Ecurve ℓ) (h : ℚ) := by
  rw [ellWaZ_map, katoTw_qtwist_ecurve]
  push_cast
  rfl

theorem not_dvd_ellWaZ_Δ (ℓ : ℕ) (h : ℤ) {p : ℕ} (hp : p.Prime) (hpd : ¬ (p : ℤ) ∣ 6 * ℓ * h) :
    ¬ (p : ℤ) ∣ (ellWaZ (ℓ * h)).Δ := by
  rw [ellWaZ_Δ]
  intro hd
  apply hpd
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h2304 : (2304 : ℤ) = 6 ^ 2 * 2 ^ 6 := by norm_num
  rw [h2304] at hd
  rcases hpz.dvd_or_dvd hd with h1 | h1
  · rcases hpz.dvd_or_dvd h1 with h2 | h2
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hpz.dvd_of_dvd_pow h2) _) _
    · have h3 : (p : ℤ) ∣ 2 := hpz.dvd_of_dvd_pow h2
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (h3.trans (by norm_num)) _) _
  · have h4 : (p : ℤ) ∣ ℓ * h := hpz.dvd_of_dvd_pow h1
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right h4 _

/-- **(F2a), discriminant form** (PROVED): `v_p(Δ(E_ℓ^{(h)})) = 0` for every prime `p ∤ 6ℓh`, for the
literal curve `qtwist (Ecurve ℓ) h` (`= GaloisPT.ellE ℓ h`). -/
theorem padicValRat_qtwist_ecurve_Δ (ℓ : ℕ) (h : ℤ) {p : ℕ} (hp : p.Prime)
    (hpd : ¬ (p : ℤ) ∣ 6 * ℓ * h) : padicValRat p (qtwist (Ecurve ℓ) (h : ℚ)).Δ = 0 := by
  rw [← ellWaZ_map_qtwist, map_Δ, eq_intCast, padicValRat.of_int]
  have : Fact p.Prime := ⟨hp⟩
  rw [padicValInt.eq_zero_of_not_dvd (by exact_mod_cast not_dvd_ellWaZ_Δ ℓ h hp hpd)]
  rfl

/-- **(F2a)** `E_ℓ^{(h)}` has good reduction at every prime `p ∤ 6ℓh` (PROVED). -/
theorem ellGoodAt_qtwist_ecurve (ℓ : ℕ) (h : ℤ) {p : ℕ} (hp : p.Prime)
    (hpd : ¬ (p : ℤ) ∣ 6 * ℓ * h) : EllGoodAt (qtwist (Ecurve ℓ) (h : ℚ)) p := by
  exact ⟨ellWaZ (ℓ * h), 1, by rw [one_smul, ellWaZ_map_qtwist], not_dvd_ellWaZ_Δ ℓ h hp hpd⟩

variable {N : ℕ}

/-- **(F2b)** every prime dividing `6ℓ·h_x` divides `2·ellFamilyM ℓ fam` (PROVED). -/
theorem dvd_two_ellFamilyM (ℓ : ℕ) (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) {p : ℕ}
    (hd : (p : ℤ) ∣ 6 * ℓ * fam.h x) : p ∣ 2 * ellFamilyM ℓ fam := by
  have h1 : p ∣ 6 * ℓ * (fam.h x).natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hd
    simpa [Int.natAbs_mul] using this
  have h2 : 6 * ℓ * (fam.h x).natAbs ∣ 2 * ellFamilyM ℓ fam := by
    rw [ellFamilyM, show 2 * (3 * ℓ * familyF fam) = 6 * ℓ * familyF fam by ring]
    exact mul_dvd_mul_left _ (natAbs_dvd_familyF fam x)
  exact h1.trans h2

theorem primeFactors_subset_two_ellFamilyM {ℓ : ℕ} (hℓ : ℓ ≠ 0) (fam : BinaryFamily N)
    (x : Fin fam.b → ZMod 2) :
    (6 * ℓ * (fam.h x).natAbs).primeFactors ⊆ (2 * ellFamilyM ℓ fam).primeFactors := by
  intro p hp
  obtain ⟨hpp, hpd, -⟩ := Nat.mem_primeFactors.mp hp
  refine Nat.mem_primeFactors.mpr ⟨hpp, dvd_two_ellFamilyM ℓ fam x ?_, ?_⟩
  · rw [← Int.natAbs_dvd_natAbs]
    simpa [Int.natAbs_mul] using hpd
  · exact mul_ne_zero two_ne_zero (ellFamilyM_ne_zero hℓ fam)

/-- `E_ℓ^{(h_x)}` has good reduction outside `prime(2·ellFamilyM ℓ fam)` (PROVED). -/
theorem ellGoodAt_qtwist_of_not_mem (ℓ : ℕ) (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2)
    {p : ℕ} (hp : p.Prime) (hpS : ¬ p ∣ 2 * ellFamilyM ℓ fam) :
    EllGoodAt (qtwist (Ecurve ℓ) (fam.h x : ℚ)) p :=
  ellGoodAt_qtwist_ecurve ℓ (fam.h x) hp (fun hd => hpS (dvd_two_ellFamilyM ℓ fam x hd))

/-- **(F2c) consumer**: from the instance of the printed leaf `MilneEC2Prop81C` at the twist curve and
`S = prime(2·ellFamilyM ℓ fam)`, every `ℚ(E_ℓ^{(h_x)}[2ⁿ])` is unramified outside `S` (PROVED; the side
conditions of the constrained node are discharged here). -/
theorem ellUnram_qtwist_of_milne81C {ℓ : ℕ} (hℓ : 0 < ℓ) (fam : BinaryFamily N)
    (x : Fin fam.b → ZMod 2) (hh : (fam.h x : ℚ) ≠ 0)
    (hM : @MilneEC2Prop81C (qtwist (Ecurve ℓ) (fam.h x : ℚ))
      (katoTw_qtwist_ecurve_isElliptic hℓ hh) (2 * ellFamilyM ℓ fam).primeFactors) :
    @EllUnramifiedOutside (qtwist (Ecurve ℓ) (fam.h x : ℚ)) (AlgebraicClosure ℚ) _ _ _ _
      (katoTw_qtwist_ecurve_isElliptic hℓ hh) (2 * ellFamilyM ℓ fam).primeFactors := by
  have hS0 : 2 * ellFamilyM ℓ fam ≠ 0 := mul_ne_zero two_ne_zero (ellFamilyM_ne_zero hℓ.ne' fam)
  refine hM (ellWaZ (ℓ * fam.h x)) (ellWaZ_map_qtwist ℓ (fam.h x))
    (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_right 2 _, hS0⟩) ?_
  intro p hp hpS
  refine padicValRat_qtwist_ecurve_Δ ℓ (fam.h x) hp fun hd => hpS ?_
  exact Nat.mem_primeFactors.mpr ⟨hp, dvd_two_ellFamilyM ℓ fam x hd, hS0⟩

/-- **F2 at every constituent from the universal form of Milne's Prop. 8.1** (PROVED): if the printed
statement holds for every elliptic curve over `ℚ` and every `S`, then every `ℚ(E_ℓ^{(h_x)}[2ⁿ])` is
unramified outside `prime(2·ellFamilyM ℓ fam)`. -/
theorem ellUnram_qtwist_of_universal {ℓ : ℕ} (hℓ : 0 < ℓ) (fam : BinaryFamily N)
    (x : Fin fam.b → ZMod 2) (hh : (fam.h x : ℚ) ≠ 0)
    (h81 : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (S : Finset ℕ), MilneEC2Prop81C E S) :
    @EllUnramifiedOutside (qtwist (Ecurve ℓ) (fam.h x : ℚ)) (AlgebraicClosure ℚ) _ _ _ _
      (katoTw_qtwist_ecurve_isElliptic hℓ hh) (2 * ellFamilyM ℓ fam).primeFactors :=
  ellUnram_qtwist_of_milne81C hℓ fam x hh
    (@h81 _ (katoTw_qtwist_ecurve_isElliptic hℓ hh) _)

end ZInQ.Contrib.K16KatoTwist
