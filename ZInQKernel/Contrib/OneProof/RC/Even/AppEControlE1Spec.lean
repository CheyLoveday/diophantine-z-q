import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlE1Aug
import ZInQKernel.Contrib.OneProof.K16KatoZDE1
import ZInQKernel.Contrib.OneProof.RC.Even.AppEEllKatoChoice

/-! # App. E control step, steps 1 and 6 (part 2): the specialized (E.1) and its Euler factors

**Step 1.** Kato's norm relation (E.1) in `𝐇¹_nat(T(χ)) = katoNAH M E' χ hχ 1` reads
`x_{D'} = (∏_{ℓ ∈ S} E_ℓ) • x_D` with `E_ℓ = katoEulerFullD (a_ℓ) (c_ℓ) ℓ`
(`katoZDE1_nat`, and its dyadic form with `c_ℓ = ψ(ℓ) ψ₂(ℓ)`). Specializing at the trivial
character (`δ ↦ 1`, `t = 0`) gives, by the `ε`-semilinearity of `katoSpecialize`,
`Sp(x_{D'}) = (∏_{ℓ ∈ S} ε(E_ℓ)) • Sp(x_D)` (`katoSpecialize_E1`). The relation is taken as an
input equation, for arbitrary classes and an arbitrary per-prime value function `c`.

**Step 6.** For `E' = E_ℓ : y² = x³ + 2ℓx² − 3ℓ²x` and a prime `q ∤ 6ℓh` with `c_q = (h/q)`
(Legendre symbol `legendreSym q h`):
`ε(E_q) = 1 − a_q (h/q) q⁻¹ + q⁻¹ = #E^h(𝔽_q) / q` (`trivAug_katoEulerFullD_twist`), using
`a_q = q + 1 − #E_ℓ(𝔽_q)` (`KatoNewformRep.a_good` on the integral model, `Δ = 2⁸3²ℓ⁶`) and
`eulerFactor_twist_eq`. Hence `katoSpecialize_E1_twist`:
`Sp(x_{D'}) = (∏_{q ∈ S} #E^h(𝔽_q) q⁻¹) • Sp(x_D)`, and the inverse-free form
`(∏ q) • Sp(x_{D'}) = (∏ #E^h(𝔽_q)) • Sp(x_D)`.
-/

universe u

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.K16LocalCone
  ZInQ.Contrib.K16KatoModular ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.CloudB3RC53

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

/-! ## Euler factors at good primes of `E_ℓ` (step 6) -/

section Ell

/-- The integral model `y² = x³ + 2ℓx² − 3ℓ²x` of `E_ℓ` has generic fibre `Ecurve ℓ`. -/
theorem ellModelZ_map (ℓ : ℕ) :
    ({ a₁ := 0, a₂ := 2 * (ℓ : ℤ), a₃ := 0, a₄ := -3 * (ℓ : ℤ) ^ 2, a₆ := 0 } :
      WeierstrassCurve ℤ).map (Int.castRingHom ℚ) = Ecurve ℓ := by
  ext <;> simp [ZInQ.Manuscript.curve]

/-- Its discriminant is `Δ = 2⁸ 3² ℓ⁶`. -/
theorem ellModelZ_Δ (ℓ : ℕ) :
    ({ a₁ := 0, a₂ := 2 * (ℓ : ℤ), a₃ := 0, a₄ := -3 * (ℓ : ℤ) ^ 2, a₆ := 0 } :
      WeierstrassCurve ℤ).Δ = 2304 * (ℓ : ℤ) ^ 6 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  ring

/-- A prime `q ∤ 6ℓ` does not divide the discriminant of the integral model. -/
theorem not_dvd_ellModelZ_Δ {ℓ q : ℕ} (hq : q.Prime) (hq6 : ¬q ∣ 6) (hqℓ : ¬q ∣ ℓ) :
    ¬(q : ℤ) ∣ ({ a₁ := 0, a₂ := 2 * (ℓ : ℤ), a₃ := 0, a₄ := -3 * (ℓ : ℤ) ^ 2, a₆ := 0 } :
      WeierstrassCurve ℤ).Δ := by
  rw [ellModelZ_Δ]
  intro hdvd
  have h2304 : (2304 : ℤ) * (ℓ : ℤ) ^ 6 = ((6 ^ 2 * 2 ^ 6 * ℓ ^ 6 : ℕ) : ℤ) := by
    push_cast
    ring
  rw [h2304] at hdvd
  rcases (Nat.Prime.dvd_mul hq).mp (Int.natCast_dvd_natCast.mp hdvd) with h1 | h1
  · rcases (Nat.Prime.dvd_mul hq).mp h1 with h2 | h2
    · exact hq6 (hq.dvd_of_dvd_pow h2)
    · exact hq6 (dvd_trans (hq.dvd_of_dvd_pow h2) (by norm_num))
  · exact hqℓ (hq.dvd_of_dvd_pow h1)

/-- **`a_q = q + 1 − #E_ℓ(𝔽_q)`** at a prime `q ∤ 6ℓ` (`KatoNewformRep.a_good` on the integral
model). -/
theorem newformRep_a_eq {ℓ : ℕ} (W : KatoNewformRep (Ecurve ℓ)) {q : ℕ} (hq : q.Prime)
    (hq6 : ¬q ∣ 6) (hqℓ : ¬q ∣ ℓ) :
    W.a q = (q : ℤ) + 1 - (ellReductionCount
      { a₁ := 0, a₂ := 2 * (ℓ : ℤ), a₃ := 0, a₄ := -3 * (ℓ : ℤ) ^ 2, a₆ := 0 } q : ℤ) :=
  W.a_good _ (ellModelZ_map ℓ) q hq (not_dvd_ellModelZ_Δ hq hq6 hqℓ)

/-- `qinvZ2 q = q⁻¹` in `ℚ₂`. -/
theorem qinvZ2_coe (q : ℕ) (hq : Odd q) : ((qinvZ2 q hq : ℤ_[2]) : ℚ_[2]) = (q : ℚ_[2])⁻¹ := by
  have h : (q : ℤ_[2]) * qinvZ2 q hq = 1 := IsUnit.mul_val_inv _
  have h' : (q : ℚ_[2]) * (qinvZ2 q hq : ℚ_[2]) = 1 := by
    have h'' := congrArg (fun x : ℤ_[2] => (x : ℚ_[2])) h
    simpa only [PadicInt.coe_mul, PadicInt.coe_natCast, PadicInt.coe_one] using h''
  exact eq_inv_of_mul_eq_one_right h'

theorem odd_of_prime_of_not_dvd_six {q : ℕ} (hq : q.Prime) (hq6 : ¬q ∣ 6) : Odd q :=
  hq.odd_of_ne_two fun h2 => hq6 (by rw [h2]; norm_num)

/-- **Step 6 at a good prime (`ℚ₂` form).** For a prime `q ∤ 6ℓ`, `q ∤ h`, and a character value
`c = (h/q)`: `ε(1 − a_q c q⁻¹ [q]⁻¹ + q⁻¹ [q]⁻²) = #E^h(𝔽_q) / q`. -/
theorem trivAug_katoEulerFullD_twist {ℓ : ℕ} (W : KatoNewformRep (Ecurve ℓ)) {q : ℕ}
    [hqp : Fact q.Prime] (hq6 : ¬q ∣ 6) (hqℓ : ¬q ∣ ℓ) {h : ℤ} (hqh : ¬(q : ℤ) ∣ h)
    {c : ℤ_[2]} (hc : c = ((legendreSym q h : ℤ) : ℤ_[2])) :
    ((trivAug (katoEulerFullD (W.a q) c q) : ℤ_[2]) : ℚ_[2]) =
      (ellReductionCount (ecurveTwistZ ℓ h) q : ℚ_[2]) / q := by
  have hodd : Odd q := odd_of_prime_of_not_dvd_six hqp.out hq6
  have hL : legendreSym q h = 1 ∨ legendreSym q h = -1 :=
    legendreSym.eq_one_or_neg_one q fun h0 =>
      hqh ((ZMod.intCast_zmod_eq_zero_iff_dvd h q).mp h0)
  have key := congrArg (fun x : ℚ => (x : ℚ_[2])) (eulerFactor_twist_eq hq6 ℓ h hqℓ hqh)
  rw [trivAug_katoEulerFullD_of_odd _ _ hodd, newformRep_a_eq W hqp.out hq6 hqℓ, hc]
  push_cast [qinvZ2_coe] at key ⊢
  rcases hL with hL | hL <;> rw [hL] at key ⊢ <;> push_cast at key ⊢ <;> linear_combination key

/-- **Step 6 at a good prime (`ℤ₂` form)**: `ε(E_q) · q = #E^h(𝔽_q)`. -/
theorem trivAug_katoEulerFullD_twist_mul {ℓ : ℕ} (W : KatoNewformRep (Ecurve ℓ)) {q : ℕ}
    [hqp : Fact q.Prime] (hq6 : ¬q ∣ 6) (hqℓ : ¬q ∣ ℓ) {h : ℤ} (hqh : ¬(q : ℤ) ∣ h)
    {c : ℤ_[2]} (hc : c = ((legendreSym q h : ℤ) : ℤ_[2])) :
    trivAug (katoEulerFullD (W.a q) c q) * q =
      (ellReductionCount (ecurveTwistZ ℓ h) q : ℤ_[2]) := by
  have hq0 : (q : ℚ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr hqp.out.ne_zero
  apply PadicInt.ext
  rw [PadicInt.coe_mul, trivAug_katoEulerFullD_twist W hq6 hqℓ hqh hc, PadicInt.coe_natCast,
    PadicInt.coe_natCast, div_mul_cancel₀ _ hq0]

/-- **Step 6 at a good prime (`ℤ₂` form with `q⁻¹`)**: `ε(E_q) = #E^h(𝔽_q) · q⁻¹`, `q⁻¹ ∈ ℤ₂`. -/
theorem trivAug_katoEulerFullD_twist_eq {ℓ : ℕ} (W : KatoNewformRep (Ecurve ℓ)) {q : ℕ}
    [hqp : Fact q.Prime] (hq6 : ¬q ∣ 6) (hqℓ : ¬q ∣ ℓ) {h : ℤ} (hqh : ¬(q : ℤ) ∣ h)
    {c : ℤ_[2]} (hc : c = ((legendreSym q h : ℤ) : ℤ_[2])) :
    trivAug (katoEulerFullD (W.a q) c q) =
      (ellReductionCount (ecurveTwistZ ℓ h) q : ℤ_[2]) * (q : ℤ_[2]).inv := by
  have hn : ‖(q : ℤ_[2])‖ = 1 := PadicInt.isUnit_iff.mp
    (isUnit_natCast_padicInt_two_of_odd (odd_of_prime_of_not_dvd_six hqp.out hq6))
  rw [← trivAug_katoEulerFullD_twist_mul W hq6 hqℓ hqh hc, mul_assoc, PadicInt.mul_inv hn,
    mul_one]

/-- **The scalar of the specialized (E.1) in `ℚ₂`**: `∏_{q ∈ S} ε(E_q) = ∏_{q ∈ S} #E^h(𝔽_q)/q`. -/
theorem trivAug_prod_katoEulerFullD_twist {ℓ : ℕ} (W : KatoNewformRep (Ecurve ℓ)) {S : Finset ℕ}
    {cv : ℕ → ℤ_[2]} {h : ℤ} (hS : ∀ q ∈ S, q.Prime) (h6 : ∀ q ∈ S, ¬q ∣ 6)
    (hℓ : ∀ q ∈ S, ¬q ∣ ℓ) (hh : ∀ q ∈ S, ¬(q : ℤ) ∣ h)
    (hcv : ∀ q ∈ S, ∀ _ : Fact q.Prime, cv q = ((legendreSym q h : ℤ) : ℤ_[2])) :
    ((∏ q ∈ S, trivAug (katoEulerFullD (W.a q) (cv q) q) : ℤ_[2]) : ℚ_[2]) =
      ∏ q ∈ S, (ellReductionCount (ecurveTwistZ ℓ h) q : ℚ_[2]) / q :=
  (map_prod PadicInt.Coe.ringHom _ S).trans (Finset.prod_congr rfl fun q hq =>
    trivAug_katoEulerFullD_twist (hqp := ⟨hS q hq⟩) W (h6 q hq) (hℓ q hq) (hh q hq)
      (hcv q hq ⟨hS q hq⟩))

/-- The `ℤ₂` form of the scalar: `∏_{q ∈ S} ε(E_q) = ∏_{q ∈ S} #E^h(𝔽_q) · q⁻¹`. -/
theorem trivAug_prod_katoEulerFullD_twist_eq {ℓ : ℕ} (W : KatoNewformRep (Ecurve ℓ))
    {S : Finset ℕ} {cv : ℕ → ℤ_[2]} {h : ℤ} (hS : ∀ q ∈ S, q.Prime) (h6 : ∀ q ∈ S, ¬q ∣ 6)
    (hℓ : ∀ q ∈ S, ¬q ∣ ℓ) (hh : ∀ q ∈ S, ¬(q : ℤ) ∣ h)
    (hcv : ∀ q ∈ S, ∀ _ : Fact q.Prime, cv q = ((legendreSym q h : ℤ) : ℤ_[2])) :
    ∏ q ∈ S, trivAug (katoEulerFullD (W.a q) (cv q) q) =
      ∏ q ∈ S, (ellReductionCount (ecurveTwistZ ℓ h) q : ℤ_[2]) * (q : ℤ_[2]).inv :=
  Finset.prod_congr rfl fun q hq =>
    trivAug_katoEulerFullD_twist_eq (hqp := ⟨hS q hq⟩) W (h6 q hq) (hℓ q hq) (hh q hq)
      (hcv q hq ⟨hS q hq⟩)

/-- The inverse-free form: `∏_{q ∈ S} q · ∏_{q ∈ S} ε(E_q) = ∏_{q ∈ S} #E^h(𝔽_q)`. -/
theorem prod_mul_trivAug_prod_katoEulerFullD_twist {ℓ : ℕ} (W : KatoNewformRep (Ecurve ℓ))
    {S : Finset ℕ} {cv : ℕ → ℤ_[2]} {h : ℤ} (hS : ∀ q ∈ S, q.Prime) (h6 : ∀ q ∈ S, ¬q ∣ 6)
    (hℓ : ∀ q ∈ S, ¬q ∣ ℓ) (hh : ∀ q ∈ S, ¬(q : ℤ) ∣ h)
    (hcv : ∀ q ∈ S, ∀ _ : Fact q.Prime, cv q = ((legendreSym q h : ℤ) : ℤ_[2])) :
    (∏ q ∈ S, (q : ℤ_[2])) * ∏ q ∈ S, trivAug (katoEulerFullD (W.a q) (cv q) q) =
      ∏ q ∈ S, (ellReductionCount (ecurveTwistZ ℓ h) q : ℤ_[2]) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q hq => ?_
  rw [mul_comm]
  exact trivAug_katoEulerFullD_twist_mul (hqp := ⟨hS q hq⟩) W (h6 q hq) (hℓ q hq) (hh q hq)
    (hcv q hq ⟨hS q hq⟩)

/-- The new primes `prime(D') \ prime(2DN)` are prime. -/
theorem prime_of_mem_katoNewPrimes {E' : WeierstrassCurve ℚ} {W : KatoNewformRep E'} {D D' q : ℕ}
    (hq : q ∈ katoNewPrimes W D D') : q.Prime :=
  Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1

/-- For `D'` odd, a new prime `q ≠ 3` does not divide `6`. -/
theorem not_dvd_six_of_mem_katoNewPrimes {E' : WeierstrassCurve ℚ} {W : KatoNewformRep E'}
    {D D' q : ℕ} (hq : q ∈ katoNewPrimes W D D') (hodd : Odd D') (h3 : q ≠ 3) : ¬q ∣ 6 := by
  have hp : q.Prime := prime_of_mem_katoNewPrimes hq
  have hdvd : q ∣ D' := Nat.dvd_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1
  intro h6
  have h6' : q ∣ 2 * 3 := h6
  rcases (Nat.Prime.dvd_mul hp).mp h6' with h2 | h3'
  · have hq2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
    subst hq2
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hdvd)
  · exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3')

end Ell

/-! ## The specialized (E.1) (step 1) -/

section E1

variable {E' : WeierstrassCurve ℚ} {M : ℕ} [NeZero M]
  {χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ}
  {hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))}

/-- `r • (s • y) = (r s) • y` for the `ℤ₂`-action on `lim_m H¹(U, F̃_m)`. -/
theorem spLimZ2_mul_apply
    {A : ℕ → ZInQ.Contrib.EtaleFieldGalois.DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)}
    (t : ∀ m, A (m + 1) ⟶ A m) (hA : ∀ m (x : (A m).obj.V), (2 ^ m : ℕ) • x = 0)
    (r s : ℤ_[2]) (y : katoSpLim M t) :
    spLimZ2 M t hA r (spLimZ2 M t hA s y) = spLimZ2 M t hA (r * s) y := by
  rw [map_mul]
  rfl

/-- **The specialized (E.1)** (step 1). For classes `x', x ∈ 𝐇¹_nat(T(χ))` related by Kato's norm
relation `x' = (∏_{ℓ ∈ S} katoEulerFullD (a ℓ) (cv ℓ) ℓ) • x` (input: the conclusion of
`katoZDE1_nat` or of its dyadic form), the specializations satisfy
`Sp(x') = (∏_{ℓ ∈ S} ε(katoEulerFullD (a ℓ) (cv ℓ) ℓ)) • Sp(x)`. -/
theorem katoSpecialize_E1 {a : ℕ → ℤ} {cv : ℕ → ℤ_[2]} {S : Finset ℕ}
    {x' x : katoNAH M E' χ hχ 1}
    (hE1 : x' = (S.toList.map fun ℓ => katoEulerFullD (a ℓ) (cv ℓ) ℓ).prod • x) :
    katoSpecialize M (concτA E' χ hχ) (katoGL_concA_tors E' χ hχ) x' =
      spLimZ2 M (concτA E' χ hχ) (katoGL_concA_tors E' χ hχ)
        (∏ ℓ ∈ S, trivAug (katoEulerFullD (a ℓ) (cv ℓ) ℓ))
        (katoSpecialize M (concτA E' χ hχ) (katoGL_concA_tors E' χ hχ) x) := by
  have hprod : trivAug (S.toList.map fun ℓ => katoEulerFullD (a ℓ) (cv ℓ) ℓ).prod =
      ∏ ℓ ∈ S, trivAug (katoEulerFullD (a ℓ) (cv ℓ) ℓ) := by
    rw [map_list_prod, List.map_map]
    exact Finset.prod_map_toList _ _
  rw [katoSpecialize_eq_of_eq_smul M (concτA E' χ hχ) (katoGL_concA_tors E' χ hχ) hE1, hprod]

end E1

/-! ## The specialized (E.1) for `E_ℓ` with the twisted point counts (steps 1 + 6) -/

section E1Twist

variable {ℓ : ℕ} {M : ℕ} [NeZero M]
  {χ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ}
  {hχ : IsOpen (χ.ker : Set (katoGTOmega ≃ₐ[ℚ] katoGTOmega))}

/-- **Steps 1 + 6.** For `E_ℓ`, classes related by (E.1) with per-prime values `cv`, and
`cv q = (h/q)` at every `q ∈ S` (all `q ∈ S` prime, `q ∤ 6ℓh`):
`Sp(x') = (∏_{q ∈ S} #E^h(𝔽_q) · q⁻¹) • Sp(x)`. -/
theorem katoSpecialize_E1_twist (W : KatoNewformRep (Ecurve ℓ)) {cv : ℕ → ℤ_[2]}
    {S : Finset ℕ} {x' x : katoNAH M (Ecurve ℓ) χ hχ 1}
    (hE1 : x' = (S.toList.map fun q => katoEulerFullD (W.a q) (cv q) q).prod • x) {h : ℤ}
    (hS : ∀ q ∈ S, q.Prime) (h6 : ∀ q ∈ S, ¬q ∣ 6) (hℓ : ∀ q ∈ S, ¬q ∣ ℓ)
    (hh : ∀ q ∈ S, ¬(q : ℤ) ∣ h)
    (hcv : ∀ q ∈ S, ∀ _ : Fact q.Prime, cv q = ((legendreSym q h : ℤ) : ℤ_[2])) :
    katoSpecialize M (concτA (Ecurve ℓ) χ hχ) (katoGL_concA_tors (Ecurve ℓ) χ hχ) x' =
      spLimZ2 M (concτA (Ecurve ℓ) χ hχ) (katoGL_concA_tors (Ecurve ℓ) χ hχ)
        (∏ q ∈ S, (ellReductionCount (ecurveTwistZ ℓ h) q : ℤ_[2]) * (q : ℤ_[2]).inv)
        (katoSpecialize M (concτA (Ecurve ℓ) χ hχ) (katoGL_concA_tors (Ecurve ℓ) χ hχ) x) := by
  rw [katoSpecialize_E1 hE1, trivAug_prod_katoEulerFullD_twist_eq W hS h6 hℓ hh hcv]

/-- **Steps 1 + 6, inverse-free form**:
`(∏_{q ∈ S} q) • Sp(x') = (∏_{q ∈ S} #E^h(𝔽_q)) • Sp(x)`. -/
theorem katoSpecialize_E1_twist_mul (W : KatoNewformRep (Ecurve ℓ)) {cv : ℕ → ℤ_[2]}
    {S : Finset ℕ} {x' x : katoNAH M (Ecurve ℓ) χ hχ 1}
    (hE1 : x' = (S.toList.map fun q => katoEulerFullD (W.a q) (cv q) q).prod • x) {h : ℤ}
    (hS : ∀ q ∈ S, q.Prime) (h6 : ∀ q ∈ S, ¬q ∣ 6) (hℓ : ∀ q ∈ S, ¬q ∣ ℓ)
    (hh : ∀ q ∈ S, ¬(q : ℤ) ∣ h)
    (hcv : ∀ q ∈ S, ∀ _ : Fact q.Prime, cv q = ((legendreSym q h : ℤ) : ℤ_[2])) :
    spLimZ2 M (concτA (Ecurve ℓ) χ hχ) (katoGL_concA_tors (Ecurve ℓ) χ hχ) (∏ q ∈ S, (q : ℤ_[2]))
        (katoSpecialize M (concτA (Ecurve ℓ) χ hχ) (katoGL_concA_tors (Ecurve ℓ) χ hχ) x') =
      spLimZ2 M (concτA (Ecurve ℓ) χ hχ) (katoGL_concA_tors (Ecurve ℓ) χ hχ)
        (∏ q ∈ S, (ellReductionCount (ecurveTwistZ ℓ h) q : ℤ_[2]))
        (katoSpecialize M (concτA (Ecurve ℓ) χ hχ) (katoGL_concA_tors (Ecurve ℓ) χ hχ) x) := by
  rw [katoSpecialize_E1 hE1,
    spLimZ2_mul_apply (M := M) (concτA (Ecurve ℓ) χ hχ) (katoGL_concA_tors (Ecurve ℓ) χ hχ),
    prod_mul_trivAug_prod_katoEulerFullD_twist W hS h6 hℓ hh hcv]

end E1Twist

end ZInQ.Manuscript.RC.Even.ExpStar
