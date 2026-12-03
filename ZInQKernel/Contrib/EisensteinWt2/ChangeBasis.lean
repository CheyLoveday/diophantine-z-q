import ZInQKernel.Contrib.EisensteinWt2.CoeffAlg
import ZInQKernel.Contrib.EisensteinWt2.TrivSpan
import ZInQKernel.Contrib.EisensteinWt2.Strata
import ZInQKernel.Contrib.EisensteinWt2.PrimRed

/-!
# Change of basis: character combinations of the `℘_w` in terms of the Eisenstein family

For a weight `W` changing by an even character `χ`, the sequence
`n ↦ Σ_{dk = Nn} k Ŵ(d, k) − (Σ_w W(w)) σ(n)` lies in the span of the Eisenstein coefficient sequences
(`posSeq_phiSeq_sub_mem`). Proof: split `Ŵ` along the strata `gcd(x, N) = D`, `gcd(y, N) = K`
(`N ∣ DK`), expand in characters `ψ` modulo `N/D` and `φ` modulo `N/K` with `ψφ = χ`; each term gives
`K σ^{ψ,φ}(n/(DK/N))`, which the Möbius reduction to primitive characters writes in the family. The
pair of principal characters, together with the term `−(Σ_w W(w)) σ`, gives a combination of the
`σ(n) − t σ(n/t)`.
-/

noncomputable section

open Finset

namespace ZInQ.Contrib.EisensteinWt2

variable {N : ℕ}

/-! ## Linearity -/

theorem phiSeq_finsetSum {ι : Type*} (s : Finset ι) (G : ι → ZMod N → ZMod N → ℂ) (n : ℕ) :
    phiSeq N (fun x y => ∑ i ∈ s, G i x y) n = ∑ i ∈ s, phiSeq N (G i) n := by
  unfold phiSeq
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

theorem phiSeq_const_mul (c : ℂ) (G : ZMod N → ZMod N → ℂ) (n : ℕ) :
    phiSeq N (fun x y => c * G x y) n = c * phiSeq N G n := by
  unfold phiSeq
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => by ring

theorem phiSeq_congr {G G' : ZMod N → ZMod N → ℂ} (h : ∀ x y, G x y = G' x y) (n : ℕ) :
    phiSeq N G n = phiSeq N G' n := by
  unfold phiSeq
  simp only [h]

theorem degenSeq_finsetSum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℂ) (t n : ℕ) :
    degenSeq (fun m => ∑ i ∈ s, f i m) t n = ∑ i ∈ s, degenSeq (f i) t n := by
  unfold degenSeq
  split_ifs <;> simp

theorem degenSeq_const_mul (c : ℂ) (f : ℕ → ℂ) (t n : ℕ) :
    degenSeq (fun m => c * f m) t n = c * degenSeq f t n := by
  unfold degenSeq
  split_ifs <;> simp

/-! ## Strata -/

theorem gcd_val_mem_divisors [NeZero N] (x : ZMod N) : Nat.gcd x.val N ∈ N.divisors :=
  Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, NeZero.ne N⟩

theorem sum_strata [NeZero N] (f : ℂ) (x y : ZMod N) :
    ∑ D ∈ N.divisors, ∑ K ∈ N.divisors,
      (if Nat.gcd x.val N = D ∧ Nat.gcd y.val N = K then f else 0) = f := by
  rw [Finset.sum_eq_single (Nat.gcd x.val N)]
  · rw [Finset.sum_eq_single (Nat.gcd y.val N)]
    · simp
    · intro K _ hK
      simp [Ne.symm hK]
    · intro h
      exact absurd (gcd_val_mem_divisors y) h
  · intro D _ hD
    refine Finset.sum_eq_zero fun K _ => ?_
    simp [Ne.symm hD]
  · intro h
    exact absurd (gcd_val_mem_divisors x) h

theorem gcd_val_unit_mul [NeZero N] (δ : (ZMod N)ˣ) (x : ZMod N) :
    Nat.gcd ((δ : ZMod N) * x).val N = Nat.gcd x.val N := by
  have hcop : Nat.Coprime (δ : ZMod N).val N := ZMod.val_coe_unit_coprime δ
  rw [ZMod.val_mul, ← Nat.gcd_rec, Nat.gcd_comm]
  exact Nat.Coprime.gcd_mul_left_cancel _ hcop

/-- The restriction of `Ŵ` to the stratum `(D, K)`. -/
def wStr (N : ℕ) [NeZero N] (W : (Fin 2 → ZMod N) → ℂ) (D K : ℕ) (x y : ZMod N) : ℂ :=
  if Nat.gcd x.val N = D ∧ Nat.gcd y.val N = K then wHat N W x y else 0

theorem wStr_twist [NeZero N] {χ : DirichletCharacter ℂ N} {W : (Fin 2 → ZMod N) → ℂ}
    (hW : IsCharWeight χ W) (D K : ℕ) (δ : (ZMod N)ˣ) (x y : ZMod N) :
    wStr N W D K (δ * x) (δ * y) = χ δ * wStr N W D K x y := by
  simp only [wStr, gcd_val_unit_mul]
  split_ifs
  · exact wHat_mul_unit hW δ x y
  · rw [mul_zero]

theorem wStr_support [NeZero N] {χ : DirichletCharacter ℂ N} {W : (Fin 2 → ZMod N) → ℂ}
    (hW : IsCharWeight χ W) (D K : ℕ) (x y : ZMod N) (h : wStr N W D K x y ≠ 0) :
    N ∣ x.val * y.val := by
  unfold wStr at h
  split_ifs at h with hc
  · by_contra hN
    apply h
    apply wHat_eq_zero_of_mul_ne_zero hW
    intro hxy
    apply hN
    have := congrArg ZMod.val hxy
    rw [ZMod.val_mul, ZMod.val_zero] at this
    exact Nat.dvd_of_mod_eq_zero this
  · exact absurd rfl h

theorem wHat_eq_sum_wStr [NeZero N] (W : (Fin 2 → ZMod N) → ℂ) (x y : ZMod N) :
    wHat N W x y = ∑ D ∈ N.divisors, ∑ K ∈ N.divisors, wStr N W D K x y :=
  (sum_strata (wHat N W x y) x y).symm

/-! ## The total weight in terms of the strata -/

theorem strat_one_apply [NeZero N] {D : ℕ} (hD : D ∣ N) (x : ZMod N) :
    strat N D (1 : DirichletCharacter ℂ (N / D)) x = if Nat.gcd x.val N = D then 1 else 0 := by
  have hD0 : 0 < D := Nat.pos_of_dvd_of_pos hD (Nat.pos_of_ne_zero (NeZero.ne N))
  unfold strat
  by_cases hDx : D ∣ x.val
  · simp only [hDx, ↓reduceIte]
    obtain ⟨a, ha⟩ := hDx
    obtain ⟨b, hb⟩ := hD
    have hb0 : N / D = b := by rw [hb, Nat.mul_div_cancel_left _ hD0]
    have hgcd : Nat.gcd x.val N = D * Nat.gcd a b := by rw [ha, hb, Nat.gcd_mul_left]
    have hxa : x.val / D = a := by rw [ha, Nat.mul_div_cancel_left _ hD0]
    rw [hxa, hgcd]
    by_cases hab : Nat.gcd a b = 1
    · have hu : IsUnit ((a : ℕ) : ZMod (N / D)) := by
        rw [ZMod.isUnit_iff_coprime, hb0]
        exact hab
      rw [MulChar.one_apply hu, hab, mul_one]
      simp
    · have hu : ¬ IsUnit ((a : ℕ) : ZMod (N / D)) := by
        rw [ZMod.isUnit_iff_coprime, hb0]
        exact hab
      rw [MulChar.map_nonunit _ hu]
      have : D * Nat.gcd a b ≠ D := by
        intro h
        apply hab
        have := Nat.eq_of_mul_eq_mul_left hD0 (h.trans (mul_one D).symm)
        exact this
      simp [this]
  · have : Nat.gcd x.val N ≠ D := by
      intro h
      exact hDx (h ▸ Nat.gcd_dvd_left _ _)
    simp [hDx, this]

theorem strat_self_one_apply [NeZero N] (y : ZMod N) :
    strat N N (1 : DirichletCharacter ℂ (N / N)) y = if y = 0 then 1 else 0 := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hsub : Subsingleton (ZMod (N / N)) := ZMod.subsingleton_iff.mpr (Nat.div_self hN)
  unfold strat
  by_cases hy : y = 0
  · subst hy
    have hu : IsUnit (((ZMod.val (0 : ZMod N)) / N : ℕ) : ZMod (N / N)) := by
      rw [Subsingleton.elim (((ZMod.val (0 : ZMod N)) / N : ℕ) : ZMod (N / N)) 1]
      exact isUnit_one
    simp only [ZMod.val_zero, dvd_zero, ↓reduceIte]
    simp only [ZMod.val_zero] at hu
    exact MulChar.one_apply hu
  · have : ¬ N ∣ y.val := by
      intro h
      apply hy
      rw [← ZMod.val_eq_zero]
      exact Nat.eq_zero_of_dvd_of_lt h (ZMod.val_lt y)
    simp [hy, this]

/-- **The total weight**: `Σ_w W(w) = Σ_D c_{D,N}(1, 1) φ(N/D)`. -/
theorem sum_eq_sum_stratCoef [NeZero N] (W : (Fin 2 → ZMod N) → ℂ) :
    ∑ w, W w = ∑ D ∈ N.divisors,
      stratCoef N D N (wStr N W D N) 1 1 * ((N / D).totient : ℂ) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hterm : ∀ D ∈ N.divisors, stratCoef N D N (wStr N W D N) 1 1 * ((N / D).totient : ℂ) =
      ∑ x : ZMod N, if Nat.gcd x.val N = D then wHat N W x 0 else 0 := by
    intro D hD
    have hDN : D ∣ N := Nat.dvd_of_mem_divisors hD
    have hφ : ((N / D).totient : ℂ) ≠ 0 := by
      have : 0 < N / D := Nat.div_pos (Nat.le_of_dvd hN hDN) (Nat.pos_of_dvd_of_pos hDN hN)
      exact_mod_cast (Nat.totient_pos.mpr this).ne'
    unfold stratCoef
    have htot : (N / N).totient = 1 := by rw [Nat.div_self hN, Nat.totient_one]
    rw [inv_one, inv_one, htot, mul_one]
    simp only [strat_one_apply hDN, strat_self_one_apply]
    have hin : ∀ x : ZMod N, ∑ y : ZMod N, (if Nat.gcd x.val N = D then (1 : ℂ) else 0) *
        (if y = 0 then 1 else 0) * wStr N W D N x y =
        if Nat.gcd x.val N = D then wHat N W x 0 else 0 := by
      intro x
      simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq' Finset.univ (0 : ZMod N)]
      simp only [Finset.mem_univ, ↓reduceIte, wStr, ZMod.val_zero, Nat.gcd_zero_left, and_true]
      split_ifs <;> rfl
    simp only [hin]
    field_simp
  have hsum : ∑ w, W w = ∑ x : ZMod N, wHat N W x 0 := by
    rw [sum_fin_two]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [wHat]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm, hsum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Finset.sum_ite_eq, gcd_val_mem_divisors x, ↓reduceIte]

/-! ## Arithmetic of the strata -/

theorem div_mul_div_eq_of_dvd {D K : ℕ} (hN : 0 < N) (hD : D ∣ N) (hK : K ∣ N)
    (hDK : N ∣ D * K) : D * K / N * (N / D) * (N / K) = N := by
  obtain ⟨a, ha⟩ := hD
  obtain ⟨b, hb⟩ := hK
  obtain ⟨m, hm⟩ := hDK
  have hD0 : 0 < D := Nat.pos_of_ne_zero (by rintro rfl; simp at ha; omega)
  have hK0 : 0 < K := Nat.pos_of_ne_zero (by rintro rfl; simp at hb; omega)
  have h1 : D * K / N = m := by rw [hm, Nat.mul_div_cancel_left _ hN]
  have h2 : N / D = a := by rw [ha, Nat.mul_div_cancel_left _ hD0]
  have h3 : N / K = b := by rw [hb, Nat.mul_div_cancel_left _ hK0]
  rw [h1, h2, h3]
  have key : N * (m * a * b) = N * N := by
    calc N * (m * a * b) = (N * m) * a * b := by ring
      _ = (D * K) * a * b := by rw [← hm]
      _ = (D * a) * (K * b) := by ring
      _ = N * N := by rw [← ha, ← hb]
  exact Nat.eq_of_mul_eq_mul_left hN key

/-- The coefficient in the Möbius reduction. -/
def redCoef {u v : ℕ} (ψ₀ : DirichletCharacter ℂ u) (φ₀ : DirichletCharacter ℂ v) (e f : ℕ) : ℂ :=
  ((ArithmeticFunction.moebius e : ℤ) : ℂ) * ((ArithmeticFunction.moebius f : ℤ) : ℂ) *
    ψ₀ (e : ZMod u) * φ₀ (f : ZMod v) * (f : ℂ)

theorem degenSeq_sigmaChar_changeLevel {u A v B : ℕ} [NeZero A] [NeZero B] (hu : u ∣ A)
    (hv : v ∣ B) (ψ₀ : DirichletCharacter ℂ u) (φ₀ : DirichletCharacter ℂ v) {m : ℕ} (hm : 0 < m)
    (n : ℕ) :
    degenSeq (sigmaChar (DirichletCharacter.changeLevel hu ψ₀)
      (DirichletCharacter.changeLevel hv φ₀)) m n =
      ∑ e ∈ A.divisors, ∑ f ∈ B.divisors,
        redCoef ψ₀ φ₀ e f * degenSeq (sigmaChar ψ₀ φ₀) (e * f * m) n := by
  have h1 : sigmaChar (DirichletCharacter.changeLevel hu ψ₀) (DirichletCharacter.changeLevel hv φ₀) =
      fun k => ∑ e ∈ A.divisors, ∑ f ∈ B.divisors,
        redCoef ψ₀ φ₀ e f * degenSeq (sigmaChar ψ₀ φ₀) (e * f) k := by
    funext k
    rw [sigmaChar_changeLevel hu hv ψ₀ φ₀ k]
    rfl
  rw [h1, degenSeq_finsetSum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [degenSeq_finsetSum]
  refine Finset.sum_congr rfl fun f hf => ?_
  rw [degenSeq_const_mul, degenSeq_degenSeq _ _ _ _
    (Nat.mul_pos (Nat.pos_of_mem_divisors he) (Nat.pos_of_mem_divisors hf)) hm]

/-! ## Nontrivial pairs of characters -/

theorem changeLevel_apply_neg_one {u M : ℕ} [NeZero M] (hu : u ∣ M) (ψ : DirichletCharacter ℂ u) :
    DirichletCharacter.changeLevel hu ψ (-1) = ψ (-1) := by
  have h := DirichletCharacter.changeLevel_eq_cast_of_dvd ψ hu (-1 : (ZMod M)ˣ)
  rw [Units.val_neg, Units.val_one] at h
  rw [h, ZMod.cast_neg hu, ZMod.cast_one hu]

/-- **A nontrivial pair** gives sequences of the Eisenstein family. -/
theorem posSeq_degen_mem_of_nontrivial [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ (-1) = 1)
    {D K : ℕ} (hD : D ∣ N) (hK : K ∣ N) (hDK : N ∣ D * K) [NeZero (N / D)] [NeZero (N / K)]
    (ψ : DirichletCharacter ℂ (N / D)) (φ : DirichletCharacter ℂ (N / K))
    (hψφ : DirichletCharacter.changeLevel (Nat.div_dvd_of_dvd hD) ψ *
      DirichletCharacter.changeLevel (Nat.div_dvd_of_dvd hK) φ = χ)
    (hnt : ¬ (ψ = 1 ∧ φ = 1)) :
    posSeq (fun n => degenSeq (sigmaChar ψ φ) (D * K / N) n) ∈ eisSpan N χ := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hD0 : 0 < D := Nat.pos_of_dvd_of_pos hD hN
  have hK0 : 0 < K := Nat.pos_of_dvd_of_pos hK hN
  have hm0 : 0 < D * K / N := Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hD0 hK0) hDK) hN
  have hmN := div_mul_div_eq_of_dvd hN hD hK hDK
  have hu : ψ.conductor ∣ N / D := ψ.conductor_dvd_level
  have hv : φ.conductor ∣ N / K := φ.conductor_dvd_level
  have hψ : DirichletCharacter.changeLevel hu ψ.primitiveCharacter = ψ :=
    DirichletCharacter.changeLevel_primitiveCharacter ψ
  have hφ : DirichletCharacter.changeLevel hv φ.primitiveCharacter = φ :=
    DirichletCharacter.changeLevel_primitiveCharacter φ
  have hfun : (fun n => degenSeq (sigmaChar ψ φ) (D * K / N) n) =
      ∑ e ∈ (N / D).divisors, ∑ f ∈ (N / K).divisors,
        redCoef ψ.primitiveCharacter φ.primitiveCharacter e f •
          (fun n => degenSeq (sigmaChar ψ.primitiveCharacter φ.primitiveCharacter)
            (e * f * (D * K / N)) n) := by
    funext n
    have h := degenSeq_sigmaChar_changeLevel hu hv ψ.primitiveCharacter φ.primitiveCharacter hm0 n
    rw [hψ, hφ] at h
    rw [h]
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfun, posSeq_finsetSum]
  refine Submodule.sum_mem _ fun e he => ?_
  rw [posSeq_finsetSum]
  refine Submodule.sum_mem _ fun f hf => ?_
  rw [posSeq_smul']
  by_cases hc : redCoef ψ.primitiveCharacter φ.primitiveCharacter e f = 0
  · rw [hc, zero_smul]
    exact Submodule.zero_mem _
  refine Submodule.smul_mem _ _ ?_
  have hψe : ψ.primitiveCharacter (e : ZMod ψ.conductor) ≠ 0 := by
    intro h
    apply hc
    simp [redCoef, h]
  have hφf : φ.primitiveCharacter (f : ZMod φ.conductor) ≠ 0 := by
    intro h
    apply hc
    simp [redCoef, h]
  have hcop_e : Nat.Coprime e ψ.conductor := by
    have hu' : IsUnit (e : ZMod ψ.conductor) := by
      by_contra h
      exact hψe (MulChar.map_nonunit _ h)
    exact (ZMod.isUnit_iff_coprime e _).mp hu'
  have hcop_f : Nat.Coprime f φ.conductor := by
    have hv' : IsUnit (f : ZMod φ.conductor) := by
      by_contra h
      exact hφf (MulChar.map_nonunit _ h)
    exact (ZMod.isUnit_iff_coprime f _).mp hv'
  have heu : e * ψ.conductor ∣ N / D :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop_e (Nat.dvd_of_mem_divisors he) hu
  have hfv : f * φ.conductor ∣ N / K :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop_f (Nat.dvd_of_mem_divisors hf) hv
  have hdiv : e * f * (D * K / N) * ψ.conductor * φ.conductor ∣ N := by
    have h : e * f * (D * K / N) * ψ.conductor * φ.conductor =
        D * K / N * (e * ψ.conductor) * (f * φ.conductor) := by ring
    rw [h]
    calc D * K / N * (e * ψ.conductor) * (f * φ.conductor) ∣ D * K / N * (N / D) * (N / K) :=
          Nat.mul_dvd_mul (Nat.mul_dvd_mul_left _ heu) hfv
      _ = N := hmN
  have hu' : ψ.conductor ∣ N := dvd_trans hu (Nat.div_dvd_of_dvd hD)
  have hv' : φ.conductor ∣ N := dvd_trans hv (Nat.div_dvd_of_dvd hK)
  have hchar : DirichletCharacter.changeLevel hu' ψ.primitiveCharacter *
      DirichletCharacter.changeLevel hv' φ.primitiveCharacter = χ := by
    rw [DirichletCharacter.changeLevel_trans ψ.primitiveCharacter hu (Nat.div_dvd_of_dvd hD),
      DirichletCharacter.changeLevel_trans φ.primitiveCharacter hv (Nat.div_dvd_of_dvd hK), hψ, hφ]
    exact hψφ
  have hpar : ψ.primitiveCharacter (-1) * φ.primitiveCharacter (-1) = 1 := by
    rw [← changeLevel_apply_neg_one hu', ← changeLevel_apply_neg_one hv', ← MulChar.mul_apply,
      hchar, hχ]
  have hnt' : ¬ (ψ.conductor = 1 ∧ φ.conductor = 1) := by
    rintro ⟨hu1, hv1⟩
    exact hnt ⟨DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hu1,
      DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hv1⟩
  have ht : 0 < e * f * (D * K / N) :=
    Nat.mul_pos (Nat.mul_pos (Nat.pos_of_mem_divisors he) (Nat.pos_of_mem_divisors hf)) hm0
  exact posSeq_keySeq_mem (χ := χ) (Sum.inl ⟨ψ.conductor, φ.conductor, e * f * (D * K / N),
    ψ.primitiveCharacter, φ.primitiveCharacter, ψ.primitiveCharacter_isPrimitive,
    φ.primitiveCharacter_isPrimitive, hu', hv', ht, hdiv, hpar, hchar, hnt'⟩ : EisKeyW N χ)

/-! ## The pair of principal characters -/

theorem one_apply_zmod_one' (a : ℕ) : (1 : DirichletCharacter ℂ 1) (a : ZMod 1) = 1 := by
  rw [Subsingleton.elim (a : ZMod 1) 1, map_one]

/-- **The principal pair**: `K σ^{1,1}(n/m) − [K = N] φ(N/D) σ(n)` lies in the span (trivial `χ`). -/
theorem posSeq_trivial_mem [NeZero N] {χ : DirichletCharacter ℂ N} (hχ1 : χ = 1) {D K : ℕ}
    (hD : D ∣ N) (hK : K ∣ N) (hDK : N ∣ D * K) [NeZero (N / D)] [NeZero (N / K)] :
    posSeq (fun n => (K : ℂ) * degenSeq (sigmaChar (1 : DirichletCharacter ℂ (N / D))
      (1 : DirichletCharacter ℂ (N / K))) (D * K / N) n -
        (if K = N then ((N / D).totient : ℂ) else 0) * sigmaOne n) ∈ eisSpan N χ := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hD0 : 0 < D := Nat.pos_of_dvd_of_pos hD hN
  have hK0 : 0 < K := Nat.pos_of_dvd_of_pos hK hN
  have hm0 : 0 < D * K / N := Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hD0 hK0) hDK) hN
  have hmN := div_mul_div_eq_of_dvd hN hD hK hDK
  set s := (N / D).divisors ×ˢ (N / K).divisors with hs
  set a : ℕ × ℕ → ℂ := fun p => (K : ℂ) * ((ArithmeticFunction.moebius p.1 : ℤ) : ℂ) *
    ((ArithmeticFunction.moebius p.2 : ℤ) : ℂ) * (p.2 : ℂ) with ha
  set t : ℕ × ℕ → ℕ := fun p => p.1 * p.2 * (D * K / N) with ht
  have hexp : ∀ n, (K : ℂ) * degenSeq (sigmaChar (1 : DirichletCharacter ℂ (N / D))
      (1 : DirichletCharacter ℂ (N / K))) (D * K / N) n =
      ∑ p ∈ s, a p * degenSeq sigmaOne (t p) n := by
    intro n
    have h := degenSeq_sigmaChar_changeLevel (one_dvd (N / D)) (one_dvd (N / K))
      (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) hm0 n
    rw [DirichletCharacter.changeLevel_one, DirichletCharacter.changeLevel_one] at h
    rw [h, Finset.mul_sum, hs, Finset.sum_product]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [redCoef, one_apply_zmod_one', ha, ht]
    ring
  have hts : ∀ p ∈ s, 0 < t p ∧ t p ∣ N := by
    intro p hp
    rw [hs, Finset.mem_product] at hp
    refine ⟨Nat.mul_pos (Nat.mul_pos (Nat.pos_of_mem_divisors hp.1)
      (Nat.pos_of_mem_divisors hp.2)) hm0, ?_⟩
    have h : t p = D * K / N * p.1 * p.2 := by simp only [ht]; ring
    rw [h]
    calc D * K / N * p.1 * p.2 ∣ D * K / N * (N / D) * (N / K) :=
          Nat.mul_dvd_mul (Nat.mul_dvd_mul_left _ (Nat.dvd_of_mem_divisors hp.1))
            (Nat.dvd_of_mem_divisors hp.2)
      _ = N := hmN
  have hcoef : ∑ p ∈ s, a p / (t p : ℂ) = if K = N then ((N / D).totient : ℂ) else 0 := by
    have hm0' : ((D * K / N : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
    have hsplit : ∑ p ∈ s, a p / (t p : ℂ) = ((K : ℂ) / ((D * K / N : ℕ) : ℂ)) *
        (∑ e ∈ (N / D).divisors, ((ArithmeticFunction.moebius e : ℤ) : ℂ) / e) *
          (∑ f ∈ (N / K).divisors, ((ArithmeticFunction.moebius f : ℤ) : ℂ)) := by
      rw [hs, Finset.sum_product, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f hf => ?_
      have he0 : (e : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors he).ne'
      have hf0 : (f : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hf).ne'
      simp only [ha, ht]
      push_cast
      field_simp
    have hNK : 0 < N / K := Nat.div_pos (Nat.le_of_dvd hN hK) hK0
    rw [hsplit, sum_moebius_divisors hNK]
    by_cases hKN : K = N
    · subst hKN
      have hND : 0 < K / D := Nat.div_pos (Nat.le_of_dvd hN hD) hD0
      simp only [Nat.div_self hN, ↓reduceIte, mul_one]
      have hm : D * K / K = D := Nat.mul_div_cancel _ hN
      rw [hm, ← mul_sum_moebius_div hND, Nat.cast_div hD (by exact_mod_cast hD0.ne')]
    · have h1 : N / K ≠ 1 := by
        intro h
        apply hKN
        have := Nat.div_mul_cancel hK
        rw [h, one_mul] at this
        exact this
      simp [h1, hKN]
  have hmain := posSeq_sum_degen_sigmaOne_mem hχ1 s a t hts
  rw [hcoef] at hmain
  convert hmain using 2
  funext n
  rw [hexp n]

/-! ## One stratum -/

theorem posSeq_stratum_mem [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ (-1) = 1)
    {W : (Fin 2 → ZMod N) → ℂ} (hW : IsCharWeight χ W) {D K : ℕ} (hD : D ∈ N.divisors)
    (hK : K ∈ N.divisors) :
    posSeq (fun n => phiSeq N (wStr N W D K) n -
      (if K = N then stratCoef N D N (wStr N W D N) 1 1 * ((N / D).totient : ℂ) else 0) *
        sigmaOne n) ∈ eisSpan N χ := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hDN : D ∣ N := Nat.dvd_of_mem_divisors hD
  have hKN : K ∣ N := Nat.dvd_of_mem_divisors hK
  have : NeZero (N / D) := ⟨(Nat.div_pos (Nat.le_of_dvd hN hDN) (Nat.pos_of_mem_divisors hD)).ne'⟩
  have : NeZero (N / K) := ⟨(Nat.div_pos (Nat.le_of_dvd hN hKN) (Nat.pos_of_mem_divisors hK)).ne'⟩
  have hG : ∀ x y, wStr N W D K x y = ∑ ψ : DirichletCharacter ℂ (N / D),
      ∑ φ : DirichletCharacter ℂ (N / K),
        stratCoef N D K (wStr N W D K) ψ φ * (strat N D ψ x * strat N K φ y) := by
    intro x y
    rw [← eq_sum_stratCoef hDN hKN (wStr N W D K) x y]
    unfold wStr
    split_ifs <;> simp_all
  have hphi : ∀ n, phiSeq N (wStr N W D K) n = ∑ ψ : DirichletCharacter ℂ (N / D),
      ∑ φ : DirichletCharacter ℂ (N / K), stratCoef N D K (wStr N W D K) ψ φ *
        phiSeq N (fun x y => strat N D ψ x * strat N K φ y) n := by
    intro n
    rw [phiSeq_congr hG, phiSeq_finsetSum]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    rw [phiSeq_finsetSum]
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [phiSeq_const_mul]
  by_cases hDK : N ∣ D * K
  · have hterm : ∀ n, phiSeq N (wStr N W D K) n = ∑ ψ : DirichletCharacter ℂ (N / D),
        ∑ φ : DirichletCharacter ℂ (N / K), stratCoef N D K (wStr N W D K) ψ φ *
          ((K : ℂ) * degenSeq (sigmaChar ψ φ) (D * K / N) n) := by
      intro n
      rw [hphi n]
      refine Finset.sum_congr rfl fun ψ _ => Finset.sum_congr rfl fun φ _ => ?_
      rw [phiSeq_strat hDN hKN hDK]
    set c : DirichletCharacter ℂ (N / D) → DirichletCharacter ℂ (N / K) → ℂ :=
      fun ψ φ => stratCoef N D K (wStr N W D K) ψ φ with hc
    have hsplit : (fun n => phiSeq N (wStr N W D K) n -
        (if K = N then stratCoef N D N (wStr N W D N) 1 1 * ((N / D).totient : ℂ) else 0) *
          sigmaOne n) =
        (∑ ψ : DirichletCharacter ℂ (N / D), ∑ φ : DirichletCharacter ℂ (N / K),
          (if ψ = 1 ∧ φ = 1 then 0 else c ψ φ * (K : ℂ)) •
            (fun n => degenSeq (sigmaChar ψ φ) (D * K / N) n)) +
        c 1 1 • (fun n => (K : ℂ) * degenSeq (sigmaChar (1 : DirichletCharacter ℂ (N / D))
          (1 : DirichletCharacter ℂ (N / K))) (D * K / N) n -
            (if K = N then ((N / D).totient : ℂ) else 0) * sigmaOne n) := by
      funext n
      rw [hterm n]
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hsep : ∀ ψ : DirichletCharacter ℂ (N / D), ∀ φ : DirichletCharacter ℂ (N / K),
          c ψ φ * ((K : ℂ) * degenSeq (sigmaChar ψ φ) (D * K / N) n) =
            (if ψ = 1 ∧ φ = 1 then 0 else c ψ φ * (K : ℂ)) *
              degenSeq (sigmaChar ψ φ) (D * K / N) n +
            (if ψ = 1 ∧ φ = 1 then c 1 1 * ((K : ℂ) *
              degenSeq (sigmaChar (1 : DirichletCharacter ℂ (N / D))
                (1 : DirichletCharacter ℂ (N / K))) (D * K / N) n) else 0) := by
        intro ψ φ
        by_cases h : ψ = 1 ∧ φ = 1
        · obtain ⟨rfl, rfl⟩ := h
          simp
        · simp only [h, ↓reduceIte, add_zero]
          ring
      have hdouble : ∀ X : ℂ, ∑ ψ : DirichletCharacter ℂ (N / D),
          ∑ φ : DirichletCharacter ℂ (N / K), (if ψ = 1 ∧ φ = 1 then X else 0) = X := by
        intro X
        rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ (N / D))]
        · rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ (N / K))]
          · simp
          · intro φ _ hφ
            simp [hφ]
          · intro h
            exact absurd (Finset.mem_univ _) h
        · intro ψ _ hψ
          refine Finset.sum_eq_zero fun φ _ => ?_
          simp [hψ]
        · intro h
          exact absurd (Finset.mem_univ _) h
      rw [Finset.sum_congr rfl fun ψ _ => Finset.sum_congr rfl fun φ _ => hsep ψ φ]
      simp only [Finset.sum_add_distrib]
      rw [hdouble]
      by_cases hKN' : K = N
      · subst hKN'
        simp only [↓reduceIte, hc]
        ring
      · simp only [hKN', ↓reduceIte]
        ring
    rw [hsplit, posSeq_add']
    refine Submodule.add_mem _ ?_ ?_
    · rw [posSeq_finsetSum]
      refine Submodule.sum_mem _ fun ψ _ => ?_
      rw [posSeq_finsetSum]
      refine Submodule.sum_mem _ fun φ _ => ?_
      rw [posSeq_smul']
      by_cases h : ψ = 1 ∧ φ = 1
      · simp only [h, and_self, ↓reduceIte, zero_smul]
        exact Submodule.zero_mem _
      · simp only [h, ↓reduceIte]
        by_cases hχψφ : DirichletCharacter.changeLevel (Nat.div_dvd_of_dvd hDN) ψ *
            DirichletCharacter.changeLevel (Nat.div_dvd_of_dvd hKN) φ = χ
        · exact Submodule.smul_mem _ _
            (posSeq_degen_mem_of_nontrivial hχ hDN hKN hDK ψ φ hχψφ h)
        · have hz : c ψ φ = 0 := stratCoef_eq_zero_of_twist hDN hKN χ _
            (wStr_twist hW D K) ψ φ hχψφ
          rw [hz, zero_mul, zero_smul]
          exact Submodule.zero_mem _
    · rw [posSeq_smul']
      by_cases hχ1 : χ = 1
      · exact Submodule.smul_mem _ _ (posSeq_trivial_mem hχ1 hDN hKN hDK)
      · have hz : c 1 1 = 0 := by
          refine stratCoef_eq_zero_of_twist hDN hKN χ _ (wStr_twist hW D K) 1 1 ?_
          rw [DirichletCharacter.changeLevel_one, DirichletCharacter.changeLevel_one, one_mul]
          exact Ne.symm hχ1
        rw [hz, zero_smul]
        exact Submodule.zero_mem _
  · have hK' : K ≠ N := fun h => hDK (h ▸ dvd_mul_left N D)
    have hzero : ∀ ψ φ, stratCoef N D K (wStr N W D K) ψ φ = 0 := fun ψ φ =>
      stratCoef_eq_zero_of_support hDN hKN _ (wStr_support hW D K) ψ φ hDK
    have h0 : (fun n => phiSeq N (wStr N W D K) n -
        (if K = N then stratCoef N D N (wStr N W D N) 1 1 * ((N / D).totient : ℂ) else 0) *
          sigmaOne n) = 0 := by
      funext n
      rw [hphi n]
      simp [hzero, hK']
    rw [h0]
    exact Submodule.zero_mem _

/-- **Change of basis**: for a weight changing by an even character `χ`, the sequence
`Σ_{dk = Nn} k Ŵ(d, k) − (Σ_w W(w)) σ(n)` lies in the span of the Eisenstein family. -/
theorem posSeq_phiSeq_sub_mem [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ (-1) = 1)
    (W : (Fin 2 → ZMod N) → ℂ) (hW : IsCharWeight χ W) :
    posSeq (fun n => phiSeq N (wHat N W) n - (∑ w, W w) * sigmaOne n) ∈ eisSpan N χ := by
  have hNmem : N ∈ N.divisors := Nat.mem_divisors_self N (NeZero.ne N)
  have hseq : (fun n => phiSeq N (wHat N W) n - (∑ w, W w) * sigmaOne n) =
      ∑ D ∈ N.divisors, ∑ K ∈ N.divisors, (fun n => phiSeq N (wStr N W D K) n -
        (if K = N then stratCoef N D N (wStr N W D N) 1 1 * ((N / D).totient : ℂ) else 0) *
          sigmaOne n) := by
    funext n
    rw [phiSeq_congr (wHat_eq_sum_wStr W), phiSeq_finsetSum, sum_eq_sum_stratCoef W]
    simp only [Finset.sum_apply, phiSeq_finsetSum, Finset.sum_sub_distrib, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun D _ => ?_
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq' N.divisors N]
    simp only [hNmem, ↓reduceIte]
  rw [hseq, posSeq_finsetSum]
  refine Submodule.sum_mem _ fun D hD => ?_
  rw [posSeq_finsetSum]
  exact Submodule.sum_mem _ fun K hK => posSeq_stratum_mem hχ hW hD hK

end ZInQ.Contrib.EisensteinWt2
