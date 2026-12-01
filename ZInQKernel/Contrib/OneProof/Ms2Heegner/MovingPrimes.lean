import ZInQKernel.Contrib.OneProof.MsHeegnerStages.BaseZeroAnchored

/-!
# The moving primes are outside `6 N D_K` and split in `K`

Manuscript `diophantine_zq.tex`: tex 2920–2921 ("the new prime outside `6dND_K`"), 3566 ("for a
split `r` avoiding the chosen primes"), 3677 ("avoid all the finitely many excluded primes. Then
`r` splits in `K`"), 3912–3916 (the split norm relation (4.5) at the moving primes `r_i`).

The fields `hr6`, `hrs` of `BaseZeroModelGA pkg hF` ask, at every stage `s`, for the moving prime
`r = r_s` of the package's family character:

* `hr6`: `r ∤ 6 · N · |D_K|`;
* `hrs`: `(D_K / r) = 1`.

The package's character `Ψ` records, at every stage, that `r` is a prime with `r ∤ 2N`
(`r_not_twoN`) and that `r` is good for the stage inputs `I_s` (`r_good`): `r ≠ 2`, `E_ℓ` has good
reduction at `r`, `r` is outside the excluded set `Sexc` of `I_s`, and an arithmetic Frobenius at
`r` fixes the square root `sqrtD` of the stage radicand `D` of `I_s`. The package's field is pinned
to `ℚ(√k)`, `k = D.kfin`.

The argument:

* `r ≠ 3`: `Δ(E_ℓ) = 2304 ℓ⁶` and `3 ∣ 2304`, so `E_ℓ` has bad reduction at `3`
  (`ne_three_of_goodAt`);
* `D_K = k` for `k < 0` squarefree, `k ≡ 1 (mod 4)` (`discr_eq_kfin`; Cohen, *A Course in
  Computational Algebraic Number Theory*, GTM 138, Prop. 5.1.1; UNREAD);
* `(k / r) = 1`: if `σ` is an arithmetic Frobenius at `r` with `σ(√k) = √k`, then
  `√k ≡ (√k)^r = √k · k^((r−1)/2)` modulo a prime of `ℤ̄` above `r`; as `r ∤ k`, `√k` is a unit
  there, so `k^((r−1)/2) ≡ 1 (mod r)`, and Euler's criterion gives `(k / r) = 1`
  (`jacobiSym_eq_one_of_frob`).

Two facts used here are not retained by the package `pkg`: that the stage radicand of `I_s` is
the companion `k`, and that the primes of `k` are excluded. They are isolated as the proposition
`InputsOverCompanion pkg hF` (tex 2720: `K = ℚ(√k)` is the field of the moving data; tex
2920–2921, 3677: the excluded primes contain those of `D_K`). The construction of the genuine
moving character gives both (see `Ms2Heegner.MovingPrimesConstruction`).

Results:

* `ne_three_of_goodAt`, `jacobiSym_eq_one_of_frob`, `discr_eq_kfin` (PROVED);
* `InputsOver k G` (definition, a proposition about a genuine moving character) and
  `InputsOverCompanion pkg hF := InputsOver k Ψ` for the package's character `Ψ`;
* **`movingPrimes_hr6`**, **`movingPrimes_hrs`** (PROVED from `InputsOverCompanion pkg hF` and
  `k < 0`, `k` squarefree, `k ≡ 1 (mod 4)`): the fields `hr6`, `hrs` of `BaseZeroModelGA pkg hF`
  in exactly their types.

Kinds: definition and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Heegner

open NumberField
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.TateWiring (GoodPrime)
open ZInQ.Contrib.ChebFD.C10 (Qbar Zbar GQ IsFrobAt)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.OneProof.GenuineSelmerW (GenuineSelmerPackageK)

/-! ### Arithmetic of the moving primes -/

/-- **`E_ℓ` has bad reduction at `3`**: a prime of good reduction of `E_ℓ` is not `3`, since
`Δ(E_ℓ) = 2304 ℓ⁶` and `3 ∣ 2304`. PROVED. -/
theorem ne_three_of_goodAt {ℓ r : ℕ} (h : ZInQ.Manuscript.RC.Nonvanishing.GoodAt (Ecurve ℓ) r) :
    r ≠ 3 := by
  rintro rfl
  obtain ⟨-, -, -, -, -, hΔ0, hv⟩ := h
  have hΔ : (Ecurve ℓ).Δ = ((2304 * ℓ ^ 6 : ℕ) : ℚ) := by
    rw [Ecurve, ZInQ.Manuscript.curve_Δ]; push_cast; ring
  rw [hΔ] at hΔ0 hv
  rw [padicValRat.of_nat] at hv
  have hv' : padicValNat 3 (2304 * ℓ ^ 6) = 0 := by exact_mod_cast hv
  rcases padicValNat.eq_zero_iff.mp hv' with h1 | h0 | hnd
  · norm_num at h1
  · exact hΔ0 (by rw [h0]; simp)
  · exact hnd (Dvd.dvd.mul_right (by norm_num) _)

/-- **A Frobenius at `r` fixing `√k` makes `k` a square mod `r`** (tex 3566, 3677; Euler's
criterion, Ireland–Rosen, *A Classical Introduction to Modern Number Theory*, GTM 84,
Prop. 5.1.2; UNREAD):
for `r` an odd prime with `r ∤ k`, `s² = k` in `ℚ̄` and `σ` an arithmetic Frobenius at `r` with
`σ s = s`, `(k / r) = 1`. PROVED. -/
theorem jacobiSym_eq_one_of_frob {k : ℤ} {s : Qbar} (hs : s ^ 2 = algebraMap ℚ Qbar (k : ℚ))
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hrk : ¬ (r : ℤ) ∣ k) {h : GQ}
    (hF : IsFrobAt h r) (hfix : h s = s) : jacobiSym k r = 1 := by
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨P, hP, hPu, hPf⟩ := hF
  have hsint : IsIntegral ℤ s := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C k, ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub_C _ (by norm_num)
    · rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hs]; simp
  let sZ : Zbar := ⟨s, hsint⟩
  have hint : ∀ n : ℤ, ((n : Zbar) ∈ P ↔ (r : ℤ) ∣ n) := by
    intro n
    have : n ∈ Ideal.under ℤ P ↔ (n : Zbar) ∈ P := by
      simp [Ideal.under, Ideal.mem_comap]
    rw [← this, hPu, Ideal.mem_span_singleton]
  have hsq : sZ ^ 2 = (k : Zbar) := by
    apply Subtype.ext
    simp [sZ, hs]
  obtain ⟨m, hm⟩ : ∃ m, r = 2 * m + 1 := by
    rcases hr.eq_two_or_odd' with h2 | ⟨m, hm⟩
    · exact absurd h2 hr2
    · exact ⟨m, hm⟩
  have hmem : sZ * ((1 - k ^ m : ℤ) : Zbar) ∈ P := by
    have h1 := hPf sZ (sZ - sZ ^ r) (by simp [sZ, hfix])
    have : sZ - sZ ^ r = sZ * ((1 - k ^ m : ℤ) : Zbar) := by
      rw [hm, pow_succ, pow_mul, hsq]; push_cast; ring
    rwa [this] at h1
  have hsP : sZ ∉ P := by
    intro hsP
    have : (k : Zbar) ∈ P := by
      rw [← hsq, pow_two]; exact P.mul_mem_left _ hsP
    exact hrk ((hint k).mp this)
  have hdiv : (r : ℤ) ∣ 1 - k ^ m :=
    (hint _).mp ((hP.mem_or_mem hmem).resolve_left hsP)
  have hk0 : ((k : ZMod r)) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hrk
  have hpow : ((k : ZMod r)) ^ (r / 2) = 1 := by
    have h2 : r / 2 = m := by omega
    rw [h2]
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (1 - k ^ m) r).mpr hdiv
    push_cast at this
    exact (sub_eq_zero.mp this).symm
  have hsqr : IsSquare ((k : ZMod r)) := (ZMod.euler_criterion r hk0).mpr hpow
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  exact (legendreSym.eq_one_iff r hk0).mpr hsqr

variable {ℓ : ℕ}

/-- **`D_K = k`** for the pinned package's field `K ≅ ℚ(√k)`, `k < 0` squarefree,
`k ≡ 1 (mod 4)` (tex 2595–2603, 2720; Cohen, Prop. 5.1.1, UNREAD). PROVED. -/
theorem discr_eq_kfin [(Ecurve ℓ).IsElliptic] {W : WData ℓ} (pkg : GenuineSelmerPackageK W)
    (hk0 : W.toRCData.kfin < 0)
    (hksq : Squarefree W.toRCData.kfin) (hk4 : W.toRCData.kfin % 4 = 1) :
    discr pkg.C.K = W.toRCData.kfin := by
  obtain ⟨α, hK, hα, -⟩ := pkg.field_facts hk0
  exact ZInQ.Contrib.CloudB3RC53.Companion.discr_eq_of_sq hK hksq hk4 (by omega) hα

/-! ### The missing statement and the fields `hr6`, `hrs` -/

/-- **The stage inputs of a genuine moving character are over `k` and exclude the primes of
`k`** (tex 2720: the moving data are over `K = ℚ(√k)`; tex 2920–2921, 3677: the excluded primes
contain those of `D_K = k`): at every stage `i`, the radicand of the stage inputs `I_i` is `k`,
and every prime dividing `k` lies in their excluded set. Kind: definition (a proposition about
the character). -/
def InputsOver {K : Type} [Field K] [NumberField K] {Q : Finset ℕ} (k : ℤ)
    (G : GenuineFamilyMovingCharacter K ℓ Q) : Prop :=
  ∀ i, (G.I i).D = (k : ℚ) ∧ ∀ q : ℕ, q.Prime → (q : ℤ) ∣ k → q ∈ (G.I i).Sexc

/-- **The package's moving character is over the companion** (the missing statement): the
family character `Ψ` of `pkg` at `hF` satisfies `InputsOver k Ψ`, `k = D.kfin`. Not retained by
`GenuineSelmerPackageK`. Kind: definition (a proposition about the package). -/
def InputsOverCompanion [(Ecurve ℓ).IsElliptic] {W : WData ℓ} (pkg : GenuineSelmerPackageK W)
    {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) : Prop :=
  InputsOver W.toRCData.kfin (pkg.fam Co Ce F hF).Ψ

variable [(Ecurve ℓ).IsElliptic] {W : WData ℓ} {pkg : GenuineSelmerPackageK W} {Co Ce : ℤ}
  {F : Family}
  {hF : W.toRCData.FinalFamilyAt Co Ce F}

/-- **The moving prime at a stage: `r ≠ 2`, `r ≠ 3`, `r ∤ N`, `r ∤ k` and `(k / r) = 1`**
(tex 2920–2921, 3677). PROVED from `InputsOverCompanion pkg hF`. -/
theorem movingPrime_facts (hM : InputsOverCompanion pkg hF) (s : ℕ) :
    (pkg.fam Co Ce F hF).Ψ.r s ≠ 2 ∧ (pkg.fam Co Ce F hF).Ψ.r s ≠ 3 ∧
      ¬ (pkg.fam Co Ce F hF).Ψ.r s ∣ ZInQ.Contrib.CloudB3RC53.CST.newformLevel (Ecurve ℓ) ∧
      ¬ ((pkg.fam Co Ce F hF).Ψ.r s : ℤ) ∣ W.toRCData.kfin ∧
      jacobiSym W.toRCData.kfin ((pkg.fam Co Ce F hF).Ψ.r s) = 1 := by
  set Ψ := (pkg.fam Co Ce F hF).Ψ
  obtain ⟨hp, h2, hgood, hSexc, g, hg, hfix⟩ := Ψ.r_good s
  obtain ⟨hDk, hex⟩ := hM s
  have hrk : ¬ (Ψ.r s : ℤ) ∣ W.toRCData.kfin := fun h => hSexc (hex _ hp h)
  have hsq : (Ψ.I s).sqrtD ^ 2 = algebraMap ℚ Qbar (W.toRCData.kfin : ℚ) := by
    rw [(Ψ.I s).sqrtD_sq, hDk]
  exact ⟨h2, ne_three_of_goodAt hgood,
    fun h => Ψ.r_not_twoN s (h.trans (dvd_mul_left _ _)), hrk,
    jacobiSym_eq_one_of_frob hsq hp h2 hrk hg hfix⟩

/-- **The field `hr6` of `BaseZeroModelGA pkg hF`**: the moving primes are outside `6 N D_K`
(tex 2920–2921). PROVED from `InputsOverCompanion pkg hF` and `k < 0` squarefree,
`k ≡ 1 (mod 4)`. -/
theorem movingPrimes_hr6 (hM : InputsOverCompanion pkg hF) (hk0 : W.toRCData.kfin < 0)
    (hksq : Squarefree W.toRCData.kfin) (hk4 : W.toRCData.kfin % 4 = 1) :
    ∀ s, ¬ (pkg.fam Co Ce F hF).Ψ.r s ∣
      6 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (Ecurve ℓ) * (discr pkg.C.K).natAbs := by
  intro s hdvd
  obtain ⟨h2, h3, hN, hk, -⟩ := movingPrime_facts hM s
  have hp := (pkg.fam Co Ce F hF).Ψ.r_prime s
  rw [discr_eq_kfin pkg hk0 hksq hk4] at hdvd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with h6N | hkd
  · rcases (Nat.Prime.dvd_mul hp).mp h6N with h6 | hN'
    · have h6' : (pkg.fam Co Ce F hF).Ψ.r s ∣ 2 * 3 := h6
      rcases (Nat.Prime.dvd_mul hp).mp h6' with h | h
      · exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
      · exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)
    · exact hN hN'
  · exact hk (Int.natCast_dvd.mpr hkd)

/-- **The field `hrs` of `BaseZeroModelGA pkg hF`**: the moving primes split in `K`,
`(D_K / r) = 1` (tex 3566, 3677, 3912–3916). PROVED from `InputsOverCompanion pkg hF` and
`k < 0` squarefree, `k ≡ 1 (mod 4)`. -/
theorem movingPrimes_hrs (hM : InputsOverCompanion pkg hF) (hk0 : W.toRCData.kfin < 0)
    (hksq : Squarefree W.toRCData.kfin) (hk4 : W.toRCData.kfin % 4 = 1) :
    ∀ s, jacobiSym (discr pkg.C.K) ((pkg.fam Co Ce F hF).Ψ.r s) = 1 := by
  intro s
  rw [discr_eq_kfin pkg hk0 hksq hk4]
  exact (movingPrime_facts hM s).2.2.2.2

end ZInQ.Contrib.OneProof.Ms2Heegner
