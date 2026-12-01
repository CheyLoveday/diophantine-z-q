import ZInQKernel.Contrib.OneProof.K16KatoZDTwOne
import ZInQKernel.Contrib.OneProof.K16KatoZDE1
import ZInQKernel.Contrib.OneProof.K16KatoDyadic
import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlLevel

/-!
# Theorem 5.3, Lane RC11-even, App E lane (d): the control step, Kato-side inputs

The 11/5 manuscript (`diophantine_zq.tex`), Appendix E, (K5) and (E.1). Kato's norm relation enters only
through the literature leaf `KatoNorm812c` (Kato, (8.1.2); lane (b)), from which `KatoNorm812` is derived
with the coprimality `(c d, 6N) = 1` supplied by the (K5) fields of the constituent:

* `coprime_six_mul_of_K5` (PROVED): the (K5) conjuncts `gcd(c d, 6) = 1`, `gcd(d, N) = 1`, `c ≡ 1 (N)`
  give `(c d, 6N) = 1`.
* `katoZDE1_nat_of_c` (PROVED): lane (b)'s natural-action (E.1) from the leaf `KatoNorm812c`.
* `katoZDE1_dyNat_of_c` (PROVED): the same for the dyadic classes `katoZDDyNat` (the `2`-part `χ₀ = ψ₂ ∘ κ₈` of
  the character moved into the coefficients by lane (a)'s `ψ`-twist; odd levels), from `KatoNorm812c`. This is
  the form used for every constituent (`ψ₂ = 1` at odd conductor).
* The family level `D' = d · ∏_{q ∈ unused} q` (PROVED): `katoNewPrimes_famLevel` (the new primes from the
  odd level `d ∣ h` to `D'` are exactly the unused primes), `famLevel_odd`, `famLevel_coprime` (from the
  (K5) choice that `c d` is prime to the family support), `dvd_famLevel`.
-/

universe u v w

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open ZInQ.Manuscript.RC.KatoSupport

/-- **The (K5) conjuncts give `(c d, 6N) = 1`** (PROVED). -/
theorem coprime_six_mul_of_K5 {c d N : ℕ} (hcd6 : Int.gcd ((c : ℤ) * (d : ℤ)) 6 = 1)
    (hdN : Int.gcd (d : ℤ) (N : ℤ) = 1) (hcN : (c : ℤ) ≡ 1 [ZMOD (N : ℤ)]) :
    (c * d).Coprime (6 * N) := by
  have h6 : (c * d).Coprime 6 := by
    have h := hcd6
    rw [← Nat.cast_mul, show ((6 : ℤ)) = ((6 : ℕ) : ℤ) by norm_num, Int.gcd_natCast_natCast] at h
    exact h
  have hdN' : d.Coprime N := by
    have h := hdN
    rw [Int.gcd_natCast_natCast] at h
    exact h
  have hcN' : c.Coprime N := by
    obtain ⟨k, hk⟩ := (Int.ModEq.dvd hcN.symm)
    have hco : IsCoprime (c : ℤ) (N : ℤ) := ⟨1, -k, by linear_combination hk⟩
    have h := Int.isCoprime_iff_gcd_eq_one.mp hco
    rw [Int.gcd_natCast_natCast] at h
    exact h
  exact Nat.coprime_mul_iff_right.mpr ⟨h6, Nat.coprime_mul_iff_left.mpr ⟨hcN', hdN'⟩⟩

/-- **Lane (b)'s natural-action (E.1) from the literature leaf `KatoNorm812c`** (PROVED: through
`katoNorm812_of_six` and `katoCoprime_two_of_six`; `KatoNorm812` itself is never assumed). -/
theorem katoZDE1_nat_of_c {E' : WeierstrassCurve ℚ} [E'.IsElliptic]
    {W : ZInQ.Contrib.K16KatoModular.KatoNewformRep E'} {M : ℕ} [NeZero M] (Z : KatoZetaData W M)
    (χ : Gal(katoGTOmega/ℚ) →* ℤˣ) (hχ : IsOpen (χ.ker : Set Gal(katoGTOmega/ℚ)))
    (hP : KatoNorm812c Z) (hcd : (Z.c * Z.ds).Coprime (6 * W.N)) {D D' : ℕ+} (h : (D : ℕ) ∣ D')
    (hodd : Odd (D' : ℕ)) (hcop : (D' : ℕ).Coprime (Z.c * Z.ds)) (ψ : (ZMod D)ˣ →* ℤˣ)
    (hψ : ∀ σ : Gal(katoGTOmega/ℚ), χ σ = ψ (katoCycD D σ))
    (hψ' : ∀ σ : Gal(katoGTOmega/ℚ), χ σ = (ψ.comp (ZMod.unitsMap h)) (katoCycD D' σ)) :
    katoZDYNat Z χ hχ D' (ψ.comp (ZMod.unitsMap h)) hψ' =
      (List.map (fun ℓ => katoEulerFullD (W.a ℓ) (katoPsiAt ψ ℓ) ℓ)
        (katoNewPrimes W D D').toList).prod • katoZDYNat Z χ hχ D ψ hψ :=
  katoZDE1_nat Z χ hχ (katoNorm812_of_six Z hP hcd) (katoCoprime_two_of_six hcd) h hodd hcop ψ hψ

/-- **The new primes from the odd level `d ∣ h` to `d · ∏_{q ∈ unused} q` are the unused primes**
(PROVED). -/
theorem katoNewPrimes_famLevel {E' : WeierstrassCurve ℚ}
    (W : ZInQ.Contrib.K16KatoModular.KatoNewformRep E') {N : ℕ} (hN : N ≠ 0) (fam : BinaryFamily N)
    (x : Fin fam.b → ZMod 2) (hWN0 : W.N ≠ 0) (hWN : W.N.primeFactors ⊆ (2 * N).primeFactors) {d : ℕ}
    (hd0 : d ≠ 0) (hdh : (d : ℤ) ∣ fam.h x) :
    katoNewPrimes W d (d * ∏ q ∈ unusedPrimes fam.support (fam.h x), q) =
      unusedPrimes fam.support (fam.h x) := by
  have hpf : (∏ q ∈ unusedPrimes fam.support (fam.h x), q).primeFactors =
      unusedPrimes fam.support (fam.h x) :=
    Nat.primeFactors_prod fun _ hr => prime_of_mem_unused fam x hr
  have hP0 : (∏ q ∈ unusedPrimes fam.support (fam.h x), q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ hr => (prime_of_mem_unused fam x hr).ne_zero
  have h2dN : 2 * d * W.N ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hd0) hWN0
  rw [katoNewPrimes, Nat.primeFactors_mul hd0 hP0, hpf]
  ext q
  simp only [Finset.mem_sdiff, Finset.mem_union]
  constructor
  · rintro ⟨hq | hq, hq'⟩
    · exfalso
      apply hq'
      have hq2 := Nat.mem_primeFactors.mp hq
      exact Nat.mem_primeFactors.mpr ⟨hq2.1, Dvd.dvd.mul_right (Dvd.dvd.mul_left hq2.2.1 2) _, h2dN⟩
    · exact hq
  · intro hq
    refine ⟨Or.inr hq, fun hq' => ?_⟩
    have hqp := prime_of_mem_unused fam x hq
    have hdvd := (Nat.mem_primeFactors.mp hq').2.1
    rcases (Nat.Prime.dvd_mul hqp).mp hdvd with h2d | hW
    · rcases (Nat.Prime.dvd_mul hqp).mp h2d with h2 | hdq
      · have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp h2
        exact Finset.disjoint_left.mp (unused_disjoint_fixed fam x) hq
          (Nat.mem_primeFactors.mpr ⟨hqp, hq2 ▸ dvd_mul_right 2 N, mul_ne_zero two_ne_zero hN⟩)
      · have hqh : (q : ℤ) ∣ fam.h x := dvd_trans (Int.natCast_dvd_natCast.mpr hdq) hdh
        simp only [unusedPrimes, Finset.mem_filter] at hq
        exact hq.2 hqh
    · exact Finset.disjoint_left.mp (unused_disjoint_fixed fam x) hq
        (hWN (Nat.mem_primeFactors.mpr ⟨hqp, hW, hWN0⟩))

/-- The family level is odd when `d` is (PROVED). -/
theorem famLevel_odd {N : ℕ} (hN : N ≠ 0) (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) {d : ℕ}
    (hd : Odd d) : Odd (d * ∏ q ∈ unusedPrimes fam.support (fam.h x), q) :=
  Nat.odd_mul.mpr ⟨hd, Finset.prod_induction _ Odd (fun _ _ ha hb => Nat.odd_mul.mpr ⟨ha, hb⟩)
    odd_one (fun _ hq => odd_of_mem_unused hN fam x hq)⟩

/-- `d` divides the family level (PROVED). -/
theorem dvd_famLevel {N : ℕ} (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) (d : ℕ) :
    d ∣ d * ∏ q ∈ unusedPrimes fam.support (fam.h x), q :=
  dvd_mul_right _ _

/-- **The family level is prime to `c d`** (PROVED from the (K5) choice that `c d` is prime to the family
support, with `d ∣ h`). -/
theorem famLevel_coprime {N : ℕ} (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) {d m : ℕ}
    (hdh : (d : ℤ) ∣ fam.h x) (hm : ∀ q ∈ fam.support, ¬ q ∣ m) :
    (d * ∏ q ∈ unusedPrimes fam.support (fam.h x), q).Coprime m := by
  refine Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_of_dvd fun k hk hkd hkm => ?_,
    Nat.Coprime.prod_left fun q hq => ?_⟩
  · exact hm k (mem_support_of_dvd fam x hk (dvd_trans (Int.natCast_dvd_natCast.mpr hkd) hdh)) hkm
  · have hqp := prime_of_mem_unused fam x hq
    have hqs : q ∈ fam.support := (Finset.mem_filter.mp hq).1
    exact (Nat.Prime.coprime_iff_not_dvd hqp).mpr (hm q hqs)

/-- **The dyadic natural-action (E.1) from the literature leaf `KatoNorm812c`** (PROVED: through
`katoNorm812_of_six` and `katoCoprime_two_of_six`). -/
theorem katoZDE1_dyNat_of_c {E' : WeierstrassCurve ℚ} [E'.IsElliptic]
    {W : ZInQ.Contrib.K16KatoModular.KatoNewformRep E'} {M : ℕ} [NeZero M] (Z : KatoZetaData W M)
    (χo : Gal(katoGTOmega/ℚ) →* ℤˣ) (hχo : IsOpen (χo.ker : Set Gal(katoGTOmega/ℚ)))
    (ψ₂ : ZInQ.Manuscript.RC.Even.FullGroup 1 →* ℤˣ) (χ : Gal(katoGTOmega/ℚ) →* ℤˣ)
    (hχ : IsOpen (χ.ker : Set Gal(katoGTOmega/ℚ)))
    (hfac : ∀ σ : Gal(katoGTOmega/ℚ), χ σ = χo σ * katoDyChar ψ₂ σ)
    (hP : KatoNorm812c Z) (hcd : (Z.c * Z.ds).Coprime (6 * W.N)) {D D' : ℕ+} (h : (D : ℕ) ∣ D')
    (hodd : Odd (D' : ℕ)) (hcop : (D' : ℕ).Coprime (Z.c * Z.ds)) (ψ : (ZMod D)ˣ →* ℤˣ)
    (hψ : ∀ σ : Gal(katoGTOmega/ℚ), χo σ = ψ (katoCycD D σ))
    (hψ' : ∀ σ : Gal(katoGTOmega/ℚ), χo σ = (ψ.comp (ZMod.unitsMap h)) (katoCycD D' σ)) :
    katoZDDyNat Z χo hχo ψ₂ χ hχ hfac D' (ψ.comp (ZMod.unitsMap h)) hψ' =
      (List.map (fun ℓ => katoEulerFullD (W.a ℓ) (katoPsiAt ψ ℓ * katoPsi8At ψ₂ ℓ) ℓ)
        (katoNewPrimes W D D').toList).prod • katoZDDyNat Z χo hχo ψ₂ χ hχ hfac D ψ hψ :=
  katoZDE1_dyNat Z χo hχo ψ₂ χ hχ hfac (katoNorm812_of_six Z hP hcd) (katoCoprime_two_of_six hcd) h
    hodd hcop ψ hψ

end ZInQ.Manuscript.RC.Even.ExpStar
