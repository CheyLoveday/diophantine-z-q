import ZInQKernel.Contrib.OneProof.Ms2Calibration.Blocks.Frobenius

/-!
# The determinant of the Tate-module Frobenius and the residue fields above a split prime

Manuscript `diophantine_zq.tex`, the moving prime (tex 4066–4075) and the field `K = ℚ(√k)`
(tex 2720).

* `two_pow_not_mem` (PROVED): `2^k` does not lie in a prime above an odd prime `r`.
* **`det_localTate_of_frob`** (PROVED, no print): at a place `v ∋ r` (`r` an odd prime) with
  residue field of cardinality `r`, the Tate-module matrix of a Frobenius lift has determinant `r`.
  The proof uses the tree's Frobenius dictionary (`decompMap_isArithFrobAt`), Mathlib's action of
  an arithmetic Frobenius on roots of unity (`IsArithFrobAt.apply_eq_pow_absNorm_of_pow_eq_one`)
  and the tree's Weil-pairing determinant (`det_tateMatrix_eq_of_frob`).
* `FrobeniusTateTracePrint` (PRINT, UNREAD): the trace half of `FrobeniusTateCharPolyPrint`
  (Silverman AEC, Theorem V.2.3.1 and Proposition VII.3.1(b));
  **`frobeniusTateCharPolyPrint_of_trace`** (PROVED): the trace print and `det_localTate_of_frob`
  give the full print `FrobeniusTateCharPolyPrint`.
* **`card_residue_of_two_places`** (PROVED): in a number field of degree at most two, a prime
  `r` lying in two distinct places has residue fields of cardinality `r` there (the norm of `(r)`
  is `r^{[K:ℚ]}` and `w w' ∣ (r)`).
* **`finrank_quadraticField_le`** (PROVED): `[ℚ(√k) : ℚ] ≤ 2`.

Kinds: one PRINT leaf (UNREAD) and PROVED theorems.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Calibration.Blocks

open NumberField IsDedekindDomain Polynomial IntermediateField
open ZInQ.Manuscript.RC.SelmerComplex (Places Gloc urRes decompMap)
open ZInQ.Contrib.CloudB3RC53.UnramifiedComplex (frobElt eUr frobElt_eUr)
open ZInQ.Contrib.RC53Assist.Calibration (localTateMatrix)
open ZInQ.Contrib.RC53Assist.FrobeniusMatch (localPrime localPrime_under decompMap_isArithFrobAt)

/-- `2^k` does not lie in a prime above an odd prime. PROVED. -/
theorem two_pow_not_mem {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (r : ℕ)
    (hr : r.Prime) (hr2 : r ≠ 2) (hv : ((r : ℕ) : 𝓞 K) ∈ v.asIdeal) (k : ℕ) :
    ((2 ^ k : ℕ) : 𝓞 K) ∉ v.asIdeal := by
  intro h
  have h2v : (2 : 𝓞 K) ∈ v.asIdeal := by
    have : (2 : 𝓞 K) ^ k ∈ v.asIdeal := by simpa using h
    exact v.isPrime.mem_of_pow_mem k this
  obtain ⟨m, hm⟩ := hr.odd_of_ne_two hr2
  have h1 : (1 : 𝓞 K) = ((r : ℕ) : 𝓞 K) - (m : 𝓞 K) * 2 := by rw [hm]; push_cast; ring
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
    (h1 ▸ sub_mem hv (Ideal.mul_mem_left _ _ h2v)))

/-- **The Tate-module Frobenius has determinant `r`** at a place above `r` with residue field of
cardinality `r`. PROVED. -/
theorem det_localTate_of_frob {K : Type} [Field K] [NumberField K]
    {S : Set (HeightOneSpectrum (𝓞 K))} (E : WeierstrassCurve ℚ) [E.IsElliptic] (v : Places K S)
    (φ : Gloc K v.1) (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hv : ((r : ℕ) : 𝓞 K) ∈ v.1.asIdeal)
    (hres : Nat.card (𝓞 K ⧸ v.1.asIdeal) = r) (hφ : urRes K v.1 φ = frobElt (eUr K v.1)) :
    (localTateMatrix E v φ).det = (r : ℤ_[2]) := by
  have hlift : TauCeti.IsArithFrobeniusLift (v.1.adicCompletion K) φ := by
    unfold TauCeti.IsArithFrobeniusLift
    rw [← frobElt_eUr]
    exact hφ
  have hF := decompMap_isArithFrobAt v.1 φ hlift
  have : (localPrime v.1).LiesOver v.1.asIdeal := ⟨(localPrime_under v.1).symm⟩
  rw [localTateMatrix]
  apply ZInQ.Manuscript.RC.GlueSweep.Tate.det_tateMatrix_eq_of_frob
  intro k ζ hζ
  refine (ZInQ.Manuscript.RC.KummerMaps.tateGalToQ_apply (ZInQ.Manuscript.RC.KummerMaps.tateAlgEquiv K)
    (decompMap K v.1 φ) ζ).trans ?_
  have hζ' : ((ZInQ.Manuscript.RC.KummerMaps.tateAlgEquiv K).symm ζ) ^ (2 ^ k) = 1 := by
    rw [← map_pow, hζ, map_one]
  have := AlgHom.IsArithFrobAt.apply_eq_pow_absNorm_of_pow_eq_one hζ' v.1
    (two_pow_not_mem v.1 r hr hr2 hv k) (localPrime v.1) hF
  refine (congrArg (ZInQ.Manuscript.RC.KummerMaps.tateAlgEquiv K) this).trans ?_
  rw [map_pow, AlgEquiv.apply_symm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
    hres]

/-- **PRINT (UNREAD)**: the trace half of `FrobeniusTateCharPolyPrint` (Silverman AEC, 2nd ed.,
Theorem V.2.3.1 with Proposition VII.3.1(b)). Definition (Prop). -/
def FrobeniusTateTracePrint : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (Ez : WeierstrassCurve ℤ),
    Ez.map (Int.castRingHom ℚ) = E →
    ∀ (r : ℕ), r.Prime → r ≠ 2 → ¬ (r : ℤ) ∣ Ez.Δ →
    ∀ (K : Type) [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K))) (v : Places K S)
      (φ : Gloc K v.1),
      ((r : ℕ) : 𝓞 K) ∈ v.1.asIdeal → Nat.card (𝓞 K ⧸ v.1.asIdeal) = r →
      urRes K v.1 φ = frobElt (eUr K v.1) →
      (localTateMatrix E v φ).trace =
          (((r : ℤ) + 1 - (Nat.card ((Ez.map (Int.castRingHom (ZMod r))).toAffine.Point) : ℤ) : ℤ) :
            ℤ_[2])

/-- **The full print from its trace half**: the determinant half is `det_localTate_of_frob`.
PROVED. -/
theorem frobeniusTateCharPolyPrint_of_trace (hT : FrobeniusTateTracePrint) :
    FrobeniusTateCharPolyPrint := by
  intro E _ Ez hEz r hr hr2 hΔ K _ _ S v φ hv hres hφ
  exact ⟨hT E Ez hEz r hr hr2 hΔ K S v φ hv hres hφ,
    det_localTate_of_frob E v φ r hr hr2 hv hres hφ⟩

/-- **Residue fields above a prime lying in two places of a field of degree at most two.**
PROVED. -/
theorem card_residue_of_two_places {K : Type} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K ≤ 2) (r : ℕ) (hr : r.Prime) (w w' : HeightOneSpectrum (𝓞 K))
    (hw : ((r : ℕ) : 𝓞 K) ∈ w.asIdeal) (hw' : ((r : ℕ) : 𝓞 K) ∈ w'.asIdeal) (hne : w ≠ w') :
    Nat.card (𝓞 K ⧸ w.asIdeal) = r := by
  have hnorm : Ideal.absNorm (Ideal.span {((r : ℕ) : 𝓞 K)}) = r ^ Module.finrank ℚ K := by
    rw [Ideal.absNorm_span_singleton]
    have : ((r : ℕ) : 𝓞 K) = algebraMap ℤ (𝓞 K) (r : ℤ) := by simp
    rw [this, Algebra.norm_algebraMap, RingOfIntegers.rank]
    simp [Int.natAbs_pow]
  have hle : Ideal.span {((r : ℕ) : 𝓞 K)} ≤ w.asIdeal * w'.asIdeal := by
    rw [Ideal.mul_eq_inf_of_coprime (Ideal.IsMaximal.coprime_of_ne w.isMaximal w'.isMaximal
      (fun h => hne (HeightOneSpectrum.ext h))), Ideal.span_le, Set.singleton_subset_iff]
    exact ⟨hw, hw'⟩
  have hd := Ideal.absNorm_dvd_absNorm_of_le hle
  rw [hnorm, map_mul] at hd
  obtain ⟨a, -, hA⟩ := (Nat.dvd_prime_pow hr).1 (dvd_of_mul_right_dvd hd)
  obtain ⟨b, -, hB⟩ := (Nat.dvd_prime_pow hr).1 (dvd_of_mul_left_dvd hd)
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hA
    exact w.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 hA)
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hB
    exact w'.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 hB)
  rw [hA, hB, ← pow_add] at hd
  have hab := (Nat.pow_dvd_pow_iff_le_right hr.one_lt).1 hd
  have ha1 : a = 1 := by omega
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, hA, ha1, pow_one]

/-- `[ℚ(√k) : ℚ] ≤ 2`. PROVED. -/
theorem finrank_quadraticField_le (k : ℤ) :
    Module.finrank ℚ (ZInQ.Manuscript.RC53Assist.CentralUniversal.QuadraticField k) ≤ 2 := by
  set α := ZInQ.Manuscript.RC53Assist.QuadraticDescent.sqrtK k with hα
  have hp : (X ^ 2 - C (k : ℚ)).Monic := monic_X_pow_sub_C _ (by norm_num)
  have hev : aeval α (X ^ 2 - C (k : ℚ)) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, hα, ZInQ.Manuscript.RC53Assist.QuadraticDescent.sqrtK_sq]
    simp [ZInQ.Manuscript.RC53Assist.QuadraticDescent.sepMap]
  have hint : IsIntegral ℚ α := ⟨_, hp, by rwa [← aeval_def]⟩
  change Module.finrank ℚ ℚ⟮α⟯ ≤ 2
  rw [IntermediateField.adjoin.finrank hint]
  have h := minpoly.min ℚ α hp hev
  rw [degree_X_pow_sub_C (by norm_num)] at h
  exact natDegree_le_of_degree_le h

end ZInQ.Contrib.OneProof.Ms2Calibration.Blocks
