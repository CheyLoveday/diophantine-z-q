import ZInQKernel.Contrib.OneProof.Ms2Calibration.Disk.Wiring

/-!
# The residue cardinality at a split moving place

Proposition `ex:arith-central-calibration` (`diophantine_zq.tex`, tex 4062–4075: "either place
above the split moving prime").

For a quadratic field `K` and a prime `r` lying in two distinct maximal ideals `w ≠ w'` of `𝓞 K`
(the fields `hwmov`, `hwmov'`, `hwne` of `GenuineLocalBlockModel`), `|𝓞_K / w| = r`
(`card_residue_eq_of_split`, from `∑ e_q f_q = [K : ℚ] = 2`). This discharges the side hypothesis
`|𝓞_K/w| = r` of `presMovOfPrints` (`presMovOfPrintsSplit`). PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Calibration.Disk

open NumberField IsDedekindDomain Module
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Contrib.RC53Assist.Calibration
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
/-- A maximal ideal of `𝓞 K` containing the prime `r` lies over `(r)`. PROVED. -/
theorem comap_eq_span_of_mem {r : ℕ} (hr : r.Prime) (w : HeightOneSpectrum (𝓞 K))
    (hw : (r : 𝓞 K) ∈ w.asIdeal) :
    Ideal.span {(r : ℤ)} = w.asIdeal.comap (algebraMap ℤ (𝓞 K)) := by
  have hmax : (Ideal.span {(r : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hr).irreducible
  have : (w.asIdeal.comap (algebraMap ℤ (𝓞 K))).IsPrime := Ideal.comap_isPrime _ _
  apply hmax.eq_of_le this.ne_top
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
  simpa using hw

/-- **At a split prime of a quadratic field the residue field has `r` elements.** PROVED. -/
theorem card_residue_eq_of_split (hK : finrank ℚ K = 2) {r : ℕ} (hr : r.Prime)
    {w w' : HeightOneSpectrum (𝓞 K)} (hw : (r : 𝓞 K) ∈ w.asIdeal)
    (hw' : (r : 𝓞 K) ∈ w'.asIdeal) (hne : w ≠ w') :
    Nat.card (𝓞 K ⧸ w.asIdeal) = r := by
  set p : Ideal ℤ := Ideal.span {(r : ℤ)}
  have : p.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hr).irreducible
  have : Fintype (p.primesOver (𝓞 K)) := Fintype.ofFinite _
  have hpw := w.isPrime
  have hpw' := w'.isPrime
  have hl : w.asIdeal.LiesOver p := ⟨comap_eq_span_of_mem hr w hw⟩
  have hl' : w'.asIdeal.LiesOver p := ⟨comap_eq_span_of_mem hr w' hw'⟩
  have hsum := Ideal.sum_ramification_inertia_eq_finrank p (𝓞 K)
  rw [RingOfIntegers.rank, hK] at hsum
  let a : p.primesOver (𝓞 K) := ⟨w.asIdeal, hpw, hl⟩
  let b : p.primesOver (𝓞 K) := ⟨w'.asIdeal, hpw', hl'⟩
  have hab : a ≠ b := fun h => hne (HeightOneSpectrum.ext (congrArg Subtype.val h))
  have hpos : ∀ q : p.primesOver (𝓞 K),
      1 ≤ (q : Ideal (𝓞 K)).ramificationIdx ℤ * (q : Ideal (𝓞 K)).inertiaDeg ℤ := by
    intro q
    have : (q : Ideal (𝓞 K)).IsPrime := q.2.1
    have h1 := Ideal.ramificationIdx_pos ℤ (q : Ideal (𝓞 K))
    have h2 := Ideal.inertiaDeg_pos (q : Ideal (𝓞 K)) ℤ
    exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero h1.ne' h2.ne')
  have hle : (a : Ideal (𝓞 K)).ramificationIdx ℤ * (a : Ideal (𝓞 K)).inertiaDeg ℤ +
      (b : Ideal (𝓞 K)).ramificationIdx ℤ * (b : Ideal (𝓞 K)).inertiaDeg ℤ ≤ 2 := by
    rw [← hsum, ← Finset.sum_pair hab (f := fun q : p.primesOver (𝓞 K) =>
      (q : Ideal (𝓞 K)).ramificationIdx ℤ * (q : Ideal (𝓞 K)).inertiaDeg ℤ)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have hb := hpos b
  have hone : (a : Ideal (𝓞 K)).ramificationIdx ℤ * (a : Ideal (𝓞 K)).inertiaDeg ℤ = 1 := by
    have ha := hpos a
    omega
  have hf : w.asIdeal.inertiaDeg ℤ = 1 := Nat.dvd_one.1 (Dvd.intro_left _ hone)
  have hn := Ideal.natAbs_pow_inertiaDeg (r : ℤ) w.asIdeal
  rw [hf, pow_one, Int.natAbs_natCast] at hn
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, ← hn]

variable {S : Set (HeightOneSpectrum (𝓞 K))} {W : WeierstrassCurve K} [W.IsElliptic]
  {s : KS K S} {h : K} {hs : s ^ 2 = algebraMap K (KS K S) h} {hs0 : s ≠ 0}
  {hFull : ∀ i : ℕ, FullTorsion K S W (2 ^ i)}

/-- **The field `presMov` at a place above a split moving prime of a quadratic field**: as
`presMovOfPrints`, with the residue cardinality derived from `hwmov`, `hwmov'`, `hwne`. PROVED. -/
def presMovOfPrintsSplit (hK : finrank ℚ K = 2) (w w' : Places K S) (σ : Gloc K w.1)
    {rmov : ℕ} (hr : rmov.Prime) (chimov : ℤ) (FrZ : Matrix (Fin 2) (Fin 2) ℤ_[2])
    (hw : (rmov : 𝓞 K) ∈ w.1.asIdeal) (hw' : (rmov : 𝓞 K) ∈ w'.1.asIdeal) (hne : w ≠ w')
    (hP : ∀ i : ℕ, UnramifiedQuotientPrint W i (centralChar i s hs hs0) w s hs hs0 (hFull i)
      (isLocallyQuadAt_centralChar i s hs hs0 w.1))
    (h2 : (2 : 𝓞 K) ∉ w.1.asIdeal) (hgood : GoodReductionV (localTwist W h w.1))
    (hσ : IsArithFrobenius σ rmov)
    (F : ∀ i : ℕ, FrobMatrixModel W i (centralChar i s hs hs0) w σ chimov FrZ) :
    ∀ i : ℕ, PresentsLocalQuotient W i (centralChar i s hs hs0) w s hs hs0 (hFull i)
      (isLocallyQuadAt_centralChar i s hs hs0 w.1) (chimov • FrZ - (rmov : ℤ_[2]) • 1) :=
  presMovOfPrints w σ rmov chimov FrZ hP h2 hgood
    (card_residue_eq_of_split hK hr hw hw' (fun e => hne (Subtype.ext e))) hσ F

end ZInQ.Contrib.OneProof.Ms2Calibration.Disk
