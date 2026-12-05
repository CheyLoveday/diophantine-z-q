import ZInQKernel.Contrib.OneProof.MsAppFLocal.Source
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.AppFRealization_Printed

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.MsAppFLocal.Source` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.EvenAuxFaithful.ScopedSourceNC.nf
attribute [local instance] ZInQ.Manuscript.RC.EvenBudget.SourceAtPlaceNC.instField
attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
namespace ZInQ.Manuscript.RC.MsAppFLocal

open ZInQ.Manuscript AddressGenuine AuxInputs Wiring EvenBudget EvenJoin EvenExpansion
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Odd ZInQ.Manuscript.RC.EvenAuxFaithful
open O12 O12Local BlocksPerU ThetaCoeff Matrix
open ZInQ.Contrib.CloudB3RC53
open IsDedekindDomain NumberField ModularForm ModularFormClass UpperHalfPlane
open ZInQ.Manuscript.RC.AppFRealization
section Row

variable {ℓ : ℕ} {W : WData ℓ} {C : CentralNormalizationNC (Ecurve ℓ)}
variable {τ : SqClass (conductor W.S)} {P : EvenSourceNC W C τ}
variable {hS : SupportSpec W} {i : Fin 2} {U : Finset ℕ}
variable {F : IntermediateField ℚ ℂ} [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
variable {A : ∀ b : EvenBlock U, CuspBlockExpansion (evenBlockLevelNC P b)
  (evenBlockSeriesNC P hS i b)}
variable [NeZero (movingLevelNC P U)]
variable (hU : ∀ q ∈ U, (evenTypes W.S hS.1).Good q)
variable (hB : IsMovingCharacterNC P U (A none).χ)
variable (hJ : ∀ j : ↥(subscripts U), IsUnaryCharacterNC P i j.val (A (some j)).χ)
variable {q : ℕ} (hq : q ∈ U)
include hU hq in
theorem moving_splitNC : movingLevelNC P U = q * movingLevelNC P (U.erase q) ∧
    q.Coprime (movingLevelNC P (U.erase q)) := by
  have hsplit : movingLevelNC P U = q * movingLevelNC P (U.erase q) := by
    unfold movingLevelNC
    rw [← Finset.mul_prod_erase U (fun q : ℕ => q) hq]
    ac_rfl
  refine ⟨hsplit, (Nat.Prime.coprime_iff_not_dvd (hU q hq).1).mpr fun h => ?_⟩
  exact tested_square_not_dvd_movingLevelNC (P := P) (hS := hS) hU hq
    (by rw [hsplit, pow_two]; exact Nat.mul_dvd_mul_left _ h)

include hU hq hB hJ in
/-- The value of the nebentypus at a lift of a residue, one at the complementary level,
is the quadratic residue symbol. -/
theorem source_char_quadraticNC [Fact q.Prime] (s : RowSourcesNC A) (hs : q ∣ s.val.level)
    {n : ℕ} (hn : n.Coprime (movingLevelNC P U))
    (hnM : n ≡ 1 [MOD movingLevelNC P (U.erase q)]) :
    (s.val.char (ZMod.unitOfCoprime n (hn.of_dvd_right (cuspSource_dvd _ s))) : ℂ) =
      (quadraticChar (ZMod q) (n : ZMod q) : ℂ) := by
  have hp := (hU q hq).1
  have h4 : 4 ∣ movingLevelNC P (U.erase q) := (evenMaskedNC P hS).1.trans (dvd_mul_right _ _)
  have hn4 : n % 4 = 1 := Nat.ModEq.of_dvd h4 hnM
  rw [tested_sourceChar_at_tested_unitNC hU hq hB hJ s hs hn hnM,
    jacobiSym.quadratic_reciprocity_one_mod_four' (hp.odd_of_ne_two (hU q hq).ne_two) hn4,
    ← jacobiSym.legendreSym.to_jacobiSym, legendreSym, Int.cast_natCast]

include hU hq hB hJ in
/-- **The nebentypus of a tested source is not defined modulo the complementary level.** -/
theorem source_char_not_definedNC [Fact q.Prime] (s : RowSourcesNC A) (hs : q ∣ s.val.level) :
    ¬ ∃ χ' : (ZMod (s.val.level / q))ˣ →* ℂˣ,
      ∀ u, s.val.char u = χ' (ZMod.unitsMap (Nat.div_dvd_of_dvd hs) u) := by
  classical
  rintro ⟨χ', hχ'⟩
  obtain ⟨hsplit, hcop⟩ := moving_splitNC hU hq (P := P) (hS := hS)
  set M' := movingLevelNC P (U.erase q)
  have hp := (hU q hq).1
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' (F := ZMod q)
    (by rw [ZMod.ringChar_zmod_n]; exact (hU q hq).ne_two)
  obtain ⟨n, hnq, hnM⟩ := Nat.chineseRemainder hcop (a : ZMod q).val 1
  have hnZ : (n : ZMod q) = (a : ZMod q) := by
    rw [← ZMod.natCast_zmod_val (a : ZMod q), ZMod.natCast_eq_natCast_iff']
    exact hnq
  have hnp : n.Coprime q := (ZMod.isUnit_iff_coprime _ _).mp (hnZ.symm ▸ a.isUnit)
  have hnM' : n.Coprime M' := by rw [Nat.Coprime, hnM.gcd_eq, Nat.gcd_one_left]
  have hn : n.Coprime (movingLevelNC P U) := by rw [hsplit]; exact hnp.mul_right hnM'
  have hval := source_char_quadraticNC hU hB hJ hq s hs hn hnM
  rw [hnZ, ha] at hval
  -- the complementary level divides `M'`
  obtain ⟨M, hM, -⟩ := tested_sourceLevel_exponent_oneNC hU hq s hs
  have hdiv : s.val.level / q ∣ M' := by
    have h1 : q * M ∣ q * M' := hM ▸ hsplit ▸ cuspSource_dvd _ s
    rw [hM, Nat.mul_div_cancel_left _ hp.pos]
    exact Nat.dvd_of_mul_dvd_mul_left hp.pos h1
  have hone : ZMod.unitsMap (Nat.div_dvd_of_dvd hs)
      (ZMod.unitOfCoprime n (hn.of_dvd_right (cuspSource_dvd _ s))) = 1 := by
    apply Units.ext
    rw [ZMod.unitsMap_unitOfCoprime]
    rw [ZMod.coe_unitOfCoprime, Units.val_one, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    exact Nat.ModEq.of_dvd hdiv hnM
  rw [hχ', hone, map_one, Units.val_one] at hval
  norm_num at hval

include hU hq hB hJ in
/-- **`a_q ≠ 0`** at a tested source, from the printed absolute value. -/
theorem source_coeff_ne_zeroNC [Fact q.Prime] (hMiy : MiyakeThm4617) (s : RowSourcesNC A)
    (hs : q ∣ s.val.level) : s.val.coeff q ≠ 0 := by
  let : NeZero s.val.level := ⟨s.val.level_ne⟩
  have h := hMiy s.val.level s.val.newform q (hU q hq).1 hs
    (source_char_not_definedNC hU hB hJ hq s hs)
  intro h0
  have h0' : (qExpansion 1 s.val.newform.toCuspForm).coeff q = 0 := h0
  rw [h0', norm_zero] at h
  exact (Real.sqrt_pos.mpr (by exact_mod_cast (hU q hq).1.pos)).ne h

end Row

end ZInQ.Manuscript.RC.MsAppFLocal
