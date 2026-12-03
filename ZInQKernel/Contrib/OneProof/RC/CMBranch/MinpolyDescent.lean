import ZInQKernel.Contrib.OneProof.RC.ModFnClassify.Classification
import ZInQKernel.Contrib.OneProof.RC.ModFnField.Descent
import ZInQKernel.Contrib.CloudB2X0Transitive.Vendor.AnthropicFLT.Theorems.Thm_ModularCurve_finrank_adjoin_jqN_eq_dedekindPsi

/-! Rational minimal polynomials over `ℚ(j(q))` of generators of the level-`N` field stay
minimal over `ℂ(j(q))`. -/

noncomputable section

open Polynomial ModularCurve IntermediateField
open ZInQ.Manuscript.RC.ModFnField ZInQ.Manuscript.RC.ModFnClassify

namespace ZInQ.Manuscript.RC.CMBranch

/-- The rational field `ℚ(j(q))` inside the rational Laurent series. -/
abbrev ratJField : IntermediateField ℚ (LaurentSeries ℚ) := ℚ⟮jq⟯

theorem complexify_jq : complexify jq = jqModC ℂ := map_jqModC (Rat.castHom ℂ)

theorem complexify_jqN (N : ℕ) [NeZero N] : complexify (jqN N) = jqNModC ℂ N := by
  ext n
  by_cases hn : (N : ℤ) ∣ n
  · obtain ⟨k, rfl⟩ := hn
    simpa only [complexify_coeff, jqN, jqNModC, qExpand_coeff_mul] using
      congrArg (fun z : LaurentSeries ℂ => z.coeff k) complexify_jq
  · simp [jqN, jqNModC, qExpand_coeff_of_not_dvd _ _ hn]

/-- The preimage under `complexify` of a complex intermediate field, as a rational
intermediate field. -/
def complexifyComap (F : IntermediateField ℂ (LaurentSeries ℂ)) :
    IntermediateField ℚ (LaurentSeries ℚ) :=
  (F.toSubfield.comap complexify).toIntermediateField fun r => by
    change complexify (algebraMap ℚ (LaurentSeries ℚ) r) ∈ F
    rw [eq_ratCast (algebraMap ℚ (LaurentSeries ℚ)) r, map_ratCast]
    exact SubfieldClass.ratCast_mem F r

theorem mem_complexifyComap {F : IntermediateField ℂ (LaurentSeries ℂ)} {a : LaurentSeries ℚ} :
    a ∈ complexifyComap F ↔ complexify a ∈ F := Iff.rfl

theorem complexify_mem_complexJField {a : LaurentSeries ℚ} (ha : a ∈ ratJField) :
    complexify a ∈ complexJField := by
  have hle : ratJField ≤ complexifyComap complexJField := by
    rw [IntermediateField.adjoin_simple_le_iff, mem_complexifyComap, complexify_jq]
    exact IntermediateField.mem_adjoin_simple_self ℂ _
  exact hle ha

/-- `complexify`, restricted to `ℚ(j(q)) → ℂ(j(q))`. -/
def ratToComplexJ : ratJField →+* complexJField :=
  (complexify.comp (algebraMap ratJField (LaurentSeries ℚ))).codRestrict complexJField
    (fun x => complexify_mem_complexJField x.2)

@[simp] theorem coe_ratToComplexJ (x : ratJField) :
    (ratToComplexJ x : LaurentSeries ℂ) = complexify x := rfl

theorem algebraMap_comp_ratToComplexJ :
    (algebraMap complexJField (LaurentSeries ℂ)).comp ratToComplexJ =
      complexify.comp (algebraMap ratJField (LaurentSeries ℚ)) :=
  RingHom.ext fun _ => rfl

theorem aeval_map_ratToComplexJ (p : ratJField[X]) (s : LaurentSeries ℚ) :
    aeval (complexify s) (p.map ratToComplexJ) = complexify (aeval s p) := by
  rw [aeval_def, eval₂_map, algebraMap_comp_ratToComplexJ, aeval_def, hom_eval₂]

/-- The level-`N` field lies in the simple extension of `ℚ(j(q))` by `j(Nq)`. -/
theorem mem_ratJ_adjoin_jqN {N : ℕ} [NeZero N] {s : LaurentSeries ℚ}
    (hs : s ∈ modularFunctionField N) : s ∈ ratJField⟮jqN N⟯ := by
  let T : IntermediateField ℚ (LaurentSeries ℚ) :=
    (ratJField⟮jqN N⟯).toSubfield.toIntermediateField fun r => by
      change algebraMap ℚ (LaurentSeries ℚ) r ∈ ratJField⟮jqN N⟯
      rw [eq_ratCast (algebraMap ℚ (LaurentSeries ℚ)) r]
      exact SubfieldClass.ratCast_mem _ r
  have hle : modularFunctionField N ≤ T := by
    rw [modularFunctionField, IntermediateField.adjoin_le_iff, Set.insert_subset_iff,
      Set.singleton_subset_iff]
    refine ⟨?_, ?_⟩
    · exact (ratJField⟮jqN N⟯).algebraMap_mem
        ⟨jq, IntermediateField.mem_adjoin_simple_self ℚ jq⟩
    · exact IntermediateField.mem_adjoin_simple_self ratJField (jqN N)
  exact hle hs

theorem finrank_ratJ_adjoin_jqN (N : ℕ) [NeZero N] :
    Module.finrank ratJField (ratJField⟮jqN N⟯) = dedekindPsi N :=
  finrank_adjoin_jqN_eq_dedekindPsi N

theorem dedekindPsi_pos (N : ℕ) [NeZero N] : 0 < dedekindPsi N := by
  unfold dedekindPsi
  have h1 : 1 ∈ N.divisors.filter Squarefree :=
    Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr (NeZero.ne N), squarefree_one⟩
  calc 0 < N / 1 := by simpa using Nat.pos_of_ne_zero (NeZero.ne N)
    _ ≤ _ := Finset.single_le_sum (fun _ _ => Nat.zero_le _) h1

theorem finiteDimensional_ratJ_adjoin_jqN (N : ℕ) [NeZero N] :
    FiniteDimensional ratJField (ratJField⟮jqN N⟯) := by
  have : Module.Free ratJField (ratJField⟮jqN N⟯) := Module.Free.of_divisionRing _ _
  exact Module.finite_of_finrank_pos (by rw [finrank_ratJ_adjoin_jqN]; exact dedekindPsi_pos N)

/-- Every element of the level-`N` field is integral over `ℚ(j(q))` of degree at most `ψ(N)`. -/
theorem minpoly_ratJ_natDegree_le {N : ℕ} [NeZero N] {s : LaurentSeries ℚ}
    (hs : s ∈ modularFunctionField N) :
    IsIntegral ratJField s ∧ (minpoly ratJField s).natDegree ≤ dedekindPsi N := by
  let E := ratJField⟮jqN N⟯
  have : FiniteDimensional ratJField E := finiteDimensional_ratJ_adjoin_jqN N
  have : Module.Free ratJField E := Module.Free.of_divisionRing _ _
  let x : E := ⟨s, mem_ratJ_adjoin_jqN hs⟩
  have hx : IsIntegral ratJField x := IsIntegral.of_finite ratJField x
  have hxs : IsIntegral ratJField s := IntermediateField.isIntegral_iff.mp hx
  refine ⟨hxs, ?_⟩
  have h1 : minpoly ratJField s = minpoly ratJField x := by
    simpa [x] using (IntermediateField.minpoly_eq x).symm
  rw [h1, ← finrank_ratJ_adjoin_jqN N]
  exact minpoly.natDegree_le x

/-- **Minimal polynomial descent.** For a generator `s` of the level-`N` field over `ℚ(j(q))`,
the minimal polynomial of its complexification over `ℂ(j(q))` is the complexified rational
minimal polynomial, of degree `ψ(N)`. -/
theorem minpoly_complexify_eq {N : ℕ} [NeZero N] {s : LaurentSeries ℚ}
    (hs : s ∈ modularFunctionField N)
    (hgen : jqN N ∈ IntermediateField.adjoin ℚ ({jq, s} : Set (LaurentSeries ℚ))) :
    IsIntegral complexJField (complexify s) ∧
      minpoly complexJField (complexify s) = (minpoly ratJField s).map ratToComplexJ ∧
      (minpoly complexJField (complexify s)).natDegree = dedekindPsi N := by
  obtain ⟨hint, hdeg⟩ := minpoly_ratJ_natDegree_le hs
  set m := minpoly ratJField s
  have hm : m.Monic := minpoly.monic hint
  have hmC : (m.map ratToComplexJ).Monic := hm.map _
  have hroot : aeval (complexify s) (m.map ratToComplexJ) = 0 := by
    rw [aeval_map_ratToComplexJ, minpoly.aeval, map_zero]
  have hintC : IsIntegral complexJField (complexify s) := ⟨_, hmC, hroot⟩
  have hdvd : minpoly complexJField (complexify s) ∣ m.map ratToComplexJ :=
    minpoly.dvd _ _ hroot
  -- lower bound: `j(Nq)` lies in `ℂ(j(q))(complexify s)`
  have hjN : jqNModC ℂ N ∈ complexJField⟮complexify s⟯ := by
    have hle : IntermediateField.adjoin ℚ ({jq, s} : Set (LaurentSeries ℚ)) ≤
        complexifyComap ((complexJField⟮complexify s⟯).restrictScalars ℂ) := by
      rw [IntermediateField.adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
      refine ⟨?_, ?_⟩
      · change complexify jq ∈ complexJField⟮complexify s⟯
        rw [complexify_jq]
        exact (complexJField⟮complexify s⟯).algebraMap_mem
          ⟨jqModC ℂ, IntermediateField.mem_adjoin_simple_self ℂ _⟩
      · exact IntermediateField.mem_adjoin_simple_self complexJField (complexify s)
    have := hle hgen
    rw [mem_complexifyComap, complexify_jqN] at this
    exact this
  have hfin : FiniteDimensional complexJField (complexJField⟮complexify s⟯) :=
    IntermediateField.adjoin.finiteDimensional hintC
  have : Module.Free complexJField (complexJField⟮complexify s⟯) :=
    Module.Free.of_divisionRing _ _
  have hlow : dedekindPsi N ≤ (minpoly complexJField (complexify s)).natDegree := by
    obtain ⟨hjint, hjdeg⟩ := complex_jN_minpoly_degree N
    let y : complexJField⟮complexify s⟯ := ⟨jqNModC ℂ N, hjN⟩
    have hy : minpoly complexJField (jqNModC ℂ N) = minpoly complexJField y := by
      simpa [y] using (IntermediateField.minpoly_eq y).symm
    rw [← hjdeg, hy, ← IntermediateField.adjoin.finrank hintC]
    exact minpoly.natDegree_le y
  have heq : minpoly complexJField (complexify s) = m.map ratToComplexJ := by
    refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hintC) hmC hdvd ?_).symm
    rw [natDegree_map]
    exact hdeg.trans hlow
  refine ⟨hintC, heq, le_antisymm ?_ hlow⟩
  rw [heq, natDegree_map]
  exact hdeg

end ZInQ.Manuscript.RC.CMBranch
