import ZInQKernel.Contrib.OneProof.Ms7E24.Local.AdicCompletion
import ZInQKernel.Contrib.OneProof.Ms7E17.GoodReduction.GoodReductionPrinted
import ZInQKernel.Contrib.OneProof.Ms7E17.FixedLevel.GoodModelDescent

/-!
# Good reduction over `K` gives good reduction over `K_v`; the I.3.8 and Serre–Tate adapters

* **Base change** (`hasGoodReductionOverCompletion_of_hasGoodReductionAt`): if a change of
  variables over a number field `K` gives `W` coefficients of `v`-valuation `≤ 1` and a
  discriminant of valuation `1`, the same change of variables, mapped to `K_v`, does this for
  `W_{K_v}` (the valuation of `K_v` extends that of `K`). This is the direction opposite to the
  descent `Ms7E17.goodReductionDescent_proof`; together they give
  `hasGoodReductionOverCompletion_iff_hasGoodReductionAt`.
* **Milne ADT I.3.8, good-reduction clause, over `K_v`** (`MilneADT_I_3_8_GoodReduction_Kv`):
  E17's printed leaf, with the hypotheses in the print's own setting: `K_v` is a nonarchimedean
  local field in the sense of p. 26 (`MilneP26`) and `A = W_{K_v}` has good reduction over `K_v`.
  The adapter `milneADT_I_3_8_GoodReduction_printed_of_Kv` discharges the first hypothesis by L0v
  (`exists_milneP26_Kv`) and the second by base change; composed with E17's adapter it gives the
  consumed form (`milneADT_I_3_8_GoodReduction_of_Kv`).
* **Serre–Tate, Theorem 1, converse, with the residue field of `K_v`**
  (`SerreTate1968_Thm1_converse_k`): E20's leaf with the hypothesis `2 ∉ v` replaced by the print's
  hypotheses on the residue field `k` of `K_v`: `char k ≠ 2` and `k` perfect. The adapter
  `serreTate1968_Thm1_converse_of_k` reaches E17's leaf with both links explicit: B4′
  (`two_not_mem_iff_ringChar_Kv`, `perfectField_residueField_Kv`) and L0v
  (`inertiaST_le_ker_L0v`); `hasGoodReductionAt_of_fullTorsion_k` is the consumed form.

Kinds: `MilneADT_I_3_8_GoodReduction_Kv`, `SerreTate1968_Thm1_converse_k`: printed statements.
Everything else: PROVED. Standard axioms.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E24

open NumberField IsDedekindDomain WeierstrassCurve
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Manuscript.RC.DivisionPoints ZInQ.Manuscript.RC.CalibrationLeaf
open ZInQ.Contrib.CloudB3RC53.RankCounts (GUr)
open ZInQ.Contrib.OneProof.Ms7E17 (Kur)

/-! ### Base change -/

/-- **Base change of good reduction from `K` to `K_v`.** PROVED. -/
theorem hasGoodReductionOverCompletion_of_hasGoodReductionAt {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (W : WeierstrassCurve K) (h : HasGoodReductionAt W v) :
    Ms7E17.HasGoodReductionOverCompletion K v W := by
  obtain ⟨C, h1, h2, h3, h4, h6, hΔ⟩ := h
  have hv : ∀ x : K, Valued.v (algebraMap K (v.adicCompletion K) x) = v.valuation K x :=
    fun x => HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v x
  have e : C.map (algebraMap K (v.adicCompletion K)) • W.baseChange (v.adicCompletion K) =
      (C • W).baseChange (v.adicCompletion K) :=
    WeierstrassCurve.map_variableChange W C (algebraMap K (v.adicCompletion K))
  refine ⟨C.map (algebraMap K (v.adicCompletion K)), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [e]
  · exact (hv _).trans_le h1
  · exact (hv _).trans_le h2
  · exact (hv _).trans_le h3
  · exact (hv _).trans_le h4
  · exact (hv _).trans_le h6
  · rw [show ((C • W).baseChange (v.adicCompletion K)).Δ =
        algebraMap K (v.adicCompletion K) (C • W).Δ from WeierstrassCurve.map_Δ _ _]
    exact (hv _).trans hΔ

/-- Good reduction over `K` and over `K_v` agree (base change and E17's descent). PROVED. -/
theorem hasGoodReductionOverCompletion_iff_hasGoodReductionAt {K : Type} [Field K]
    [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (W : WeierstrassCurve K) :
    Ms7E17.HasGoodReductionOverCompletion K v W ↔ HasGoodReductionAt W v :=
  ⟨fun h => Ms7E17.goodReductionDescent_proof K v W h,
    hasGoodReductionOverCompletion_of_hasGoodReductionAt v W⟩

/-! ### Milne ADT I.3.8 over `K_v` -/

open scoped Classical in
/-- **PRINT — Milne, *Arithmetic Duality Theorems*, 2nd ed., Ch. I, Proposition 3.8 (pp. 46–47),
good-reduction clause**, in the print's setting: `K_v` a nonarchimedean local field in the sense of
p. 26 and `A = W_{K_v}` with good reduction over `K_v`; then every continuous crossed homomorphism
`c : Gal(K^un/K_v) → A(K^un)` is a coboundary `σ ↦ σP − P` with `P ∈ A(K^un)`. Here `W` is an
elliptic curve over a number field `K` and `v` a finite place; `A(K^un)` is discrete, so continuity
is local constancy; `Gal(K^un/K_v)` acts through the coordinates. -/
def MilneADT_I_3_8_GoodReduction_Kv : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (W : WeierstrassCurve K) [W.IsElliptic],
    (∃ ord : AddValuation (v.adicCompletion K) (WithTop ℤ), MilneP26 (v.adicCompletion K) ord) →
    Ms7E17.HasGoodReductionOverCompletion K v W →
    ∀ c : GUr K v → ((W.baseChange (v.adicCompletion K)).baseChange (Kur K v)).toAffine.Point,
      IsLocallyConstant c →
      (∀ σ τ, c (σ * τ) =
        c σ + Affine.Point.map (W' := W.baseChange (v.adicCompletion K)) σ.toAlgHom (c τ)) →
      ∃ P, ∀ σ, c σ = Affine.Point.map (W' := W.baseChange (v.adicCompletion K)) σ.toAlgHom P - P

/-- **Adapter (I.3.8)**: E17's printed leaf from the `K_v` form, by L0v and base change. PROVED. -/
theorem milneADT_I_3_8_GoodReduction_printed_of_Kv (h : MilneADT_I_3_8_GoodReduction_Kv) :
    Ms7E17.MilneADT_I_3_8_GoodReduction_printed := by
  intro K _ _ v W _ hW
  obtain ⟨ord, hord, -⟩ := exists_milneP26_Kv K v
  exact h K v W ⟨ord, hord⟩ (hasGoodReductionOverCompletion_of_hasGoodReductionAt v W hW)

/-- **The consumed form (I.3.8)** from the `K_v` leaf. PROVED. -/
theorem milneADT_I_3_8_GoodReduction_of_Kv (h : MilneADT_I_3_8_GoodReduction_Kv) :
    MilneADT_I_3_8_GoodReduction :=
  Ms7E17.milneADT_I_3_8_GoodReduction_of_printed (milneADT_I_3_8_GoodReduction_printed_of_Kv h)

/-! ### Serre–Tate with the residue field of `K_v` -/

/-- **PRINT — Serre–Tate, "Good reduction of abelian varieties", Ann. of Math. 88 (1968),
Theorem 1 (p. 493), the implication from (c) to (a)**, for `ℓ = 2` and `A = W_{K_v}`, `W` an
elliptic curve over a number field `K` and `K_v` its completion at a finite place `v`, with the
print's hypotheses on the residue field `k` of `K_v`: `k` perfect and `ℓ = 2 ≠ char k`; and with
the inertia group `I(v̄)` taken as `Ms7E20.inertiaST K v`: if `I(v̄)` acts trivially on
`A(K̄_v)[2^n]` for every `n`, then `A` has good reduction over `K_v`. -/
def SerreTate1968_Thm1_converse_k : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (W : WeierstrassCurve K) [W.IsElliptic],
    PerfectField (residueFieldKv K v) → ringChar (residueFieldKv K v) ≠ 2 →
    (∀ (n : ℕ) (P : PtAlg (v.adicCompletion K) (W.baseChange (v.adicCompletion K))),
      (2 ^ n) • P = 0 → ∀ ι ∈ Ms7E20.inertiaST K v, ι • P = P) →
    Ms7E17.HasGoodReductionOverCompletion K v W

/-- **Adapter (B4′)**: E20's leaf from the residue-field form. PROVED. -/
theorem serreTate1968_Thm1_converse_ST_of_k (h : SerreTate1968_Thm1_converse_k) :
    Ms7E20.SerreTate1968_Thm1_converse_ST := by
  intro K _ _ v W _ h2 hI
  exact h K v W (perfectField_residueField_Kv K v) ((two_not_mem_iff_ringChar_Kv K v).1 h2) hI

/-- **Adapter (B4′ and L0v, end to end)**: E17's leaf from the residue-field form. PROVED. -/
theorem serreTate1968_Thm1_converse_of_k (h : SerreTate1968_Thm1_converse_k) :
    Ms7E17.SerreTate1968_Thm1_converse := by
  intro K _ _ v W _ h2 hI
  exact h K v W (perfectField_residueField_Kv K v) ((two_not_mem_iff_ringChar_Kv K v).1 h2)
    fun n P hP ι hι => hI n P hP ι (inertiaST_le_ker_L0v K v hι)

/-- The residue-field form and E20's form are equivalent. PROVED. -/
theorem serreTate1968_Thm1_converse_k_iff_ST :
    SerreTate1968_Thm1_converse_k ↔ Ms7E20.SerreTate1968_Thm1_converse_ST := by
  refine ⟨serreTate1968_Thm1_converse_ST_of_k, fun h K _ _ v W _ _ h2 hI => ?_⟩
  exact h K v W ((two_not_mem_iff_ringChar_Kv K v).2 h2) hI

/-- **The consumed form (Serre–Tate)**: good reduction at every `v ∉ S` from `E[2^∞] ⊂ E(K_S)`,
`S` containing the primes above `2`, and the residue-field form of the print. PROVED. -/
theorem hasGoodReductionAt_of_fullTorsion_k (h : SerreTate1968_Thm1_converse_k)
    (K : Type) [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))
    (W : WeierstrassCurve K) [W.IsElliptic]
    (hS2 : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S)
    (hF : ∀ n : ℕ, FullTorsion K S W (2 ^ n)) :
    ∀ v ∉ S, HasGoodReductionAt W v :=
  Ms7E17.hasGoodReductionAt_of_fullTorsion' (serreTate1968_Thm1_converse_of_k h) K S W hS2 hF

/-! ### Satisfiability -/

/-- The hypotheses of the residue-field form are inhabited: `K = ℚ`, `v = (5)`,
`y² = x(x−1)(x+3)`: the residue field of `ℚ_5` is perfect of characteristic `≠ 2`. PROVED. -/
theorem serreTate_k_domain_inhabited :
    ∃ (v : HeightOneSpectrum (𝓞 ℚ)) (W : WeierstrassCurve ℚ), W.IsElliptic ∧
      PerfectField (residueFieldKv ℚ v) ∧ ringChar (residueFieldKv ℚ v) ≠ 2 := by
  obtain ⟨v, W, hW, h2⟩ := Ms7E20.serreTateST_domain_inhabited
  exact ⟨v, W, hW, perfectField_residueField_Kv ℚ v, (two_not_mem_iff_ringChar_Kv ℚ v).1 h2⟩

end ZInQ.Contrib.OneProof.Ms7E24
