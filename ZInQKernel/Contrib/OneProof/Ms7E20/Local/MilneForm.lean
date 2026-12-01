import ZInQKernel.Contrib.OneProof.Ms7E20.Local.FiniteExtension
import ZInQKernel.Contrib.OneProof.Ms7E17.Local.Adapters23
import ZInQKernel.Contrib.OneProof.Ms7E17.Local.Adapters28
import ZInQKernel.Contrib.OneProof.Ms7E17.Local.Satisfiability

/-!
# Milne ADT I.2.1, I.2.3, I.2.8 over nonarchimedean local fields, and L0/R adapters (E20)

E17 states the three printed local theorems of Milne, *Arithmetic Duality Theorems*, 2nd ed.,
Ch. I, §2 for a finite extension `F` of `ℚ_p`, with `R` read as the integral closure of `ℤ_p` in
`F`. Milne states them for a nonarchimedean local field `K` (p. 26: complete for a discrete
valuation, with finite residue field), with `R` its valuation ring. This file states the three
theorems in that form (`IsMilneLocalField`; characteristic zero, the case in which the condition
that the order be prime to `char(K)` is automatic), and derives E17's forms from them with the
two steps proved in
`FiniteExtension.lean`:

* **L0**: a finite extension of `ℚ_p`, with the extension of `|·|_p`, is such a field
  (`isMilneLocalField_spectral`);
* **R**: its valuation ring is the integral closure of `ℤ_p` (`normValuationRing_equiv`).

Adapters: `milneADT_I_2_1_printed_of_localField`, `milneADT_I_2_3_printed_of_localField`,
`milneADT_I_2_8_printed_of_localField`, and their compositions with E17's adapters to the consumed
rows (`milneADT_I_2_3_trivial_of_localField`,
`milneLocalDimensionTwo_residualBounds_of_localField`,
`milneLocalDimensionTwo_calibrationShape_of_localField`, `milneADT_I_2_8_of_localField`).

Satisfiability: the hypotheses are inhabited (`isMilneLocalField_spectral` at `F = ℚ_p`), and
the three statements give the known counts `(2, 6, 2)` for `𝔽₂²` over `ℚ₂`
(`local_counts_Q2_of_localField`).

Kinds: `IsMilneLocalField`, `normValuationRing`: definitions. The three `…_localField`
statements: printed statements (Milne ADT I, Theorem 2.1 p. 27, Corollary 2.3 p. 28,
Theorem 2.8 p. 31). Everything else: PROVED. Standard axioms.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E20

open CategoryTheory ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.Limits
open ZInQ.Contrib.OneProof.Ms7E17 (Hz CDual PDual padicIntegers MilneADT_I_2_1_printed
  MilneADT_I_2_3_printed MilneADT_I_2_8_printed)

/-- A finite extension of `ℚ_p` is algebraic over `ℚ_p`. -/
theorem isAlgebraic_padicExt (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra ℚ_[p] F]
    [FiniteDimensional ℚ_[p] F] : Algebra.IsAlgebraic ℚ_[p] F :=
  Algebra.IsAlgebraic.of_finite ℚ_[p] F

attribute [local instance] isAlgebraic_padicExt

/-! ### Milne's nonarchimedean local fields -/

/-- The valuation ring `{x | ‖x‖ ≤ 1}` of a field with an ultrametric absolute value. -/
abbrev normValuationRing (K : Type) [NormedField K] [IsUltrametricDist K] : ValuationSubring K :=
  (NormedField.valuation (K := K)).valuationSubring

/-- **A nonarchimedean local field** (Milne ADT, p. 26): `K` is complete for its absolute value,
whose valuation ring is a discrete valuation ring with finite residue field. -/
def IsMilneLocalField (K : Type) [NormedField K] [IsUltrametricDist K] : Prop :=
  CompleteSpace K ∧ IsDiscreteValuationRing (normValuationRing K) ∧
    Finite (IsLocalRing.ResidueField (normValuationRing K))

/-- **PRINT — Milne ADT, Ch. I, Theorem 2.1 (p. 27)**, cohomology clause, for a nonarchimedean
local field `K` of characteristic zero and a finite discrete `G_K`-module `M`: `H^r(G_K, M)` is
finite for all `r`. -/
def MilneADT_I_2_1_localField : Prop :=
  ∀ (K : Type) [NormedField K] [IsUltrametricDist K] [CharZero K], IsMilneLocalField K →
    ∀ (M : Type) [AddCommGroup M] [DistribMulAction (Field.absoluteGaloisGroup K) M]
      [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul (Field.absoluteGaloisGroup K) M]
      [Finite M], ∀ r : ℕ, Finite (contCohomology ℤ (Field.absoluteGaloisGroup K) M r)

/-- **PRINT — Milne ADT, Ch. I, Corollary 2.3 (p. 28)**, for a nonarchimedean local field `K`
of characteristic zero and a finite discrete `G_K`-module `M`, with `M^D = Hom(M, K^{s×})`,
`A^* = Hom(A, ℚ/ℤ)` and `H^r = 0` for `r < 0`: `H^r(G, M^D) ≅ H^{2−r}(G, M)^*` for `r ≥ 1` and
`H^0(G, M^D) ≅ H^2(G, M)^*` (the groups are isomorphic; the map is not named). -/
def MilneADT_I_2_3_localField : Prop :=
  ∀ (K : Type) [NormedField K] [IsUltrametricDist K] [CharZero K], IsMilneLocalField K →
    ∀ (M : Type) [AddCommGroup M] [DistribMulAction (Field.absoluteGaloisGroup K) M]
      [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul (Field.absoluteGaloisGroup K) M]
      [Finite M],
      letI := CDual.continuousSMul (F := K) (M := M)
      (∀ r : ℕ, 1 ≤ r → Nonempty (Hz K (CDual K M) (r : ℤ) ≃+ PDual (Hz K M (2 - (r : ℤ))))) ∧
        Nonempty (Hz K (CDual K M) 0 ≃+ PDual (Hz K M 2))

/-- **PRINT — Milne ADT, Ch. I, Theorem 2.8 (p. 31)**, for a nonarchimedean local field `K` of
characteristic zero with valuation ring `R` and a finite discrete `G_K`-module `M` of order `m`:
`[H⁰(G, M)][H²(G, M)]/[H¹(G, M)] = (R : mR)^{-1}`. -/
def MilneADT_I_2_8_localField : Prop :=
  ∀ (K : Type) [NormedField K] [IsUltrametricDist K] [CharZero K], IsMilneLocalField K →
    ∀ (M : Type) [AddCommGroup M] [DistribMulAction (Field.absoluteGaloisGroup K) M]
      [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul (Field.absoluteGaloisGroup K) M]
      [Finite M],
      ((Nat.card (contCohomology ℤ (Field.absoluteGaloisGroup K) M 0) : ℚ) *
          Nat.card (contCohomology ℤ (Field.absoluteGaloisGroup K) M 2)) /
          Nat.card (contCohomology ℤ (Field.absoluteGaloisGroup K) M 1) =
        ((Nat.card (normValuationRing K ⧸
          Ideal.span {((Nat.card M : ℕ) : normValuationRing K)}) : ℚ))⁻¹

/-! ### L0 and R in this language -/

section Finite

variable (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F]

theorem isUltrametricDist_spectral :
    letI := spectralNorm.normedField ℚ_[p] F
    IsUltrametricDist F :=
  letI := spectralNorm.normedField ℚ_[p] F
  IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
    (isNonarchimedean_spectralNorm (K := ℚ_[p]) (L := F))

/-- The valuation ring of the absolute value of `F` is `milneValuationRing`. -/
theorem normValuationRing_eq :
    letI := spectralNorm.normedField ℚ_[p] F
    haveI := isUltrametricDist_spectral p F
    normValuationRing F = milneValuationRing p F := by
  let _i : NormedField F := spectralNorm.normedField ℚ_[p] F
  have := isUltrametricDist_spectral p F
  ext x
  rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply, mem_milneValuationRing,
    ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]
  rfl

/-- **L0**: a finite extension of `ℚ_p` is a nonarchimedean local field. -/
theorem isMilneLocalField_spectral :
    letI := spectralNorm.normedField ℚ_[p] F
    haveI := isUltrametricDist_spectral p F
    IsMilneLocalField F := by
  let _i : NormedField F := spectralNorm.normedField ℚ_[p] F
  have := isUltrametricDist_spectral p F
  obtain ⟨hc, hd, -, hf⟩ := milneLocalField p F
  have e := normValuationRing_eq p F
  have tD : ∀ A B : ValuationSubring F, A = B → IsDiscreteValuationRing A →
      IsDiscreteValuationRing B := by
    rintro A B rfl h
    exact h
  have tR : ∀ A B : ValuationSubring F, A = B → Finite (IsLocalRing.ResidueField A) →
      Finite (IsLocalRing.ResidueField B) := by
    rintro A B rfl h
    exact h
  exact ⟨hc, tD _ _ e.symm hd, tR _ _ e.symm hf⟩

attribute [local instance] zpAlgebra

/-- **R**: the valuation ring of `F` is ring-isomorphic to E17's `padicIntegers p F` (the
integral closure of `ℤ_p` in `F`), by the identity of `F`. -/
def normValuationRing_equiv :
    letI := spectralNorm.normedField ℚ_[p] F
    haveI := isUltrametricDist_spectral p F
    normValuationRing F ≃+* padicIntegers p F :=
  letI := spectralNorm.normedField ℚ_[p] F
  haveI := isUltrametricDist_spectral p F
  RingEquiv.subringCongr (s := (normValuationRing F).toSubring)
    (t := (integralClosure ℤ_[p] F).toSubring) (by
    rw [normValuationRing_eq p F]
    exact milneValuationRing_eq_integralClosure p F)

end Finite

/-! ### Adapters -/

/-- **Adapter (row I_2_1)**: E17's leaf from Milne's Theorem I.2.1 and L0. -/
theorem milneADT_I_2_1_printed_of_localField (h : MilneADT_I_2_1_localField) :
    MilneADT_I_2_1_printed := by
  intro p _ F _ _ _ M _ _ _ _ _ _ r
  let _i : NormedField F := spectralNorm.normedField ℚ_[p] F
  have := isUltrametricDist_spectral p F
  have := Ms7E17.charZero_of_padicAlgebra p F
  exact h F (isMilneLocalField_spectral p F) M r

/-- **Adapter (row I_2_3)**: E17's leaf from Milne's Corollary I.2.3 and L0. -/
theorem milneADT_I_2_3_printed_of_localField (h : MilneADT_I_2_3_localField) :
    MilneADT_I_2_3_printed := by
  intro p _ F _ _ _ M _ _ _ _ _ _
  let _i : NormedField F := spectralNorm.normedField ℚ_[p] F
  have := isUltrametricDist_spectral p F
  have := Ms7E17.charZero_of_padicAlgebra p F
  exact h F (isMilneLocalField_spectral p F) M

/-- **Adapter (row I_2_8)**: E17's leaf from Milne's Theorem I.2.8, L0 and R. -/
theorem milneADT_I_2_8_printed_of_localField (h : MilneADT_I_2_8_localField) :
    MilneADT_I_2_8_printed := by
  intro p _ F _ _ _ M _ _ _ _ _ _
  let _i : NormedField F := spectralNorm.normedField ℚ_[p] F
  have := isUltrametricDist_spectral p F
  have := Ms7E17.charZero_of_padicAlgebra p F
  rw [h F (isMilneLocalField_spectral p F) M]
  congr 2
  refine Nat.card_congr (Ideal.quotientEquiv _ _ (normValuationRing_equiv p F) ?_).toEquiv
  rw [Ideal.map_span, Set.image_singleton, map_natCast]

/-! ### Composition with E17's adapters (the consumed rows) -/

theorem milneADT_I_2_3_trivial_of_localField (h : MilneADT_I_2_3_localField) :
    ZInQ.Manuscript.RC.Limits.MilneADT_I_2_3_trivial :=
  Ms7E17.milneADT_I_2_3_trivial_of_printed (milneADT_I_2_3_printed_of_localField h)

theorem milneLocalDimensionTwo_residualBounds_of_localField (h : MilneADT_I_2_3_localField) :
    ZInQ.Contrib.RC53Assist.ResidualBounds.MilneLocalDimensionTwo :=
  Ms7E17.milneLocalDimensionTwo_residualBounds_of_printed (milneADT_I_2_3_printed_of_localField h)

theorem milneLocalDimensionTwo_calibrationShape_of_localField (h : MilneADT_I_2_3_localField) :
    ZInQ.Contrib.RC53Assist.CalibrationShape.MilneLocalDimensionTwo :=
  Ms7E17.milneLocalDimensionTwo_calibrationShape_of_printed
    (milneADT_I_2_3_printed_of_localField h)

theorem milneADT_I_2_8_of_localField (h21 : MilneADT_I_2_1_localField)
    (h23 : MilneADT_I_2_3_localField) (h28 : MilneADT_I_2_8_localField) :
    ZInQ.Manuscript.RC.Limits.MilneADT_I_2_8 :=
  Ms7E17.milneADT_I_2_8_of_printed (milneADT_I_2_1_printed_of_localField h21)
    (milneADT_I_2_3_printed_of_localField h23) (milneADT_I_2_8_printed_of_localField h28)

/-! ### Satisfiability -/

/-- The hypotheses are inhabited: `ℚ_p` (with `|·|_p`, the spectral norm over itself) is a
nonarchimedean local field. -/
theorem isMilneLocalField_Qp (p : ℕ) [Fact p.Prime] :
    letI := spectralNorm.normedField ℚ_[p] ℚ_[p]
    haveI := isUltrametricDist_spectral p ℚ_[p]
    IsMilneLocalField ℚ_[p] :=
  isMilneLocalField_spectral p ℚ_[p]

/-- The three statements give the known dimensions `(h⁰, h¹, h²)(ℚ₂, 𝔽₂²) = (2, 6, 2)`. -/
theorem local_counts_Q2_of_localField (h21 : MilneADT_I_2_1_localField)
    (h23 : MilneADT_I_2_3_localField) (h28 : MilneADT_I_2_8_localField) :
    let W := trivialGaloisRep ℚ_[2] (Fin 2 → ZMod 2)
    Module.finrank (ZMod 2) (continuousCohomology 0 W) = 2 ∧
      Module.finrank (ZMod 2) (continuousCohomology 1 W) = 6 ∧
      Module.finrank (ZMod 2) (continuousCohomology 2 W) = 2 :=
  Ms7E17.local_counts_Q2_of_printed (milneADT_I_2_1_printed_of_localField h21)
    (milneADT_I_2_3_printed_of_localField h23) (milneADT_I_2_8_printed_of_localField h28)

end ZInQ.Contrib.OneProof.Ms7E20
