import ZInQKernel.Contrib.OneProof.MsEvenModel.Model

/-!
# The even constituent model: theta multiplication and the undivided form `B_U`

Manuscript `diophantine_zq.tex`, App F (tex 9618–9632, 9647–9660). Linearity of the
multiplication by `θ = 1 + 2 ∑ q^{m²}` on coefficient sequences (PROVED), the undivided form
`B_U = 2^{-|U|} T_U a` of the even transported source (depth zero), the scalar character
`φ_J = η χ₋₄^i (−J/·)` of the unary series `Θ_J` (tex 9624), and the identity (O.11)
`2 H_U = B_U − ∑_J B_U[J] Θ_J` read from the tree's divided form (`two_evenHOf`, PROVED).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.EvenDensity.MsEvenModel

open ZInQ.Manuscript AddressGenuine EvenReading EvenPlace KSplit KSplitSeed Wiring O12
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Odd TraceLimits
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
open ZInQ.Manuscript.RC
open NumberField

section TimesTheta

variable {R R' : Type} [CommRing R] [CommRing R']

theorem timesTheta_map (φ : R →+* R') (f : ℕ → R) (n : ℕ) :
    φ (ThetaCoeff.timesTheta f n) = ThetaCoeff.timesTheta (fun k => φ (f k)) n := by
  simp [ThetaCoeff.timesTheta, map_sum, map_ofNat]

theorem timesTheta_add (f g : ℕ → R) (n : ℕ) :
    ThetaCoeff.timesTheta (fun k => f k + g k) n =
      ThetaCoeff.timesTheta f n + ThetaCoeff.timesTheta g n := by
  simp only [ThetaCoeff.timesTheta, Finset.sum_add_distrib]
  ring

theorem timesTheta_sub (f g : ℕ → R) (n : ℕ) :
    ThetaCoeff.timesTheta (fun k => f k - g k) n =
      ThetaCoeff.timesTheta f n - ThetaCoeff.timesTheta g n := by
  simp only [ThetaCoeff.timesTheta, Finset.sum_sub_distrib]
  ring

theorem timesTheta_smul (c : R) (f : ℕ → R) (n : ℕ) :
    ThetaCoeff.timesTheta (fun k => c * f k) n = c * ThetaCoeff.timesTheta f n := by
  simp only [ThetaCoeff.timesTheta, ← Finset.mul_sum]
  ring

theorem timesTheta_sum {ι : Type*} (s : Finset ι) (F : ι → ℕ → R) (n : ℕ) :
    ThetaCoeff.timesTheta (fun k => ∑ j ∈ s, F j k) n =
      ∑ j ∈ s, ThetaCoeff.timesTheta (F j) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ThetaCoeff.timesTheta]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [timesTheta_add (F a) (fun k => ∑ j ∈ s, F j k), ih]

theorem timesTheta_mem (A : Subring R) {f : ℕ → R} (hf : ∀ k, f k ∈ A) (n : ℕ) :
    ThetaCoeff.timesTheta f n ∈ A := by
  unfold ThetaCoeff.timesTheta
  exact A.add_mem (hf n) (A.mul_mem (natCast_mem A 2) (A.sum_mem fun k _ => hf _))

/-- The operator expansion `T_J` commutes with ring maps (PROVED). -/
theorem TL_map (φ : R →+* R') (η a : ℕ → R) (J : List ℕ) (n : ℕ) :
    φ (TL η J a n) = TL (fun k => φ (η k)) J (fun k => φ (a k)) n := by
  induction J generalizing n with
  | nil => simp [TL]
  | cons p J ih =>
    simp only [TL, Odd.Top]
    rw [map_sub, map_mul, ih]
    congr 2
    unfold divCoeff
    split_ifs
    · exact ih _
    · simp

/-- The unary series commute with ring maps (PROVED). -/
theorem unaryCoeff_map (φ : R →+* R') (good : ℕ → Prop) (η : ℕ → R) (i : Fin 2) (j n : ℕ) :
    φ (EvenBudget.unaryCoeff good η i j n) =
      EvenBudget.unaryCoeff good (fun k => φ (η k)) i j n := by
  unfold EvenBudget.unaryCoeff
  split_ifs <;> simp

theorem unaryCoeff_mem (A : Subring R) (good : ℕ → Prop) {η : ℕ → R} (hη : ∀ k, η k ∈ A)
    (i : Fin 2) (j n : ℕ) : EvenBudget.unaryCoeff good η i j n ∈ A := by
  unfold EvenBudget.unaryCoeff
  split_ifs
  · exact A.mul_mem (hη _) (intCast_mem A _)
  · exact A.zero_mem

end TimesTheta

section Source

variable {ℓ : ℕ} {W : WData ℓ} {L : CentralNormalization (Ecurve ℓ)}
variable {hk : W.kfin < 0} {S : Finset ℕ}
variable {F : IntermediateField ℚ ℂ} [NumberField F]
variable (D : LabelData W) (G : GenuineEvenSource L hk S) (V : Place F)
  (H : PhaseScalarsAt G.P V) (hS : D.m₂.primeFactors = S)
  (hlow : ∀ n, S0Filter S 1 n → G.r n ≠ 0 → (omegaN n : ℤ) ≤ padicValRat 2 (G.r n))

/-- **The undivided form `B_U`** of the even transported source (depth zero), in a field
receiving the coefficient ring: `B_U[n] = 2^{-|U|} (T_U a)[n]` (tex 9606–9613, 9630). -/
def BU {O K : Type} [CommRing O] [Field K] [Algebra O K] (ι : V.complexIntegers →+* O)
    (U : Finset ℕ) (n : ℕ) : K :=
  (2 : K) ^ (-(U.card : ℤ)) * algebraMap O K
    (TL (fun n => ι (etaLift G H n)) U.toList (fun n => ι (transportedLift D G H hS hlow n)) n)

/-- **The scalar character of the unary series `Θ_J`** at `r` (tex 9624):
`η(r) χ₋₄(r)^i (−J/r)`, carried to the coefficient ring by `ι`. -/
def phiJ {O : Type} [CommRing O] (ι : V.complexIntegers →+* O) (i : Fin 2) (J r : ℕ) : O :=
  ι (etaLift G H r) * ((jacobiSym (-1) r : ℤ) : O) ^ (i : ℕ) * ((jacobiSym (-(J : ℤ)) r : ℤ) : O)

/-- **(O.11) in a field** (PROVED from the tree's divided form `dividedCoeff_spec`):
`2 H_U[n] = B_U[n] − ∑_{J} B_U[J] Θ_J[n]` at a good set `U`. -/
theorem two_evenHOf {O K : Type} [CommRing O] [Field K] [CharZero K] [Algebra O K]
    (ι : V.complexIntegers →+* O) (i : Fin 2) {U : Finset ℕ} (hU : ∀ p ∈ U, D.T₂.Good p)
    (n : ℕ) :
    2 * algebraMap O K (evenHOf (mappedHyp D G V H hS hlow ι) i U n) =
      BU D G V H hS hlow (K := K) ι U n - ∑ J ∈ ThetaCoeff.subscripts U,
        BU D G V H hS hlow (K := K) ι U J *
          algebraMap O K (EvenBudget.unaryCoeff D.T₂.Good (fun n => ι (etaLift G H n)) i J n) := by
  classical
  unfold evenHOf
  rw [dif_pos hU, EvenBudget.dividedCoeff_spec]
  unfold EvenBudget.rawNumerator BU
  rw [Finset.toList_toFinset, Finset.length_toList, map_sub, map_sum]
  simp only [map_mul]
  have h2 : (2 : K) * (2 : K) ^ (-((0 : ℤ) + (U.card : ℤ) + 1)) = (2 : K) ^ (-(U.card : ℤ)) := by
    rw [zero_add, neg_add, zpow_add₀ (two_ne_zero), zpow_neg_one]
    field_simp
  rw [← mul_assoc, h2, mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun J _ => by ring

end Source

end ZInQ.Manuscript.RC.EvenDensity.MsEvenModel
