import ZInQKernel.Contrib.OneProof.RC.EvenJoin.PlacedSeed
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_EvenJoin_ActualInventory

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.EvenJoin.PlacedSeed` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.EvenBudget.SourceAtPlaceNC.instField

noncomputable section
set_option maxHeartbeats 1300000
namespace ZInQ.Manuscript.RC.EvenJoin

open AddressGenuine AuxInputs BlocksPerU EvenBudget EvenExpansion HeckeRing.GL2
open IsDedekindDomain NumberField ModularForm ThetaCoeff UpperHalfPlane Wiring
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Odd
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
open scoped AdicCompletionExtension MatrixGroups
variable {ℓ : ℕ} {W : WData ℓ} {L : CentralNormalizationNC (Ecurve ℓ)}
variable {τ : SqClass (conductor W.S)} {P : EvenSourceNC W L τ}
variable {hS : SupportSpec W} {i : Fin 2} {U : Finset ℕ}
variable (hU : ∀ p ∈ U, (evenTypes W.S hS.1).Good p)
theorem evenBlockLevel_dvdNC (b : EvenBlock U) : evenBlockLevelNC P b ∣ movingLevelNC P U := by
  cases b with
  | none => exact dvd_rfl
  | some j => exact unaryLevel_dvdNC P U j

include hU in
theorem movingLevel_neNC : movingLevelNC P U ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (mul_ne_zero (even_level_ne_zeroNC P) (conductor_pos hS.1).ne'))
    (Finset.prod_ne_zero_iff.mpr fun p hp => (hU p hp).1.ne_zero)

include hU in
theorem movingLevel_test_coprimeNC :
    ∀ q, Test (evenTypes W.S hS.1) U q → q.Coprime (movingLevelNC P U) := by
  intro q hq
  refine (Nat.Prime.coprime_iff_not_dvd hq.1.1).mpr ?_
  intro hd
  rcases hq.1.1.dvd_mul.mp hd with hd | hd
  · exact (Nat.Prime.coprime_iff_not_dvd hq.1.1).mp hq.1.2
      ((conductor_support hS.1 hS.2.1 hq.1.1).mpr ((evenMaskedNC P hS).2.1 q hq.1.1 hd))
  · obtain ⟨p, hp, hpq⟩ := (hq.1.1.prime.dvd_finsetProd_iff id).mp hd
    exact hq.2 ((Nat.prime_dvd_prime_iff_eq hq.1.1 (hU p hp).1).mp hpq |>.symm ▸ hp)

section Series

variable {K : Type} [Field K]
theorem blockSeriesAt_mapNC (κ : K →+* ℂ) (phase a : ℕ → K)
    (hη : ∀ n, κ (phase n) = P.phaseData.η n) (ha : ∀ n, κ (a n) = P.sievedCoeff n)
    (b : EvenBlock U) (n : ℕ) :
    κ (blockSeriesAt phase a (evenTypes W.S hS.1).Good i b n) = evenBlockSeriesNC P hS i b n := by
  cases b with
  | none =>
    simp only [blockSeriesAt, evenBlockSeriesNC, timesTheta_map_ringHom,
      TL_map_scaled κ phase a P.sievedCoeff 1 (fun j => (ha j).trans (one_mul _).symm),
      one_mul, show κ ∘ phase = _ from funext hη]
  | some j =>
    simp only [blockSeriesAt, evenBlockSeriesNC, timesTheta_map_ringHom, unaryCoeff_map_ringHom,
      show κ ∘ phase = _ from funext hη]

end Series

variable {F : IntermediateField ℚ ℂ} [NumberField F]
variable {v : HeightOneSpectrum (𝓞 F)}
variable {A : ∀ b : EvenBlock U, CuspBlockExpansion (evenBlockLevelNC P b)
  (evenBlockSeriesNC P hS i b)}
variable [NeZero (movingLevelNC P U)]
variable (D : PlacedCuspLists A (evenBlockLevel_dvdNC (P := P)) v)
variable (hLi : OldNewIndependenceWeightTwo)
abbrev PlacedCuspLists.fieldMapNC :
    FixedField v →+* FixedField D.w :=
  letI : Algebra F D.E := (IntermediateField.inclusion D.includes).toAlgebra
  letI := D.liesOver
  v.adicCompletionExtension F D.E D.w

abbrev PlacedCuspLists.ringMapNC : FixedRing v →+* FixedRing D.w :=
  letI : Algebra F D.E := (IntermediateField.inclusion D.includes).toAlgebra
  letI := D.liesOver
  v.adicCompletionIntegersExtension F D.E D.w

theorem PlacedCuspLists.fieldMap_complexNC (x : F) :
    D.κ (D.fieldMapNC (FinitePlace.embedding v x)) = (x : ℂ) := by
  letI : Algebra F D.E := (IntermediateField.inclusion D.includes).toAlgebra
  letI := D.liesOver
  exact constituentComplexEmbedding_fixed D.w v x

theorem PlacedCuspLists.fieldMap_sourceNC
    (C₀ : SourceAtPlaceNC P (FixedRing v) (FixedField v)) (j : C₀.K₀ →+* F)
    (hK : (FinitePlace.embedding v).comp j = C₀.eK) (hC : F.subtype.comp j = C₀.eC) :
    D.κ.comp (D.fieldMapNC.comp C₀.eK) = C₀.eC := by
  apply RingHom.ext
  intro x
  change D.κ (D.fieldMapNC (C₀.eK x)) = C₀.eC x
  rw [← DFunLike.congr_fun hK x, ← DFunLike.congr_fun hC x]
  exact D.fieldMap_complexNC (j x)

abbrev PlacedCuspLists.evenBasisNC :=
  (D.inventory (evenTypes W.S hS.1) hLi).toBasis (movingLevel_test_coprimeNC (P := P) (hS := hS) hU)

variable {phase a : ℕ → FixedField D.w}
variable (hη : ∀ n, D.κ (phase n) = P.phaseData.η n)
variable (ha : ∀ n, D.κ (a n) = P.sievedCoeff n)
include hη ha in
theorem exists_placed_block_vectorsNC :
    ∃ z : EvenBlock U → ↥(distinctCuspColumns A (evenBlockLevel_dvdNC (P := P))) → FixedField D.w,
      (∀ b n, (D.evenBasisNC hU hLi).eval n (z b) =
        blockSeriesAt phase a (evenTypes W.S hS.1).Good i b n) ∧
      ∀ b x, z b x ≠ 0 →
        (D.inventory (evenTypes W.S hS.1) hLi).level x ∣ evenBlockLevelNC P b ∧
        (D.evenBasisNC hU hLi).χ x = D.blockChar b := by
  have hex (b : EvenBlock U) := coordinates_of_block_span
    (D.inventory (evenTypes W.S hS.1) hLi) (movingLevel_test_coprimeNC (P := P) (hS := hS) hU) D.κ
    (evenBlockLevelNC P b) (D.blockChar b) (blockSeriesAt phase a (evenTypes W.S hS.1).Good i b)
    (by simpa only [blockSeriesAt_mapNC (hS := hS) (i := i) D.κ phase a hη ha b] using
      D.block_span (evenTypes W.S hS.1) hLi b)
  choose z hval hs using hex
  exact ⟨z, hval, hs⟩

/-- The divided vector built from the individually supported blocks. -/
def placedEvenVectorNC (z : EvenBlock U →
    ↥(distinctCuspColumns A (evenBlockLevel_dvdNC (P := P))) → FixedField D.w)
    (phase a : ℕ → FixedField D.w) :
    ↥(distinctCuspColumns A (evenBlockLevel_dvdNC (P := P))) → FixedField D.w := by
  classical
  exact (2 : FixedField D.w) ^ (-(P.δ + U.card + 1)) •
    (z none - ∑ j ∈ subscripts U, TL phase U.toList a j •
      (if hj : j ∈ subscripts U then z (some ⟨j, hj⟩) else 0))

include hη ha in
/-- The even vector is the same scalar combination as the actual joined
form. This is an identity on the very basis used for Hecke and diamonds. -/
theorem placed_evenVector_evalNC
    (hodd : P.phaseData.η (-1 : ZMod P.phaseData.N) * (-1 : ℂ) ^ i.val = -1)
    (z : EvenBlock U → ↥(distinctCuspColumns A (evenBlockLevel_dvdNC (P := P))) → FixedField D.w)
    (hz : ∀ b n, (D.evenBasisNC hU hLi).eval n (z b) =
      blockSeriesAt phase a (evenTypes W.S hS.1).Good i b n)
    (n : ℕ) :
    D.κ ((D.evenBasisNC hU hLi).eval n (placedEvenVectorNC (D := D) z phase a)) =
      (qExpansion 1 (joinedFormNC hS i U hU hodd)).coeff n := by
  classical
  let uz (j : ℕ) := if hj : j ∈ subscripts U then z (some ⟨j, hj⟩) else 0
  change D.κ ((D.evenBasisNC hU hLi).eval n
    ((2 : FixedField D.w) ^ (-(P.δ + U.card + 1)) •
      (z none - ∑ j ∈ subscripts U, TL phase U.toList a j • uz j))) = _
  rw [evenVector_eval _ (evenTypes W.S hS.1).Good phase a P.δ i U (z none) uz (hz none)
    (fun j hj k => by simpa only [uz, dite_eq_left hj, blockSeriesAt] using hz (some ⟨j, hj⟩) k) n,
    joinedForm_coeffNC, timesTheta_map_ringHom]
  congr 1
  funext k
  simp only [halfDivided, map_mul, map_zpow₀, map_ofNat,
    map_rawNumerator_scaled D.κ hη (fun k => (ha k).trans (one_mul _).symm), one_mul]

section FixedSource

variable (C₀ : SourceAtPlaceNC P (FixedRing v) (FixedField v))
variable (hκ : D.κ.comp (D.fieldMapNC.comp C₀.eK) = C₀.eC)
abbrev PlacedCuspLists.phaseAtNC : ℕ → FixedField D.w := D.fieldMapNC ∘ C₀.eK ∘ C₀.η₀

abbrev PlacedCuspLists.rawSourceNC : ℕ → FixedField D.w := D.fieldMapNC ∘ C₀.eK ∘ C₀.c

include hκ in
theorem PlacedCuspLists.phase_complexNC (n : ℕ) :
    D.κ (D.phaseAtNC C₀ n) = P.phaseData.η n :=
  (DFunLike.congr_fun hκ (C₀.η₀ n)).trans (C₀.complex_eta n)

include hκ in
theorem PlacedCuspLists.rawSource_complexNC (n : ℕ) :
    D.κ (D.rawSourceNC C₀ n) = P.sievedCoeff n :=
  (DFunLike.congr_fun hκ (C₀.c n)).trans (C₀.complex_coeff n)

def PlacedCuspLists.vectorsNC :=
  (exists_placed_block_vectorsNC hU D hLi (D.phase_complexNC C₀ hκ) (D.rawSource_complexNC C₀ hκ)).choose

theorem PlacedCuspLists.vectors_specNC :
    (∀ b n, (D.evenBasisNC hU hLi).eval n (D.vectorsNC hU hLi C₀ hκ b) =
      blockSeriesAt (D.phaseAtNC C₀) (D.rawSourceNC C₀) (evenTypes W.S hS.1).Good i b n) ∧
    ∀ b x, D.vectorsNC hU hLi C₀ hκ b x ≠ 0 →
      (D.inventory (evenTypes W.S hS.1) hLi).level x ∣ evenBlockLevelNC P b ∧
      (D.evenBasisNC hU hLi).χ x = D.blockChar b :=
  (exists_placed_block_vectorsNC hU D hLi (D.phase_complexNC C₀ hκ) (D.rawSource_complexNC C₀ hκ)).choose_spec

def PlacedCuspLists.seedNC :=
  placedEvenVectorNC (D := D) (D.vectorsNC hU hLi C₀ hκ) (D.phaseAtNC C₀) (D.rawSourceNC C₀)

theorem PlacedCuspLists.seed_complexNC
    (hodd : P.phaseData.η (-1 : ZMod P.phaseData.N) * (-1 : ℂ) ^ i.val = -1) (n : ℕ) :
    D.κ ((D.evenBasisNC hU hLi).eval n (D.seedNC hU hLi C₀ hκ)) =
      (qExpansion 1 (joinedFormNC hS i U hU hodd)).coeff n :=
  placed_evenVector_evalNC hU D hLi (D.phase_complexNC C₀ hκ) (D.rawSource_complexNC C₀ hκ)
    hodd _ (D.vectors_specNC hU hLi C₀ hκ).1 n

theorem PlacedCuspLists.ringMap_agreesNC (x : FixedRing v) :
    algebraMap (FixedRing D.w) (FixedField D.w) (D.ringMapNC x) =
      D.fieldMapNC (algebraMap (FixedRing v) (FixedField v) x) := by
  letI : Algebra F D.E := (IntermediateField.inclusion D.includes).toAlgebra
  letI := D.liesOver
  rfl

theorem PlacedCuspLists.seed_integralNC
    (hodd : P.phaseData.η (-1 : ZMod P.phaseData.N) * (-1 : ℂ) ^ i.val = -1) (n : ℕ) :
    (D.evenBasisNC hU hLi).eval n (D.seedNC hU hLi C₀ hκ) =
      algebraMap (FixedRing D.w) (FixedField D.w)
        (D.ringMapNC (timesTheta (fixedHNC (hS := hS) C₀ i U hU) n)) := by
  apply D.κ.injective
  rw [D.seed_complexNC hU hLi C₀ hκ hodd, D.ringMap_agreesNC, joinedForm_coeffNC]
  have h₀ := commonCoeff_placeNC C₀ hS Subtype.val_injective i U.toList
    U.nodup_toList (fun p hp => hU p (Finset.mem_toList.mp hp)) n
  change _ = D.κ (D.fieldMapNC (algebraMap (FixedRing v) (FixedField v)
    (timesTheta (dividedCoeff (source_at_placeNC C₀ hS Subtype.val_injective) i U.toList
      U.nodup_toList (fun p hp => hU p (Finset.mem_toList.mp hp))) n)))
  rw [h₀, ← RingHom.comp_apply D.fieldMapNC C₀.eK, ← RingHom.comp_apply D.κ, hκ,
    commonCoeff_complexNC C₀ hS i U.toList n]

end FixedSource

end ZInQ.Manuscript.RC.EvenJoin
