import ZInQKernel.Contrib.OneProof.RC.EvenBudget.Realization
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_EvenBudget_Place

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.EvenBudget.Realization` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.EvenBudget.SourceAtPlaceNC.instField

noncomputable section
namespace ZInQ.Manuscript.RC.EvenBudget

open AddressGenuine AuxInputs Wiring Symbols O12
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Odd
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
variable {ℓ : ℕ} {W : WData ℓ} {L : CentralNormalizationNC (Ecurve ℓ)}
variable {τ : SqClass (conductor W.S)} {P : EvenSourceNC W L τ}
variable (hS : SupportSpec W) {B : ℕ}
variable [NeZero (conductor W.S)]
abbrev ModelNC (P : EvenSourceNC W L τ) (hS : SupportSpec W) (B : ℕ) :=
  GaloisConstituentModel (evenTypes W.S hS.1) P.reading
    (fun p => (Ecurve ℓ).LFunction p) B (typChar (conductor W.S))

variable {X : ModelNC P hS B} [CharZero X.K] (A : FourierData X)
variable (C : SourceAtPlaceNC P X.O X.K)
def evenHNC (i : Fin 2) (U : Finset ℕ) (n : ℕ) : X.O := by
  classical
  exact if hU : ∀ p ∈ U, (evenTypes W.S hS.1).Good p then
    dividedCoeff (source_at_placeNC C hS A.integral_inclusion) i U.toList
      U.nodup_toList (fun p hp => hU p (Finset.mem_toList.mp hp)) n
  else 0

theorem evenH_offNC (i : Fin 2) {U : Finset ℕ}
    (hU : ∀ p ∈ U, (evenTypes W.S hS.1).Good p)
    (J : List ℕ) (hJ : J.Nodup) (he : J.toFinset = U) {n : ℕ}
    (hn : ¬ oddPart n ⊆ U) :
    algebraMap X.O X.K (evenHNC hS A C i U n) =
      scale X.K (P.δ + C.k) U * algebraMap X.O X.K (TL C.η J C.a n) := by
  classical
  have hprime : ∀ p ∈ U, p.Prime := fun p hp => (hU p hp).1
  have hperm : U.toList.Perm J :=
    List.perm_of_nodup_nodup_toFinset_eq U.nodup_toList hJ ((Finset.toList_toFinset U).trans he.symm)
  unfold evenHNC
  rw [dite_eq_left hU, dividedCoeff_spec, rawNumerator_off _ _
    (fun p hp => hprime p (Finset.mem_toList.mp hp)) (by simpa only [Finset.toList_toFinset] using hn),
    TL_perm_primes _ _ hperm U.nodup_toList (fun p hp => hprime p (Finset.mem_toList.mp hp)),
    Finset.length_toList]
  rfl

include A in
theorem even_source_symbolNC (hm : X.m.IsMaximal) {U : Finset ℕ} {q : ℕ}
    (hU : ∀ p ∈ U, (evenTypes W.S hS.1).Good p)
    (hq : (evenTypes W.S hS.1).Good q) (hqU : q ∉ U) {b : X.O}
    (hb : algebraMap X.O X.K b =
      scale X.K (P.δ + C.k) U * algebraMap X.O X.K (C.a ((∏ p ∈ U, p) * q))) :
    Ideal.Quotient.mk X.m b = if P.reading (insert q U) = 0 then 0 else 1 := by
  classical
  let J := insert q U
  let D := ∏ p ∈ J, p
  have hprod : D = (∏ p ∈ U, p) * q :=
    (Finset.prod_insert hqU).trans (mul_comm _ _)
  have hprime : ∀ p ∈ J, p.Prime := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hq.1
    · exact (hU p hp).1
  have hD : Squarefree D := ((ThetaCoeff.mem_subscripts hprime D).mp
    (Finset.mem_image.mpr ⟨J, Finset.mem_powerset.mpr (Finset.Subset.refl J), rfl⟩)).1
  have hcard : D.primeFactors.card = U.card + 1 := by
    change (∏ p ∈ J, p).primeFactors.card = _
    rw [Nat.primeFactors_prod hprime, Finset.card_insert_of_notMem hqU]
  change _ = (if coeffSymbol (fun n => (P.r n : ℚ_[2])) P.δ (evenFilter W.S τ) D = 0
    then 0 else 1)
  unfold coeffSymbol
  by_cases hd : evenFilter W.S τ D
  · obtain ⟨ζ, hζ, hCD⟩ := source_at_place_phaseNC C hS A.integral_inclusion hd
    have hr : P.r D ≠ 0 → P.δ + (D.primeFactors.card : ℤ) ≤ padicValRat 2 (P.r D) := by
      intro hn
      have hp := P.lower D hd hn
      unfold omegaN at hp
      omega
    have hb' : algebraMap X.O X.K b = algebraMap X.O X.K ζ *
        (2 : X.K) ^ (-(P.δ + (D.primeFactors.card : ℤ))) * (P.r D : X.K) := by
      have hh : -(P.δ + C.k + (U.card : ℤ) + 1) + C.k =
          -(P.δ + (D.primeFactors.card : ℤ)) := by omega
      calc
        _ = algebraMap X.O X.K ζ *
            ((2 : X.K) ^ (-(P.δ + C.k + (U.card : ℤ) + 1)) * (2 : X.K) ^ C.k) *
              (P.r D : X.K) := by rw [hb, ← hprod, hCD, scale]; ring
        _ = _ := by rw [← zpow_add₀ (by norm_num : (2 : X.K) ≠ 0), hh]
    rw [phase_rational_residue A.integral_inclusion hm X.two_mem C.padicInt C.padic C.padic_agree hζ hr hb',
      Padic.valuation_ratCast]
    by_cases h : P.r D ≠ 0 ∧ padicValRat 2 (P.r D) = P.δ + (D.primeFactors.card : ℤ)
    · have h' : evenFilter W.S τ D ∧ (P.r D : ℚ_[2]) ≠ 0 ∧
          padicValRat 2 (P.r D) = P.δ + (D.primeFactors.card : ℤ) :=
        ⟨hd, by exact_mod_cast h.1, h.2⟩
      simp [h, h']
    · have h' : ¬ (evenFilter W.S τ D ∧ (P.r D : ℚ_[2]) ≠ 0 ∧
          padicValRat 2 (P.r D) = P.δ + (D.primeFactors.card : ℤ)) := by
        intro hh
        exact h ⟨by exact_mod_cast hh.2.1, hh.2.2⟩
      simp [h]
  · have hz : C.a D = 0 := place_zeroNC C A.integral_inclusion (sieved_off_squarefreeNC P hD hd)
    have hzero : b = 0 := A.integral_inclusion (by rw [hb, ← hprod, hz, map_zero, mul_zero])
    simp [hd, hzero]

end ZInQ.Manuscript.RC.EvenBudget
