import ZInQKernel.Contrib.OneProof.RC.EvenBudget.Compare
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_EvenBudget_Place

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.EvenBudget.Compare` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.EvenBudget.SourceAtPlaceNC.instField

noncomputable section
namespace ZInQ.Manuscript.RC.EvenBudget

open ZInQ.Manuscript.RC.Odd
open AddressGenuine AuxInputs Wiring
open ZInQ.Manuscript.RC.Even
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
section Transport

variable {R S : Type} [CommRing R] [CommRing S]
private theorem map_timesTheta (f : R →+* S) (a : ℕ → R) (n : ℕ) :
    f (ThetaCoeff.timesTheta a n) = ThetaCoeff.timesTheta (fun k => f (a k)) n := by
  simp only [ThetaCoeff.timesTheta, map_add, map_mul, map_ofNat, map_sum]

end Transport

variable {ℓ : ℕ} {W : WData ℓ} {L : CentralNormalizationNC (Ecurve ℓ)}
variable {τ : SqClass (conductor W.S)} {P : EvenSourceNC W L τ}
variable {O K : Type} [CommRing O] [Field K] [CharZero K] [Algebra O K]
omit [CharZero K] in
theorem commonCoeff_complexNC (C : SourceAtPlaceNC P O K) (hS : SupportSpec W)
    (i : Fin 2) (J : List ℕ) (n : ℕ) :
    C.eC (ThetaCoeff.timesTheta (halfDivided ((evenTypes W.S hS.1).Good) C.η₀ C.c P.δ i J) n) =
      ThetaCoeff.timesTheta
        (halfDivided ((evenTypes W.S hS.1).Good) (fun p => P.phaseData.η p) P.sievedCoeff P.δ i J) n := by
  rw [map_timesTheta]
  congr 1
  funext k
  simp only [halfDivided, map_mul, map_zpow₀, map_ofNat,
    map_rawNumerator_scaled C.eC C.complex_eta (fun n => (C.complex_coeff n).trans (one_mul _).symm),
    one_mul]

theorem commonCoeff_placeNC (C : SourceAtPlaceNC P O K) (hS : SupportSpec W)
    (hinj : Function.Injective (algebraMap O K)) (i : Fin 2) (J : List ℕ)
    (hJ : J.Nodup) (hg : ∀ p ∈ J, (evenTypes W.S hS.1).Good p) (n : ℕ) :
    algebraMap O K (ThetaCoeff.timesTheta
      (dividedCoeff (source_at_placeNC C hS hinj) i J hJ hg) n) =
      C.eK (ThetaCoeff.timesTheta (halfDivided ((evenTypes W.S hS.1).Good) C.η₀ C.c P.δ i J) n) := by
  rw [map_timesTheta, map_timesTheta]
  congr 1
  funext k
  have h : -(P.δ + C.k + (J.length : ℤ) + 1) + C.k = -(P.δ + J.length + 1) := by omega
  rw [dividedCoeff_spec, halfDivided, map_mul C.eK, map_zpow₀ C.eK, map_ofNat C.eK,
    map_rawNumerator_scaled (algebraMap O K) C.integral_eta C.integral_coeff,
    map_rawNumerator_scaled C.eK (fun _ => rfl) (fun _ => (one_mul _).symm), one_mul,
    ← mul_assoc, ← zpow_add₀ (by norm_num : (2 : K) ≠ 0), h]

end ZInQ.Manuscript.RC.EvenBudget
