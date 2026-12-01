import ZInQKernel.Contrib.OneProof.MsAppEPerfect.LambdaGPerfect
import ZInQKernel.Contrib.OneProof.MsAppEPerfect.GroupRingLocal
import ZInQKernel.Contrib.OneProof.AppEK1.FamilyK10

/-!
# The diagonal group rings `(ℤ/2^{j+1})[Γ_{j+3}][G]` are local with nilpotent maximal ideal

Appendix E, Proposition `ex:app-even-scalar` (tex 7386–7391, 7486–7491): the finite free models are
built over Artin local coefficient rings — "the local ring `B = 𝒪[G]`; the augmentation ideal of
the finite two-group lies in its maximal ideal". For the tree's family coefficients the finite
coefficient rings are `(ℤ/2^i)[Γ_n][G]` with `Γ_n = (ℤ/2^n)ˣ/{±1}` of order `2^{n-2}` and `G` the
finite `2`-group `FamG fam` of the binary family. This file proves:

* `isPGroup_gammaLevelDiag` — `Γ_{k+2}` is a `2`-group (`card_gammaLevel_two`);
* `isPGroup_famGDiag` — `FamG fam` (functions into `ℤˣ`) is a `2`-group;
* `gRingDiag_isLocalRing`, `gRingDiag_nil` — `(ℤ/2^{j+1})[Γ_{j+3}]` is local with nilpotent maximal ideal;
* `diagRing_isLocalRing`, `diagRing_nil` — so is `(ℤ/2^{j+1})[Γ_{j+3}][G]` for a finite commutative
  `2`-group `G` (two applications of `monoidAlgebra_isLocalRing`);
* `gTower_lambdaG_perfect_of_pGroup` — the `Λ[G]`-perfection theorem with these discharged.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.MsAppEPerfect

open ZInQ.Manuscript.AppEK1 NumberField IsDedekindDomain

theorem isPGroup_gammaLevelDiag (k : ℕ) : IsPGroup 2 (GammaLevel (k + 2)) :=
  IsPGroup.of_card (card_gammaLevel_two k)

theorem isPGroup_famGDiag {N : ℕ} (fam : ZInQ.Manuscript.RC.Even.BinaryFamily N) :
    IsPGroup 2 (FamG fam) := fun g =>
  ⟨1, funext fun x => by simp [pow_one, Int.units_sq]⟩

instance fact_prime_two_diag : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem gRingDiag_isLocalRing (j : ℕ) : IsLocalRing (GRing (j + 1) (j + 1)) :=
  zmodGroupRing_isLocalRing 2 (j + 1) (Nat.succ_ne_zero j) (GammaLevel (j + 1 + 2))
    (isPGroup_gammaLevelDiag (j + 1))

theorem gRingDiag_nil (j : ℕ) :
    letI := gRingDiag_isLocalRing j
    IsNilpotent (IsLocalRing.maximalIdeal (GRing (j + 1) (j + 1))) :=
  zmodGroupRing_maximalIdeal_isNilpotent 2 (j + 1) (Nat.succ_ne_zero j) (GammaLevel (j + 1 + 2))
    (isPGroup_gammaLevelDiag (j + 1))

theorem gRingDiag_two_mem (j : ℕ) :
    letI := gRingDiag_isLocalRing j
    ((2 : ℕ) : GRing (j + 1) (j + 1)) ∈ IsLocalRing.maximalIdeal (GRing (j + 1) (j + 1)) := by
  let _ := gRingDiag_isLocalRing j
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have h := two_pow_GRing (j + 1) (j + 1)
  have : IsUnit ((2 : GRing (j + 1) (j + 1)) ^ (j + 1)) := by exact_mod_cast hu.pow (j + 1)
  rw [h] at this
  exact not_isUnit_zero this

variable (G : Type) [CommGroup G] [Finite G] [hG : Fact (IsPGroup 2 G)]

instance diagRing_isLocalRing (j : ℕ) : IsLocalRing (DiagRing G j) :=
  letI := gRingDiag_isLocalRing j
  monoidAlgebra_isLocalRing 2 (GRing (j + 1) (j + 1)) (gRingDiag_nil j) (gRingDiag_two_mem j) G hG.out

theorem diagRing_nil (j : ℕ) : IsNilpotent (IsLocalRing.maximalIdeal (DiagRing G j)) :=
  letI := gRingDiag_isLocalRing j
  monoidAlgebra_maximalIdeal_isNilpotent 2 (GRing (j + 1) (j + 1)) (gRingDiag_nil j) (gRingDiag_two_mem j)
    G hG.out

variable {G}

/-- **The `Λ[G]`-perfection theorem for a finite commutative `2`-group `G`** (tex 7367–7426),
from the printed leaf `MilneADT_I_4_10_rat`; locality of the coefficient rings is proved. -/
theorem gTower_lambdaG_perfect_of_pGroup {S : Set (HeightOneSpectrum (𝓞 ℚ))}
    (hT : MilneADT_I_4_10_rat) (hS : S.Finite)
    (h2 : ∀ v : HeightOneSpectrum (𝓞 ℚ), (2 : 𝓞 ℚ) ∈ v.asIdeal → v ∈ S) (Q : GTower S G) :
    LambdaGPerfect Q (diagRing_nil G) :=
  gTower_lambdaG_perfect hT hS h2 Q (diagRing_nil G)

end ZInQ.Contrib.MsAppEPerfect
