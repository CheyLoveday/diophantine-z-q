import ZInQKernel.Contrib.OneProof.Ms2Calibration.MovingTrace
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_PrintsAnalytic_Bridges
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_CalibrationPrints
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_FromPrintsAnalytic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_EvenUpper3
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_PrintsAnalytic_ModularNewformPrinted
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_FivePrime
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_ArtinUnconditional
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Visibility_Inputs
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_Hasse_Final
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_Data
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_Even
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_GenusLower
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Skeleton_Steps
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_Genus
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_TateWiring_Kummer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_EvenUpper_Inputs
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_Curve
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_EvenUpper_Cubes
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_GlueSweep_TateKummer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_GlueSweep_TateWiring
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_CompanionLeaf
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_TwistDictionary_Uses
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_ArtinEndpoints
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_OddModels
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Skeleton_Skeleton
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Visibility_Models
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_CommonCoordinate6
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Even_EvenSource
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_Artin34
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_GenusOdd34
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_CommonCoordinate5Wiring
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_LevelGood
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_Central
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_LstarBridge
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_Companion
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_GlueSweep_AnaLevel
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Visibility_Genus
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_TateWiring_Image
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_X_CloudB3RC53_GenusOdd_LstarBridge
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_Even_EvenSource
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_Nonvanishing_FromPrintsAnalytic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_PrintsAnalytic_HoffsteinLuo
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_Wiring_Data
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3b.SerreCut
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.Serre
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.Carrier
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.LeafA
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.ModNewformOdd

/-!
# Edition B copy of `ZInQKernel.Contrib.OneProof.Ms2Calibration.MovingTrace`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows, Serre's printed theorem or BCDT's Theorem A, over the leaves
`GenusLeavesNB` (rows 6 and 9 at their consumed instances, the prints `BCNB.PrintsNB`) and the
narrowed binders `G3b.SerreSL2At` and `BCNB.OddModular` (modularity at the odd twists),
with the patch records of the edition, each renamed with the suffix `NB`; every other line
verbatim.
-/

noncomputable section
namespace ZInQ.Contrib.OneProof.Ms2Calibration

open NumberField IsDedekindDomain
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Manuscript.RC.SelmerComplex (GKS Gloc locMap)
open ZInQ.Manuscript.RC.TateWiring (GoodPrime FrobeniusTrace)
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Manuscript.RC.GlueSweep.Tate (moving_character_ecurve_genuineSNB)
open ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3E1RingClass
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
variable {K : Type} [Field K] [NumberField K]
section Factored

variable {s : ℕ} {C : RingClassSetup K s} {n ℓ : ℕ}
/-- **The genuine moving character through the ring class field, with the congruence and the
trace bounds kept** (tex 3500–3511, 3662–3693): as `moving_character_genuine_factored`, and in
addition the four bounds `TraceBounds ℓ c_E r` with `c_E = cEE`. Kind: PROVED. -/
theorem moving_character_genuine_factoredTNB (I : GenuineMovingInputs (Ecurve ℓ) n C)
    (hS : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At) (hcm : CMjInteger) (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (hT : FrobeniusTrace (Ecurve ℓ))
    (P : Set (HeightOneSpectrum (𝓞 K)))
    (hP : ∀ v ∈ P, ∃ j, I.over2N j ∧ (v = C.𝔭 j ∨ v = C.𝔭bar j)) (B : ℕ) (S : Finset ℕ) :
    ∃ r : ℕ, r ∉ S ∧ r.Prime ∧ GoodPrime (Ecurve ℓ) I.sqrtD I.Sexc r ∧
      (2 : ℤ) ^ B ∣ (r : ℤ) - 1 ∧ TraceBounds ℓ (ZInQ.Contrib.OneProof.Ms7Mx.G3b.cEE' hS hcm hℓ) r ∧
      ∃ ξ₀ : Additive (setupGal C r) →+ ZMod (2 ^ n),
        (∀ y : ZMod (2 ^ n), ∃ σ ∈ TauCeti.inertiaSubgroup ((C.placeR r).adicCompletion K),
          genuinePsi C r n ξ₀ (locMap K (C.Sr r) (C.placeR r) σ) = Multiplicative.ofAdd y) ∧
        (∀ v ∈ P, ∀ σ : Gloc K v, genuinePsi C r n ξ₀ (locMap K (C.Sr r) v σ) = 1) ∧
        (∀ j, I.act j → ∀ φ : Gloc K (C.𝔭 j),
          TauCeti.IsArithFrobeniusLift ((C.𝔭 j).adicCompletion K) φ →
            genuinePsi C r n ξ₀ (locMap K (C.Sr r) (C.𝔭 j) φ) = Multiplicative.ofAdd 1) ∧
        (∀ j, I.act j → ∀ φ : Gloc K (C.𝔭bar j),
          TauCeti.IsArithFrobeniusLift ((C.𝔭bar j).adicCompletion K) φ →
            genuinePsi C r n ξ₀ (locMap K (C.Sr r) (C.𝔭bar j) φ) =
              Multiplicative.ofAdd (-1)) := by
  obtain ⟨r, hrS, hrp, hgood, hr1, ξ0, hin, h2N, hact, hb1, hb2, hb3, hb4, -⟩ :=
    moving_character_ecurve_genuineSNB hS hcm hℓ hT I.toMovingDataK B S
  have hgood' : GoodPrime (Ecurve ℓ) I.sqrtD I.Sexc r := hgood
  let res := ringClassRes (max r 1) (max_one_ne_zero r) (C.Sr r) (C.hSr r)
  let ξ0' : Additive (setupGal C r) →+ ZMod (2 ^ n) := ξ0
  have hξ : ∀ g, genuinePsi C r n ξ0' g =
      Multiplicative.ofAdd (ξ0' (Additive.ofMul (res g))) := fun _ => rfl
  refine ⟨r, hrS, hrp, hgood', hr1, ⟨hb1, hb2, hb3, hb4⟩, ξ0', ?_, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨z, hz, hzy⟩ := hin y
    obtain ⟨σ, hσ, hσz⟩ := (show Additive.toMul z ∈ inertiaGal (max r 1) (max_one_ne_zero r)
      (C.Sr r) (C.hSr r) (C.placeR r) from hz)
    refine ⟨σ, hσ, ?_⟩
    rw [hξ, ← hzy]
    exact congrArg (fun w => Multiplicative.ofAdd (ξ0' (Additive.ofMul w))) hσz
  · intro v hv σ
    obtain ⟨j, hj, hvj⟩ := hP v hv
    have hz : Additive.ofMul (res (locMap K (C.Sr r) v σ)) ∈
        setupDecomp C r j ⊔ setupDecompBar C r j := by
      rcases hvj with rfl | rfl
      · exact AddSubgroup.mem_sup_left (show Additive.toMul (Additive.ofMul _) ∈ _ from ⟨σ, rfl⟩)
      · exact AddSubgroup.mem_sup_right (show Additive.toMul (Additive.ofMul _) ∈ _ from ⟨σ, rfl⟩)
    rw [hξ]
    change Multiplicative.ofAdd (ξ0 _) = 1
    rw [h2N j hj _ hz]
    rfl
  · intro j hj φ hφ
    have hnm := (I.not_mem hgood' j).1
    have h1 := locGal_frobeniusLift (max r 1) (max_one_ne_zero r) (C.Sr r) (C.hSr r) (C.𝔭 j) hnm
      (primeToIdeal _ _ (C.𝔭 j) hnm) rfl hφ
    rw [hξ]
    congr 1
    have h2 : Additive.ofMul (res (locMap K (C.Sr r) (C.𝔭 j) φ)) = I.toMovingDataK.q r j := by
      change Additive.ofMul (locGal _ _ _ _ (C.𝔭 j) φ) = setupQ C r j
      rw [setupQ_eq hnm, h1]
    rw [h2]
    exact (hact j hj).1
  · intro j hj φ hφ
    have hnm := (I.not_mem hgood' j).2
    have h1 := locGal_frobeniusLift (max r 1) (max_one_ne_zero r) (C.Sr r) (C.hSr r) (C.𝔭bar j)
      hnm (primeToIdeal _ _ (C.𝔭bar j) hnm) rfl hφ
    rw [hξ]
    congr 1
    have h2 : Additive.ofMul (res (locMap K (C.Sr r) (C.𝔭bar j) φ)) =
        I.toMovingDataK.qbar r j := by
      change Additive.ofMul (locGal _ _ _ _ (C.𝔭bar j) φ) = setupQbar C r j
      rw [setupQbar_eq hnm, h1]
    rw [h2]
    exact (hact j hj).2

end Factored

section Primes

variable {s ℓ : ℕ}
/-- **The moving primes of the family, with the congruence and the trace bounds**
(tex 3686–3698, 4269–4272): at stage `i`, `moving_character_genuine_factoredTNB` with `B = 2i`
(the manuscript's `B' ≥ n`), the places above `2N` and the avoidance set `T ∪ Q`, chosen
injectively in `i`. Kind: PROVED. -/
theorem exists_genuineMovingPrimesTNB (C : RingClassSetup K s)
    (I : ∀ i, GenuineMovingInputs (Ecurve ℓ) (2 * i) C)
    (over2N : ∀ i, ∀ v ∈ placesTwoN K ℓ, ∃ j, (I i).over2N j ∧ (v = C.𝔭 j ∨ v = C.𝔭bar j))
    (hS : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At) (hcm : CMjInteger) (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (hT : FrobeniusTrace (Ecurve ℓ))
    (Q : Finset ℕ) :
    ∃ r : ℕ → ℕ, Function.Injective r ∧
      ∀ i, IsGenuineMovingPrimeT C I Q (ZInQ.Contrib.OneProof.Ms7Mx.G3b.cEE' hS hcm hℓ) i (r i) := by
  refine exists_injective_choice fun i T => ?_
  obtain ⟨x, hxS, hxp, hgood, hcong, hb, ξ₀, hin, h2N, hact, hbar⟩ :=
    moving_character_genuine_factoredTNB (I i) hS hcm hℓ hT (placesTwoN K ℓ) (over2N i) (2 * i)
      (T ∪ Q)
  exact ⟨x, fun hxT => hxS (Finset.mem_union_left Q hxT),
    ⟨hxp, fun hxQ => hxS (Finset.mem_union_right T hxQ),
      not_dvd_twoN_of_goodPrime (I i) (over2N i) hgood, hgood, ξ₀, hin, h2N, hact, hbar⟩,
    hcong, hb⟩

end Primes

namespace GenuineFamilyMovingCharacterT

section OfInputs

variable {s ℓ : ℕ} {Q : Finset ℕ} (C : RingClassSetup K s)
  (I : ∀ i, GenuineMovingInputs (Ecurve ℓ) (2 * i) C) (o : ℕ → Fin s)
  (act_o : ∀ i, ∀ q ∈ Q, (I i).act (o q)) (p_o : ∀ q ∈ Q, C.p (o q) = q)
  (over2N : ∀ i, ∀ v ∈ placesTwoN K ℓ, ∃ j, (I i).over2N j ∧ (v = C.𝔭 j ∨ v = C.𝔭bar j))
  (Sr_finite : ∀ r, (C.Sr r).Finite) (hS : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At) (hcm : CMjInteger) (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ)
  (hT : FrobeniusTrace (Ecurve ℓ))
/-- **The family's moving character with the bounds, from the inputs** (tex 3500–3702,
4255–4280): as `GenuineFamilyMovingCharacter.ofInputs`, with the moving primes of
`exists_genuineMovingPrimesTNB`. Kind: definition. -/
noncomputable def ofInputsNB : GenuineFamilyMovingCharacterT K ℓ Q (ZInQ.Contrib.OneProof.Ms7Mx.G3b.cEE' hS hcm hℓ) :=
  have hex := exists_genuineMovingPrimesTNB C I over2N hS hcm hℓ hT Q
  have hP : ∀ i, IsGenuineMovingPrimeT C I Q (ZInQ.Contrib.OneProof.Ms7Mx.G3b.cEE' hS hcm hℓ) i (Classical.choose hex i) :=
    (Classical.choose_spec hex).2
  { s := s
    C := C
    I := I
    o := o
    act_o := act_o
    p_o := p_o
    over2N := over2N
    Sr_finite := Sr_finite
    r := Classical.choose hex
    r_prime := fun i => (hP i).1.1
    r_injective := (Classical.choose_spec hex).1
    r_notQ := fun i => (hP i).1.2.1
    r_not_twoN := fun i => (hP i).1.2.2.1
    r_good := fun i => (hP i).1.2.2.2.1
    ξ₀ := fun i => Classical.choose (hP i).1.2.2.2.2
    ψ_open := fun i => genuinePsi_isOpen_ker C _ (2 * i) _
    inertia_onto := fun i => (Classical.choose_spec (hP i).1.2.2.2.2).1
    twoN := fun i => (Classical.choose_spec (hP i).1.2.2.2.2).2.1
    orient_one := fun i q hq =>
      (Classical.choose_spec (hP i).1.2.2.2.2).2.2.1 (o q) (act_o i q hq)
    orientBar_neg := fun i q hq =>
      (Classical.choose_spec (hP i).1.2.2.2.2).2.2.2 (o q) (act_o i q hq)
    r_cong := fun i => (hP i).2.1
    r_trace := fun i => (hP i).2.2 }

end OfInputs

end GenuineFamilyMovingCharacterT

end ZInQ.Contrib.OneProof.Ms2Calibration
