import ZInQKernel.Contrib.OneProof.RC.EvenJoin.Scoped
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_EvenJoin_Joined

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.EvenJoin.Scoped` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.EvenBudget.SourceAtPlaceNC.instField

noncomputable section
namespace ZInQ.Manuscript.RC.EvenJoin

open AddressGenuine AuxInputs BlocksPerU EvenBudget EvenExpansion ModularForm NumberField O12
open ThetaCoeff UpperHalfPlane Wiring IsDedekindDomain
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Odd
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
open scoped ModularForm NNReal
variable {ℓ : ℕ} {W : WData ℓ} {L : CentralNormalizationNC (Ecurve ℓ)}
variable {τ : SqClass (conductor W.S)} {P : EvenSourceNC W L τ}
variable {hS : SupportSpec W} {B : ℕ} [NeZero (conductor W.S)]
variable {F : IntermediateField ℚ ℂ} [NumberField F]
/-- A finite complete extensionNC at the fixed place, with the absolute value
on its field normalized by restriction to the base. The two membership
conditions refer to the actual coefficient ring and reduction ideal of the modelNC. -/
structure FixedPlaceExtensionNC (v : HeightOneSpectrum (𝓞 F)) (X : ModelNC P hS B) where
  fieldMap : FixedField v →+* X.K
  finite : letI := fieldMap.toAlgebra; FiniteDimensional (FixedField v) X.K
  val : Valuation X.K ℝ≥0
  complete : @CompleteSpace X.K (Valued.mk' val).toUniformSpace
  normalized : ∀ x : FixedField v, val (fieldMap x) = ‖x‖₊
  ringMap : FixedRing v →+* X.O
  commute : (algebraMap X.O X.K).comp ringMap =
    fieldMap.comp (algebraMap (FixedRing v) (FixedField v))
  integral : ∀ y : X.K, (∃ z : X.O, algebraMap X.O X.K z = y) ↔ val y ≤ 1
  maximal : ∀ z : X.O, z ∈ X.m ↔ val (algebraMap X.O X.K z) < 1

variable {v : HeightOneSpectrum (𝓞 F)} {X : ModelNC P hS B}
variable (E : FixedPlaceExtensionNC v X)
theorem FixedPlaceExtensionNC.apply_ringMap (x : FixedRing v) :
    algebraMap X.O X.K (E.ringMap x) =
      E.fieldMap (algebraMap (FixedRing v) (FixedField v) x) :=
  DFunLike.congr_fun E.commute x

variable (C₀ : SourceAtPlaceNC P (FixedRing v) (FixedField v))
/-- Change only the receiving ring and field of the fixed source. -/
def FixedPlaceExtensionNC.source : SourceAtPlaceNC P X.O X.K where
  K₀ := C₀.K₀
  eC := C₀.eC
  eK := E.fieldMap.comp C₀.eK
  c := C₀.c
  η₀ := C₀.η₀
  k := C₀.k
  a n := E.ringMap (C₀.a n)
  «η» n := E.ringMap (C₀.η n)
  complex_coeff := C₀.complex_coeff
  complex_eta := C₀.complex_eta
  integral_coeff n := by
    rw [E.apply_ringMap, C₀.integral_coeff, map_mul, map_zpow₀, map_ofNat]
    rfl
  integral_eta n := by
    rw [E.apply_ringMap, C₀.integral_eta]
    rfl
  phase_lift D hD := by
    obtain ⟨z, ζ, hz, hζ⟩ := C₀.phase_lift D hD
    exact ⟨z, E.ringMap ζ, hz, (E.apply_ringMap ζ).trans (congrArg E.fieldMap hζ)⟩
  padicInt := E.ringMap.comp C₀.padicInt
  padic := E.fieldMap.comp C₀.padic
  padic_agree x :=
    (E.apply_ringMap (C₀.padicInt x)).trans (congrArg E.fieldMap (C₀.padic_agree x))

omit [NeZero (conductor W.S)] in
/-- The divided coefficient was already integral at the fixed place,
before considering any realization of a weight-two form. -/
def fixedHNC (i : Fin 2) (U : Finset ℕ)
    (hU : ∀ p ∈ U, (evenTypes W.S hS.1).Good p) : ℕ → FixedRing v :=
  dividedCoeff (source_at_placeNC C₀ hS Subtype.val_injective) i U.toList
    U.nodup_toList (fun p hp => hU p (Finset.mem_toList.mp hp))

variable [CharZero X.K] (A : FourierData X)
variable (i : Fin 2) (U : Finset ℕ)
variable (hU : ∀ p ∈ U, (evenTypes W.S hS.1).Good p)
variable (hodd : P.phaseData.η (-1 : ZMod P.phaseData.N) * (-1 : ℂ) ^ i.val = -1)
variable (κ : X.K →+* ℂ) (hκ : κ.comp (E.fieldMap.comp C₀.eK) = C₀.eC)
/-- The two images of the fixed divided series coincide before reduction. -/
theorem map_fixed_thetaNC (n : ℕ) :
    timesTheta (evenHNC hS A (E.source C₀) i U) n =
      E.ringMap (timesTheta (fixedHNC (hS := hS) C₀ i U hU) n) := by
  apply A.integral_inclusion
  rw [E.apply_ringMap]
  have hA := commonCoeff_placeNC (E.source C₀) hS A.integral_inclusion i U.toList
    U.nodup_toList (fun p hp => hU p (Finset.mem_toList.mp hp)) n
  have h₀ := commonCoeff_placeNC C₀ hS Subtype.val_injective i U.toList
    U.nodup_toList (fun p hp => hU p (Finset.mem_toList.mp hp)) n
  have he : evenHNC hS A (E.source C₀) i U =
      dividedCoeff (source_at_placeNC (E.source C₀) hS A.integral_inclusion) i U.toList
        U.nodup_toList (fun p hp => hU p (Finset.mem_toList.mp hp)) := by
    funext m
    unfold evenHNC
    exact dite_eq_left hU
  rw [he]
  exact hA.trans (congrArg E.fieldMap h₀).symm

include hκ in
/-- The realized coefficients are the images of the series divided at the
fixed place. Thus the extension does not perform any extra division. -/
theorem evenExpansion_joined_scopedNC
    (hcoord : ∀ n, n ≠ 0 → κ (algebraMap X.O X.K (A.coeff n (X.F U))) =
      (qExpansion 1 (joinedFormNC hS i U hU hodd)).coeff n) :
    ∀ n, n ≠ 0 → A.coeff n (X.F U) =
      E.ringMap (timesTheta (fixedHNC (hS := hS) C₀ i U hU) n) := fun n hn =>
  (evenExpansion_joinedNC hS A (E.source C₀) i U hU hodd κ hκ hcoord n hn).trans
    (map_fixed_thetaNC E C₀ A i U hU n)

section Budget

/-- The good Hecke formula only on the seed at this set. -/
def HeckeAtNC (A : FourierData X) (U : Finset ℕ) : Prop :=
  ∀ q, (evenTypes W.S hS.1).Good q → q ∉ U → ∃ diamondF : X.Λ, ∀ n,
    A.coeff n (X.tΛ (X.frob q) (X.F U)) =
      A.coeff (q * n) (X.F U) +
        if q ∣ n then (q : X.O) * A.coeff (n / q) diamondF else 0

/-- The local characteristic-zero data at the members of this set. -/
def LocalAtNC (A : FourierData X) (U : Finset ℕ)
    (hU : ∀ p ∈ U, (evenTypes W.S hS.1).Good p) : Prop :=
  ∀ q (hqU : q ∈ U) (Q : LocalPair q),
    letI : Fact q.Prime := ⟨(hU q hqU).1⟩
    Nonempty (O12Local.Stage A U Q (hU q hqU).1.ne_zero)

/-- One fixed source and coefficient place, with one realization for each tested set.
The carrier model can still use the old type; no assertion identifies any off-set seed in it
with an actual modular form. -/
def BudgetRealizationScopedNC (C₀ : SourceAtPlaceNC P (FixedRing v) (FixedField v))
    (i : Fin 2) (B : ℕ) : Prop :=
  (2 : 𝓞 F) ∈ v.asIdeal ∧
  (∀ p, (evenTypes W.S hS.1).Good p → ∃ t : ℕ, C₀.η p ^ (2 ^ t) = 1) ∧
  ∀ (U : Finset ℕ) (hU : ∀ p ∈ U, (evenTypes W.S hS.1).Good p), U.card + 1 ≤ B →
    ∃ (X : ModelNC P hS B) (A : FourierData X) (E : FixedPlaceExtensionNC v X)
      (κ : X.K →+* ℂ),
      κ.comp (E.fieldMap.comp (FinitePlace.embedding v)) = F.subtype ∧
      κ.comp (E.fieldMap.comp C₀.eK) = C₀.eC ∧ X.m.IsMaximal ∧
      HeckeAtNC A U ∧ LocalAtNC A U hU ∧
      ∀ n, n ≠ 0 → A.coeff n (X.F U) =
        E.ringMap (timesTheta (fixedHNC (hS := hS) C₀ i U hU) n)

/-- Produce the scoped budget interface from a separate coordinate match
for each set. The operator and local hypotheses are tested only at that set. -/
theorem budgetRealization_of_joined_scopedNC
    (C₀ : SourceAtPlaceNC P (FixedRing v) (FixedField v)) (i : Fin 2)
    (hodd : P.phaseData.η (-1 : ZMod P.phaseData.N) * (-1 : ℂ) ^ i.val = -1)
    (htwo : (2 : 𝓞 F) ∈ v.asIdeal)
    (hphase : ∀ p, (evenTypes W.S hS.1).Good p → ∃ t : ℕ, C₀.η p ^ (2 ^ t) = 1)
    (hdata : ∀ (U : Finset ℕ) (hU : ∀ p ∈ U, (evenTypes W.S hS.1).Good p),
      U.card + 1 ≤ B →
      ∃ (X : ModelNC P hS B) (A : FourierData X) (E : FixedPlaceExtensionNC v X)
        (κ : X.K →+* ℂ),
        κ.comp (E.fieldMap.comp (FinitePlace.embedding v)) = F.subtype ∧
        κ.comp (E.fieldMap.comp C₀.eK) = C₀.eC ∧ X.m.IsMaximal ∧
        HeckeAtNC A U ∧ LocalAtNC A U hU ∧
        ∀ n, n ≠ 0 → κ (algebraMap X.O X.K (A.coeff n (X.F U))) =
          (qExpansion 1 (joinedFormNC hS i U hU hodd)).coeff n) :
    BudgetRealizationScopedNC (hS := hS) C₀ i B := by
  refine ⟨htwo, hphase, fun U hU hB => ?_⟩
  obtain ⟨X, A, E, κ, hF, hκ, hm, hHecke, hlocal, hcoord⟩ := hdata U hU hB
  let : CharZero X.K := charZero_of_injective_ringHom E.fieldMap.injective
  exact ⟨X, A, E, κ, hF, hκ, hm, hHecke, hlocal,
    evenExpansion_joined_scopedNC E C₀ A i U hU hodd κ hκ hcoord⟩

end Budget

end ZInQ.Manuscript.RC.EvenJoin
