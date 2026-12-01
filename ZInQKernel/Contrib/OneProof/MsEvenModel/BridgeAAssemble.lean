import ZInQKernel.Contrib.OneProof.MsEvenModel.BridgeAConstituent

/-!
# Bridge A, part 3: an eigen-constituent system from newforms and their degeneracies

A family (possibly infinite) of cuspidal constituents, each given by a weight-two newform with
nebentypus, a place `λ ∣ ℓ` of its coefficient field, a continuous ring hom from the `λ`-adic
completion into the coefficient field `K` of the model, and a degeneracy divisor `d ≠ 0`, together
with the linear independence of the expansions at the positive indices, gives an `EigenSystem`
whose expansions are the degenerate newform expansions (PROVED from the printed leaf
`CarayolThmADeterminant`, UNREAD).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.BridgeA

open ZInQ.Manuscript AddressGenuine TraceLimits
open ZInQ.Manuscript.RC.PrintsArith
open ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
open HeckeRing.GL2 NumberField IsDedekindDomain

variable {L : Type*} [AddCommGroup L] {ε : L →+ ZMod 2}

variable {K : Type} [Field K] [TopologicalSpace K]

/-! A family of cuspidal constituent data indexed by `I`: weight-two newforms `f i` of level `N i`
with nebentypus, places `λ i ∣ ℓ` of their coefficient fields (number fields), continuous ring
homs `φ i : K_{f i, λ i} → K` and degeneracy divisors `d i ≠ 0`. -/

variable {I : Type} {N : I → ℕ} [∀ i, NeZero (N i)] (f : ∀ i, Newform (N i) 2)
  [∀ i, NumberField (Kf (f i))] (lam : ∀ i, HeightOneSpectrum (𝓞 (Kf (f i))))
  (φ : ∀ i, (lam i).adicCompletion (Kf (f i)) →+* K) (d : I → ℕ)

/-- The constituent of the datum `i` (PROVED from the printed leaf). -/
def newformConstituent (hC : Leaves.CarayolThmADeterminant) (T : TypeData L ε) (ℓ : ℕ)
    [Fact ℓ.Prime] (hlam : ∀ i, (ℓ : 𝓞 (Kf (f i))) ∈ (lam i).asIdeal)
    (hφ : ∀ i, Continuous (φ i)) (hd : ∀ i, d i ≠ 0) (i : I) : Constituent T K :=
  Classical.choose (exists_newformConstituent (f i) (lam i) (φ i) hC T ℓ (hlam i) (hφ i) (hd i))

theorem newformConstituent_spec (hC : Leaves.CarayolThmADeterminant) (T : TypeData L ε) (ℓ : ℕ)
    [Fact ℓ.Prime] (hlam : ∀ i, (ℓ : 𝓞 (Kf (f i))) ∈ (lam i).asIdeal)
    (hφ : ∀ i, Continuous (φ i)) (hd : ∀ i, d i ≠ 0) (i : I) :
    (newformConstituent f lam φ d hC T ℓ hlam hφ hd i).e = degExp (f i) (lam i) (φ i) (d i) ∧
      (newformConstituent f lam φ d hC T ℓ hlam hφ hd i).χ = chiK (f i) (lam i) (φ i) ∧
      (newformConstituent f lam φ d hC T ℓ hlam hφ hd i).level = levelOf (N := N i) ℓ (d i) :=
  Classical.choose_spec
    (exists_newformConstituent (f i) (lam i) (φ i) hC T ℓ (hlam i) (hφ i) (hd i))

/-- **Bridge A: the eigen-constituent system of a family of degenerate newforms** (PROVED from the
printed leaf `CarayolThmADeterminant`, UNREAD): constituents indexed by `I` (possibly infinite),
with the degenerate newform expansions `n ↦ a_{n / d i}(f i)`, assumed linearly independent at the
positive indices. -/
def eigenSystemOfNewforms (hC : Leaves.CarayolThmADeterminant) (T : TypeData L ε) (ℓ : ℕ)
    [Fact ℓ.Prime] (hlam : ∀ i, (ℓ : 𝓞 (Kf (f i))) ∈ (lam i).asIdeal)
    (hφ : ∀ i, Continuous (φ i)) (hd : ∀ i, d i ≠ 0)
    (hind : LinearIndependent K
      (fun i => fun n : {n : ℕ // n ≠ 0} => degExp (f i) (lam i) (φ i) (d i) n)) :
    EigenSystem T K :=
  eigenSystemOfConstituents (newformConstituent f lam φ d hC T ℓ hlam hφ hd) (by
    have h : (fun i => fun n : {n : ℕ // n ≠ 0} =>
        (newformConstituent f lam φ d hC T ℓ hlam hφ hd i).e n) =
        fun i => fun n : {n : ℕ // n ≠ 0} => degExp (f i) (lam i) (φ i) (d i) n := by
      funext i n
      rw [(newformConstituent_spec f lam φ d hC T ℓ hlam hφ hd i).1]
    rw [h]
    exact hind)

/-- The system has the prescribed index type, expansions, nebentypus values and levels (PROVED). -/
theorem eigenSystemOfNewforms_spec (hC : Leaves.CarayolThmADeterminant) (T : TypeData L ε)
    (ℓ : ℕ) [Fact ℓ.Prime] (hlam : ∀ i, (ℓ : 𝓞 (Kf (f i))) ∈ (lam i).asIdeal)
    (hφ : ∀ i, Continuous (φ i)) (hd : ∀ i, d i ≠ 0)
    (hind : LinearIndependent K
      (fun i => fun n : {n : ℕ // n ≠ 0} => degExp (f i) (lam i) (φ i) (d i) n)) :
    (eigenSystemOfNewforms f lam φ d hC T ℓ hlam hφ hd hind).I = I ∧
    ∀ i : I, (eigenSystemOfNewforms f lam φ d hC T ℓ hlam hφ hd hind).e i =
        degExp (f i) (lam i) (φ i) (d i) ∧
      (eigenSystemOfNewforms f lam φ d hC T ℓ hlam hφ hd hind).χ i = chiK (f i) (lam i) (φ i) ∧
      (eigenSystemOfNewforms f lam φ d hC T ℓ hlam hφ hd hind).level i =
        levelOf (N := N i) ℓ (d i) :=
  ⟨rfl, newformConstituent_spec f lam φ d hC T ℓ hlam hφ hd⟩

end ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.BridgeA
