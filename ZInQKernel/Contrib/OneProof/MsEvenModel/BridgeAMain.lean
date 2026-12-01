import ZInQKernel.Contrib.OneProof.MsEvenModel.BridgeAAssemble
import ZInQKernel.Contrib.OneProof.MsEvenModel.BridgeAEisenstein

/-!
# Bridge A: the eigen-constituent system of cuspidal and Eisenstein constituents

The cuspidal constituents are degenerate weight-two newforms (from the printed leaf
`CarayolThmADeterminant`, UNREAD, through `exists_newformConstituent`); the Eisenstein constituents
are arbitrary constituents, for instance the character pairs of `eisensteinConstituent`. Given the
linear independence of all expansions at the positive indices, they form an `EigenSystem`
(PROVED).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.BridgeA

open ZInQ.Manuscript AddressGenuine TraceLimits
open ZInQ.Manuscript.RC.PrintsArith
open ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
open HeckeRing.GL2 NumberField IsDedekindDomain

variable {L : Type*} [AddCommGroup L] {ε : L →+ ZMod 2}
variable {K : Type} [Field K] [TopologicalSpace K]
variable {I : Type} {N : I → ℕ} [∀ i, NeZero (N i)] (f : ∀ i, Newform (N i) 2)
  [∀ i, NumberField (Kf (f i))] (lam : ∀ i, HeightOneSpectrum (𝓞 (Kf (f i))))
  (φ : ∀ i, (lam i).adicCompletion (Kf (f i)) →+* K) (d : I → ℕ)

/-- **Bridge A: the eigen-constituent system of degenerate newforms and further (Eisenstein)
constituents** (PROVED from the printed leaf `CarayolThmADeterminant`, UNREAD). The index type is
`I ⊕ J`: the degenerate newforms `f i (d i ·)` on `I`, the given constituents `E j` on `J`. -/
def eigenSystemOfNewformsAndEisenstein (hC : Leaves.CarayolThmADeterminant) (T : TypeData L ε)
    (ℓ : ℕ) [Fact ℓ.Prime] (hlam : ∀ i, (ℓ : 𝓞 (Kf (f i))) ∈ (lam i).asIdeal)
    (hφ : ∀ i, Continuous (φ i)) (hd : ∀ i, d i ≠ 0) {J : Type} (E : J → Constituent T K)
    (hind : LinearIndependent K (fun k : I ⊕ J => fun n : {n : ℕ // n ≠ 0} =>
      Sum.elim (fun i => degExp (f i) (lam i) (φ i) (d i)) (fun j => (E j).e) k n)) :
    EigenSystem T K :=
  eigenSystemOfConstituentsSum (newformConstituent f lam φ d hC T ℓ hlam hφ hd) E (by
    have h : (fun k : I ⊕ J => fun n : {n : ℕ // n ≠ 0} =>
        (Sum.elim (newformConstituent f lam φ d hC T ℓ hlam hφ hd) E k).e n) =
        fun k : I ⊕ J => fun n : {n : ℕ // n ≠ 0} =>
          Sum.elim (fun i => degExp (f i) (lam i) (φ i) (d i)) (fun j => (E j).e) k n := by
      funext k n
      cases k with
      | inl i => simp [(newformConstituent_spec f lam φ d hC T ℓ hlam hφ hd i).1]
      | inr j => rfl
    rw [h]
    exact hind)

/-- The combined system has index type `I ⊕ J`, the degenerate newform data on `I` and the given
constituents on `J` (PROVED). -/
theorem eigenSystemOfNewformsAndEisenstein_spec (hC : Leaves.CarayolThmADeterminant)
    (T : TypeData L ε) (ℓ : ℕ) [Fact ℓ.Prime] (hlam : ∀ i, (ℓ : 𝓞 (Kf (f i))) ∈ (lam i).asIdeal)
    (hφ : ∀ i, Continuous (φ i)) (hd : ∀ i, d i ≠ 0) {J : Type} (E : J → Constituent T K)
    (hind : LinearIndependent K (fun k : I ⊕ J => fun n : {n : ℕ // n ≠ 0} =>
      Sum.elim (fun i => degExp (f i) (lam i) (φ i) (d i)) (fun j => (E j).e) k n)) :
    (eigenSystemOfNewformsAndEisenstein f lam φ d hC T ℓ hlam hφ hd E hind).I = (I ⊕ J) ∧
    (∀ i : I, (eigenSystemOfNewformsAndEisenstein f lam φ d hC T ℓ hlam hφ hd E hind).e
        (Sum.inl i) = degExp (f i) (lam i) (φ i) (d i) ∧
      (eigenSystemOfNewformsAndEisenstein f lam φ d hC T ℓ hlam hφ hd E hind).χ (Sum.inl i) =
        chiK (f i) (lam i) (φ i) ∧
      (eigenSystemOfNewformsAndEisenstein f lam φ d hC T ℓ hlam hφ hd E hind).level
        (Sum.inl i) = levelOf (N := N i) ℓ (d i)) ∧
    (∀ j : J, (eigenSystemOfNewformsAndEisenstein f lam φ d hC T ℓ hlam hφ hd E hind).e
        (Sum.inr j) = (E j).e ∧
      (eigenSystemOfNewformsAndEisenstein f lam φ d hC T ℓ hlam hφ hd E hind).χ (Sum.inr j) =
        (E j).χ ∧
      (eigenSystemOfNewformsAndEisenstein f lam φ d hC T ℓ hlam hφ hd E hind).level
        (Sum.inr j) = (E j).level) :=
  ⟨rfl, newformConstituent_spec f lam φ d hC T ℓ hlam hφ hd, fun _ => ⟨rfl, rfl, rfl⟩⟩

end ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.BridgeA
