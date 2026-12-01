import ZInQKernel.Contrib.OneProof.MsEvenModel.BridgeAMain
import ZInQKernel.Contrib.OneProof.MsEvenModel.BridgeBMain

/-!
# The even constituent model: one representation for both bridges

Manuscript `diophantine_zq.tex`, App F (tex 9773–9873). A cuspidal constituent needs ONE Galois
representation carrying both the Frobenius trace and determinant at the good primes (the fields
of `EigenSystem`) and the ramified eigenline at the added primes (the field `line` of
`MsLocalData`). The two existing printed leaves `Leaves.CarayolThmADeterminant` and
`Leaves.CarayolThmARamifiedLine` are separate existential statements; the joint printed leaf
`BridgeB.CarayolThmAJointDet` (Carayol 1986, Théorème A, UNREAD) provides one representation with
all clauses. Choosing the constituent's representation from it makes the identification
hypothesis of `BridgeB.lineLocal_of_carayol'` trivial (conjugation by `1`).

`exists_constituent_with_line` (PROVED): from the joint leaf, for a weight-two newform `f`, a
place `λ ∣ ℓ` of its coefficient field, a continuous ring map `φ` of the completion into `K` and a
degeneracy `d ≠ 0`, there is a constituent (the per-constituent fields of `EigenSystem`) with
expansion `n ↦ a_{n/d}(f)`, nebentypus `χ`, level the primes of `ℓ N d`, whose representation also
satisfies the local part of `line` at every `p ∥ N`, `p ≠ ℓ`, with ramified `p`-part of the
nebentypus, given the quadratic character on inertia (`BridgeB.QuadOnInertia`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.BridgeA

open ZInQ.Manuscript AddressGenuine TraceLimits
open ZInQ.Manuscript.RC.PrintsArith
open ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
open HeckeRing.GL2 NumberField IsDedekindDomain

variable {L : Type*} [AddCommGroup L] {ε : L →+ ZMod 2}

/-- **One representation for the Frobenius and the local clauses** (PROVED from the joint printed
leaf). -/
theorem exists_constituent_with_line (h : BridgeB.CarayolThmAJointDet) (T : TypeData L ε)
    {N : ℕ} [NeZero N] (f : Newform N 2) [NumberField (Kf f)] (ℓ : ℕ) [Fact ℓ.Prime]
    (lam : HeightOneSpectrum (𝓞 (Kf f))) (hl : (ℓ : 𝓞 (Kf f)) ∈ lam.asIdeal)
    {K : Type} [Field K] [TopologicalSpace K] (φ : lam.adicCompletion (Kf f) →+* K)
    (hφ : Continuous φ) {d : ℕ} (hd : d ≠ 0) :
    ∃ C : Constituent T K, C.e = degExp f lam φ d ∧ C.χ = chiK f lam φ ∧
      C.level = levelOf (N := N) ℓ d ∧
      ∀ p : ℕ, p.Prime → p ≠ ℓ → p ∣ N → ¬ p ^ 2 ∣ N →
        (∃ u : (ZMod N)ˣ, ((u : ZMod N).cast : ZMod (N / p)) = 1 ∧ f.χ u ≠ 1) →
        BridgeB.QuadOnInertia f p →
        BridgeB.LineLocal C.ρ p (φ (BridgeB.apAt f lam p)) := by
  obtain ⟨ρ, hcont, hdet, hram, hin⟩ := h N f ℓ lam hl
  obtain ⟨C, hCρ, hCe, hCχ, hCl⟩ := exists_constituentOfRep f lam φ T ℓ ρ ⟨hcont, hdet⟩ hφ hd
  refine ⟨C, hCe, hCχ, hCl, fun p hp hpℓ hpN hp2 hu hq => ?_⟩
  refine BridgeB.lineLocal_of_carayol' C.ρ f hram hin φ 1 (fun g => ?_) hp hpℓ hpN hp2 hu hq
  rw [hCρ, one_mul, inv_one, mul_one]
  rfl

end ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.BridgeA
