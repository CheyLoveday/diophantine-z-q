import ZInQKernel.Contrib.OneProof.RC.EvenReading.Leaf
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_EvenReading_Source

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.EvenReading.Leaf` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

noncomputable section
namespace ZInQ.Manuscript.RC.EvenReading

open ZInQ.Manuscript ZInQ.Contrib.CloudB3RC53
open AddressGenuine AppE ZInQ.Manuscript.RC.Even PrintsAnalytic Symbols Wiring
open ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
/-- (F.1) for a unit of the genuine transported reading (tex 10079–10094,
10320–10322), with equality and `CeFinal = v₂ L_*(k)`. -/
theorem lstar_eq_of_revGenNC {ℓ : ℕ} {W : WData ℓ}
    {C : CentralNormalizationNC (Ecurve ℓ)} {hk : W.kfin < 0} {S : Finset ℕ}
    (G : GenuineEvenSourceNC C hk S) (hC : C.Lstar = W.Lstar) (hLk : W.Lstar W.kfin ≠ 0)
    (U : Finset ℕ) (hprime : ∀ q ∈ U, q.Prime) (hU : RevGen S G.r U = 1) :
    let h := (∏ q ∈ U, (q : ℤ)) * W.kfin
    W.Lstar h ≠ 0 ∧ padicValRat 2 (W.Lstar h) = 2 * (U.card : ℤ) + padicValRat 2 (W.Lstar W.kfin) := by
  let n := ∏ q ∈ U, q
  obtain ⟨hf, hr, hv⟩ := revGen_eq_one hprime hU
  have hs := (G.coeff_eq n hf).2
  rw [hC] at hs
  have hn : W.Lstar ((n : ℤ) * W.kfin) ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hs
    exact (pow_ne_zero 2 hr) hs
  have hval := congrArg (padicValRat 2) hs
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [padicValRat.pow, padicValRat.div hn hLk, hv] at hval
  have hcast : (n : ℤ) = ∏ q ∈ U, (q : ℤ) := by simp [n]
  rw [hcast] at hn hval
  exact ⟨hn, by omega⟩

/-- The `EvenReading` conjunct is supplied by the equality for the genuine reading. -/
theorem evenReading_of_genuineEvenNC {ℓ : ℕ} {W : WData ℓ} (D : LabelData W)
    {C : CentralNormalizationNC (Ecurve ℓ)} {hk : W.kfin < 0} {S : Finset ℕ}
    (G : GenuineEvenSourceNC C hk S) (hC : C.Lstar = W.Lstar)
    (hcomp : CompanionLeaf W) (hbranch : ¬ W.OddEmptyUnit) :
    AddressGenuine.EvenReading W D (RevGen S G.r) := by
  obtain ⟨_, _, _, _, _, _, _, _, hLk⟩ := hcomp hbranch
  refine ⟨padicValRat 2 (W.Lstar W.kfin), fun U hgood hU => ?_⟩
  obtain ⟨hn, he⟩ := lstar_eq_of_revGenNC G hC hLk U (fun p hp => (hgood p hp).1) hU
  exact ⟨hn, he.le⟩

end ZInQ.Manuscript.RC.EvenReading
