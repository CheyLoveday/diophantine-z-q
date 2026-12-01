import ZInQKernel.Contrib.OneProof.MsKSplit.Packet
import ZInQKernel.Contrib.OneProof.DSCoeffExt
import Mathlib

/-!
# Lane N4-KSPLIT: a field isomorphism `\bar ℚ_2 ≃ ℂ`

Lane N4-KSPLIT, coefficient place. The algebraic closure `Ω = PadicAlgCl 2` of `ℚ₂` (with the
spectral norm) is an algebraically closed field of characteristic zero and of cardinality the
continuum (PROVED: `mk_padicAlgCl`, from the density of `ℚ` in `ℚ₂`, a perfect complete metric
space injection of the Cantor space, and algebraicity). Hence it is isomorphic to `ℂ` as a field
(`omegaIso`, PROVED: transcendence bases over `ℚ` of equal cardinality,
`IsAlgClosed.equivOfTranscendenceBasis`). This isomorphism transports the `2`-adic place of `Ω` to
`ℂ`; the coefficient valuation ring of the lane is its valuation ring (`KSplit.Interface`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Ms2Constituents.KSplit

open Cardinal

instance fact_prime_two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- A first-countable Hausdorff space with a dense subset `D` has at most `#(ℕ → D)` points
(PROVED: every point is the limit of a sequence in `D`, and limits are unique). -/
theorem mk_le_of_dense {X : Type} [TopologicalSpace X] [FrechetUrysohnSpace X] [T2Space X]
    {D : Set X} (hD : Dense D) : #X ≤ #(ℕ → D) := by
  have h : ∀ x : X, ∃ u : ℕ → D, Filter.Tendsto (fun n => (u n : X)) Filter.atTop (nhds x) := by
    intro x
    obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.1 (hD x)
    exact ⟨fun n => ⟨u n, hu n⟩, ht⟩
  choose u hu using h
  refine mk_le_of_injective (f := u) fun x y hxy => ?_
  have h2 := hu y
  rw [← hxy] at h2
  exact tendsto_nhds_unique (hu x) h2

theorem mk_nat_arrow (β : Type) : #(ℕ → β) = #β ^ ℵ₀ := by
  rw [← power_def, mk_nat]

/-- `#ℚ₂ ≤ 𝔠` (PROVED). -/
theorem mk_padic_le : #ℚ_[2] ≤ 𝔠 := by
  refine (mk_le_of_dense (Padic.denseRange_ratCast 2)).trans ?_
  rw [mk_nat_arrow]
  calc #(Set.range (Rat.cast : ℚ → ℚ_[2])) ^ ℵ₀ ≤ ℵ₀ ^ ℵ₀ :=
        power_le_power_right (mk_range_le.trans mkRat.le)
    _ = 𝔠 := by rw [power_self_eq le_rfl, two_power_aleph0]

/-- `𝔠 ≤ #ℚ₂` (PROVED: `ℚ₂` is a perfect complete metric space). -/
theorem continuum_le_mk_padic : 𝔠 ≤ #ℚ_[2] := by
  have hperf : Perfect (Set.univ : Set ℚ_[2]) :=
    ⟨isClosed_univ, fun x _ => by
      change (nhdsWithin x {x}ᶜ ⊓ Filter.principal Set.univ).NeBot
      rw [Filter.principal_univ, inf_top_eq]
      exact NormedField.nhdsNE_neBot x⟩
  obtain ⟨f, -, -, hf⟩ := hperf.exists_nat_bool_injection Set.univ_nonempty
  calc 𝔠 = #(ℕ → Bool) := by rw [mk_nat_arrow, mk_bool, two_power_aleph0]
    _ ≤ #ℚ_[2] := mk_le_of_injective hf

/-- **`#(PadicAlgCl 2) = 𝔠`** (PROVED). -/
theorem mk_padicAlgCl : #(PadicAlgCl 2) = 𝔠 := by
  refine le_antisymm ?_ ?_
  · have : Algebra.IsAlgebraic ℚ_[2] (PadicAlgCl 2) := PadicAlgCl.isAlgebraic 2
    have : FaithfulSMul ℚ_[2] (PadicAlgCl 2) :=
      (faithfulSMul_iff_algebraMap_injective ℚ_[2] (PadicAlgCl 2)).2
        (algebraMap ℚ_[2] (PadicAlgCl 2)).injective
    have : Module.IsTorsionFree ℚ_[2] (PadicAlgCl 2) :=
      FaithfulSMul.to_isTorsionFree ℚ_[2] (PadicAlgCl 2)
    refine (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[2] (PadicAlgCl 2)).trans ?_
    exact max_le mk_padic_le aleph0_lt_continuum.le
  · exact continuum_le_mk_padic.trans
      (mk_le_of_injective (algebraMap ℚ_[2] (PadicAlgCl 2)).injective)

/-- **A field isomorphism `\bar ℚ_2 ≃ ℂ` exists** (PROVED). -/
theorem exists_omegaIso : Nonempty (PadicAlgCl 2 ≃+* ℂ) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ (PadicAlgCl 2)
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis ℚ ℂ
  have h1 := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs mkRat.le
    (by rw [mk_padicAlgCl]; exact aleph0_lt_continuum)
  have h2 := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht mkRat.le
    (by rw [mk_complex]; exact aleph0_lt_continuum)
  obtain ⟨e⟩ := Cardinal.eq.1 (h1.symm.trans (mk_padicAlgCl.trans (mk_complex.symm.trans h2)))
  exact ⟨IsAlgClosed.equivOfTranscendenceBasis _ _ e hs ht⟩

/-- **The chosen field isomorphism `\bar ℚ_2 ≃ ℂ`.** -/
def omegaIso : PadicAlgCl 2 ≃+* ℂ := Classical.choice exists_omegaIso

end ZInQ.Manuscript.RC.Ms2Constituents.KSplit
