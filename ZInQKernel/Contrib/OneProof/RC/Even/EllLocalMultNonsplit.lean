import ZInQKernel.Contrib.OneProof.HRankV1.LocalMult

/-!
# The unramified quadratic character of `ℚ₃` and `LocalMult` at a non-split prime `3`

`deltaThree : G_{ℚ₃} → {±1}` is `σ ↦ σ(i)/i` for a square root `i` of `−1` in `ℚ̄₃`. It is
continuous (its kernel is the fixing subgroup of `ℚ₃(i)`, open in the Krull topology), trivial on
inertia, and `−1` at every local arithmetic Frobenius (because `σ(i) ≡ i`, resp. `σ(i) ≡ i³ = −i`,
and `‖2i‖ = 1`). So it is the unramified non-trivial quadratic character, the `δ` of R2
(`DDTProp212a`, Darmon–Diamond–Taylor Prop. 2.12 (a)) in the non-split case.

`localMult_nonsplit_three` is HRankV1's `localMult_holds` at a prime `3` of non-split
multiplicative reduction: the local conductor is `1`, and the comparison of traces at a Frobenius,
now `−(p + 1)`, gives `c = −1`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.LocalMultNonsplit

open PkgI4 LadicCond ZInQ.Manuscript.PoleS12.HRankTwist.Local
open ZInQ.Manuscript.PoleS12.HRankV1 ZInQ.Manuscript.PoleS12.HRankV1.LocalMult

/-- A square root of `−1` in `ℚ̄₃`. -/
def iThree : PadicAlgCl 3 := Classical.choose (IsAlgClosed.isSquare (-1 : PadicAlgCl 3))

theorem iThree_mul_self : iThree * iThree = -1 :=
  (Classical.choose_spec (IsAlgClosed.isSquare (-1 : PadicAlgCl 3))).symm

theorem norm_iThree : ‖iThree‖ = 1 := by
  have h := congrArg norm iThree_mul_self
  rw [norm_mul, norm_neg, norm_one] at h
  nlinarith [norm_nonneg iThree]

theorem norm_two_three : ‖(2 : PadicAlgCl 3)‖ = 1 := by
  have h : (2 : PadicAlgCl 3) = algebraMap ℚ_[3] (PadicAlgCl 3) ((2 : ℕ) : ℚ_[3]) := by
    rw [map_natCast]
    norm_num
  rw [h, PadicAlgCl.norm_extends, Padic.norm_natCast_eq_one_iff]
  norm_num

theorem norm_two_mul_iThree : ‖2 * iThree‖ = 1 := by
  rw [norm_mul, norm_two_three, norm_iThree, one_mul]

theorem iThree_ne_neg : iThree ≠ -iThree := by
  intro h
  have h2 : 2 * iThree = 0 := by linear_combination h
  have := norm_two_mul_iThree
  rw [h2, norm_zero] at this
  exact zero_ne_one this

theorem apply_iThree (σ : GQp 3) : σ iThree = iThree ∨ σ iThree = -iThree := by
  have h : σ iThree * σ iThree = iThree * iThree := by
    rw [← map_mul, iThree_mul_self, map_neg, map_one]
  have h' : (σ iThree - iThree) * (σ iThree + iThree) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h' with h0 | h0
  · exact Or.inl (sub_eq_zero.mp h0)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h0)

open Classical in
/-- The unramified quadratic character of `ℚ₃`: `σ ↦ σ(i)/i`. -/
def deltaThree : GQp 3 →* ℤˣ where
  toFun σ := if σ iThree = iThree then 1 else -1
  map_one' := by simp
  map_mul' σ τ := by
    have hne : -iThree ≠ iThree := fun h => iThree_ne_neg h.symm
    rw [AlgEquiv.mul_apply]
    rcases apply_iThree τ with hτ | hτ <;> rcases apply_iThree σ with hσ | hσ <;>
      simp [hτ, hσ, hne, map_neg]

open Classical in
theorem deltaThree_apply (σ : GQp 3) :
    deltaThree σ = if σ iThree = iThree then 1 else -1 := rfl

/-- `σ` fixes `ℚ₃(i)` exactly when it fixes `i`. -/
theorem mem_fixingSubgroup_iff_apply (σ : GQp 3) :
    σ ∈ (IntermediateField.adjoin ℚ_[3] {iThree}).fixingSubgroup ↔ σ iThree = iThree := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun h => h _ (IntermediateField.mem_adjoin_simple_self ℚ_[3] iThree), fun h => ?_⟩
  have hst : σ ∈ MulAction.stabilizer (GQp 3) iThree := h
  have hle : (IntermediateField.adjoin ℚ_[3] {iThree}) ≤
      IntermediateField.fixedField (Subgroup.zpowers σ) := by
    rw [IntermediateField.adjoin_simple_le_iff, IntermediateField.mem_fixedField_iff]
    intro f hf
    exact (Subgroup.zpowers_le.mpr hst) hf
  intro x hx
  exact (IntermediateField.mem_fixedField_iff _ x).mp (hle hx) σ (Subgroup.mem_zpowers σ)

open Classical in
theorem continuous_deltaThree : Continuous deltaThree := by
  have hint : IsIntegral ℚ_[3] iThree := by
    refine ⟨Polynomial.X ^ 2 + 1, Polynomial.monic_X_pow_add_C 1 (by norm_num), ?_⟩
    simp [pow_two, iThree_mul_self]
  have : FiniteDimensional ℚ_[3] (IntermediateField.adjoin ℚ_[3] {iThree}) :=
    IntermediateField.adjoin.finiteDimensional hint
  set H := (IntermediateField.adjoin ℚ_[3] {iThree}).fixingSubgroup
  have hH : IsOpen (H : Set (GQp 3)) := IntermediateField.fixingSubgroup_isOpen _
  have hHc : IsOpen ((H : Set (GQp 3))ᶜ) := (Subgroup.isClosed_of_isOpen H hH).isOpen_compl
  rw [continuous_discrete_rng]
  intro b
  have hne : (1 : ℤˣ) ≠ -1 := by decide
  by_cases hb1 : b = 1
  · subst hb1
    convert hH using 1
    ext σ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, deltaThree_apply, SetLike.mem_coe]
    rw [mem_fixingSubgroup_iff_apply]
    split_ifs with h
    · simp [h]
    · simp [h, hne.symm]
  · by_cases hbm : b = -1
    · subst hbm
      convert hHc using 1
      ext σ
      simp only [Set.mem_preimage, Set.mem_singleton_iff, deltaThree_apply, Set.mem_compl_iff,
        SetLike.mem_coe]
      rw [mem_fixingSubgroup_iff_apply]
      split_ifs with h
      · simp [h, hne]
      · simp [h]
    · convert isOpen_empty using 1
      ext σ
      simp only [Set.mem_preimage, Set.mem_singleton_iff, deltaThree_apply, Set.mem_empty_iff_false,
        iff_false]
      split_ifs
      · exact fun h => hb1 h.symm
      · exact fun h => hbm h.symm

theorem deltaThree_inertia : ∀ σ ∈ (inertiaSet : Set (GQp 3)), deltaThree σ = 1 := by
  intro σ hσ
  rw [deltaThree_apply]
  rcases apply_iThree σ with h | h
  · rw [ite_eq_left h]
  · exfalso
    have hlt := hσ iThree norm_iThree.le
    rw [h, show -iThree - iThree = -(2 * iThree) by ring, norm_neg, norm_two_mul_iThree] at hlt
    exact lt_irrefl _ hlt

theorem deltaThree_frob (σ : GQp 3) (hσ : IsLocalArithFrob 3 σ) : deltaThree σ = -1 := by
  rw [deltaThree_apply]
  rcases apply_iThree σ with h | h
  · exfalso
    have hlt := hσ iThree norm_iThree.le
    have hi3 : iThree ^ 3 = -iThree := by
      rw [pow_succ, pow_two, iThree_mul_self]
      ring
    rw [h, hi3, show iThree - -iThree = 2 * iThree by ring, norm_two_mul_iThree] at hlt
    exact lt_irrefl _ hlt
  · rw [ite_eq_right (fun h' : σ iThree = iThree => iThree_ne_neg (h'.symm.trans h))]

/-- **`LocalMult` at a prime `3` of non-split multiplicative reduction.** From R2
(`DDTProp212a`, its non-split case with `δ = deltaThree`), `CyclotomicLocal`,
`LocalFrobeniusExists` and `TateRepExists`: the local conductor of `ρ_E` at `3` is `1`, and for
`ρ` conjugate to `ρ_E` with a local form `(χ ε ∗; 0 χ)`, `χ` unramified with value `c` at every
local arithmetic Frobenius, `c = −1`. -/
theorem localMult_nonsplit_three (hR2 : DDTProp212a) (hCyc : CyclotomicLocal)
    (hFrob : LocalFrobeniusExists) (hTate : TateRepExists)
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hm : (E.baseChange ℚ_[3]).HasMultiplicativeReduction ℤ_[3])
    (hns : ¬ (E.baseChange ℚ_[3]).HasSplitMultiplicativeReduction ℤ_[3])
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓp : ℓ ≠ 3) (ρE : GaloisRep ℓ 2) (hρE : IsTateRep E ℓ ρE) :
    localCond (ρE.restrictLocal 3) = 1 ∧
      ∀ (ρ : GaloisRep ℓ 2) (h : GL (Fin 2) (PadicAlgCl ℓ)),
        (∀ σ : GQ, ρ.toHom σ = h * ρE.toHom σ * h⁻¹) →
        ∀ (c : PadicAlgCl ℓ) (χ : GQp 3 →* (PadicAlgCl ℓ)ˣ), Continuous χ →
          (∀ σ ∈ (inertiaSet : Set (GQp 3)), χ σ = 1) →
          (∀ σ : GQp 3, IsLocalArithFrob 3 σ → (χ σ : PadicAlgCl ℓ) = c) →
          (∃ g : GL (Fin 2) (PadicAlgCl ℓ), ∀ σ : GQp 3, ∃ c' : PadicAlgCl ℓ,
            ((g * ρ.restrictLocal 3 σ * g⁻¹ : GL (Fin 2) (PadicAlgCl ℓ)) :
                Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) =
              !![(χ σ : PadicAlgCl ℓ) * algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) (epsLocal 3 ℓ σ), c';
                0, (χ σ : PadicAlgCl ℓ)]) →
          c = -1 := by
  obtain ⟨σF, hσF⟩ := hFrob 3
  have hδne : deltaThree ≠ 1 := by
    intro h
    have h1 := deltaThree_frob σF hσF
    rw [h, MonoidHom.one_apply] at h1
    exact absurd h1 (by decide)
  obtain ⟨ρ', hρ'T, hρ'⟩ := (hTate E ℓ).2.2 ρE hρE 3
  obtain ⟨⟨g₀, hg₀⟩, hcond⟩ := hR2 E 3 hm deltaThree continuous_deltaThree deltaThree_inertia
    (fun h => absurd h hns) (fun _ => hδne) ℓ ρ' hρ'T
  refine ⟨?_, ?_⟩
  · rw [localCond_map_eq (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) ρ' (ρE.restrictLocal 3) hρ']
    exact hcond hℓp
  · rintro ρ h hconj c χ - - hχF ⟨g, hg⟩
    have hε : epsLocal 3 ℓ σF = 3 := (hCyc 3 ℓ (Ne.symm hℓp)).2 σF hσF
    obtain ⟨c₀, hc₀⟩ := hg₀ σF
    have hδF : ((deltaThree σF : ℤ) : ℚ_[ℓ]) = -1 := by
      rw [deltaThree_frob σF hσF]
      simp
    have htr' : Matrix.trace (ρ' σF : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) = -(3 + 1) := by
      rw [← trace_conj g₀ (ρ' σF), hc₀, hδF, Matrix.trace_smul, Matrix.trace_fin_two_of, hε]
      simp
    have htrE : Matrix.trace (ρE.restrictLocal 3 σF : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) =
        -(3 + 1) := by
      have hmap := congrArg (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) htr'
      rw [Matrix.trace_fin_two] at hmap
      rw [hρ' σF, Matrix.trace_fin_two, Matrix.map_apply, Matrix.map_apply, ← map_add, hmap]
      simp only [map_neg, map_add, map_one]
      rw [map_ofNat]
    have htrρ : Matrix.trace (ρ.restrictLocal 3 σF : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) =
        -(3 + 1) := by
      have hc : ρ.restrictLocal 3 σF = h * ρE.restrictLocal 3 σF * h⁻¹ := hconj (decomp 3 σF)
      rw [hc, trace_conj, htrE]
    obtain ⟨c', hc'⟩ := hg σF
    have hform := congrArg Matrix.trace hc'
    rw [trace_conj, htrρ, Matrix.trace_fin_two_of, hχF σF hσF, hε] at hform
    have h4 : (3 : PadicAlgCl ℓ) + 1 ≠ 0 := by
      have : ((4 : ℕ) : PadicAlgCl ℓ) ≠ 0 := Nat.cast_ne_zero.mpr (by norm_num)
      convert this using 1
      norm_num
    have hc1 : (c + 1) * ((3 : PadicAlgCl ℓ) + 1) = 0 := by
      simp only [map_ofNat] at hform
      linear_combination -hform
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 hc1).resolve_right h4)

end ZInQ.Manuscript.RC.Even.LocalMultNonsplit
