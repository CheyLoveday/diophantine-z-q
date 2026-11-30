import ZInQKernel.Contrib.OneProof.GaloisTpRealEll

/-! # Field-level forms of the real-level exports for the six-term construction

The exports of `GaloisTpRealEll`, stated from the individual hypotheses they use: `ℓ ≠ 0`, the pinned level, `h ≠ 0`,
Milne 8.1 for the twist and the Weil pairing data of the twist (the fields `hℓ`, `hh`, `hM`, `ep` of the six-term
hypothesis structures), together with `hM81`, so that they apply to any packaging of the six-term hypotheses:

* `TpReal.realCoords_ellS`: real coordinates on the tower of `E_h` over `K_S`, `S = ellS N h U`, for either sign
  of `h`;
* `TpReal.tp_equiv_ellS`: `T_p = lim H⁰(G_ℝ, E_h[2ⁿ]) ≃ ℤ₂` sending a spanning generator to `1`, for every
  `invv`, `invR` and finiteness proof;
* `TpReal.natCard_HR0_ellS`: `#H⁰(G_ℝ, E_h[2ⁿ⁺¹]) = 2ⁿ⁺²` for every `invv`, `invR`.
-/

set_option autoImplicit false

open CategoryTheory ZInQ.Contrib.HochschildSerre ZInQ.Manuscript.RC.Even ZInQ.Contrib.CloudB3RC53

noncomputable section

namespace ZInQ.Contrib.GaloisPT.TpReal

open ZInQ.Contrib.GaloisPT

variable {ℓ N : ℕ} {h : ℤ} {U : Finset ℕ} [(ellE ℓ h).IsElliptic]

omit [(ellE ℓ h).IsElliptic] in
/-- Good reduction of `E_ℓ` outside `ellS N h U` (from the twist by `1`). -/
theorem hgood_ecurve_ellS (hℓ : ℓ ≠ 0) (hNp : EllPinnedN ℓ N) (p : ℕ) (hp : Nat.Prime p)
    (hpS : p ∉ ellS N h U) : padicValRat p (Ecurve ℓ).Δ = 0 := by
  have hsub : p ∉ ellS N 1 ∅ := by
    intro hmem
    apply hpS
    simp only [ellS, activePrimes, Int.natAbs_one, Nat.primeFactors_one, Finset.filter_empty,
      Finset.empty_union, Finset.union_empty] at hmem
    exact Finset.mem_union_right _ hmem
  have h1 := hgood_ell hℓ hNp (h := 1) one_ne_zero ∅ p hp hsub
  rwa [ExpStar.routeA_qtwist_Δ, Int.cast_one, one_pow, one_mul] at h1

/-- A square root of `h` in `Q̄`. -/
theorem exists_sqrt_of_ne_zero (hh : h ≠ 0) :
    ∃ s : ZInQ.Contrib.K16CoeffSheaf.Qb, s ^ 2 = ((h : ℚ) : ZInQ.Contrib.K16CoeffSheaf.Qb) ∧ s ≠ 0 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((h : ℚ) : ZInQ.Contrib.K16CoeffSheaf.Qb) two_pos
  refine ⟨s, hs, fun h0 => hh ?_⟩
  rw [h0, zero_pow two_ne_zero] at hs
  exact_mod_cast hs.symm

/-- `E_ℓ` is elliptic (`ℓ ≠ 0`). -/
theorem ecurve_isElliptic_of_ne_zero (hℓ : ℓ ≠ 0) : (Ecurve ℓ).IsElliptic := by
  have : NeZero ℓ := ⟨hℓ⟩
  exact ecurveZ_map ℓ ▸ ecurveZ_isElliptic (ℓ := ℓ)

/-- The twist-transport data at `ellS N h U`, from the individual hypotheses. -/
def twistDataEllS [(Ecurve ℓ).IsElliptic] (hℓ : ℓ ≠ 0) (hNp : EllPinnedN ℓ N) (hh : h ≠ 0)
    (hM : MilneEC2Prop81C (ellE ℓ h) (ellS N h U)) (hM81 : MilneEC2Prop81All) :
    TwistData (ellS N h U) ℓ h where
  hM := hM81 (Ecurve ℓ) (ellS N h U)
  W := ecurveZ ℓ
  hW := ecurveZ_map ℓ
  hM' := hM
  W' := ecurveTwistZ ℓ h
  hW' := ecurveTwistZ_map ℓ h
  h2 := two_mem_ellS hNp.ne_zero h U
  hgood := hgood_ecurve_ellS hℓ hNp
  hgood' := hgood_ell hℓ hNp hh U
  s := Classical.choose (exists_sqrt_of_ne_zero hh)
  hs := (Classical.choose_spec (exists_sqrt_of_ne_zero hh)).1
  hs0 := (Classical.choose_spec (exists_sqrt_of_ne_zero hh)).2

/-- **Real coordinates on the tower of `E_h` over `K_S`**, `S = ellS N h U`, for either sign of `h`, from the
individual hypotheses. -/
theorem realCoords_ellS (hℓ : ℓ ≠ 0) (hNp : EllPinnedN ℓ N) (hh : h ≠ 0)
    (hM : MilneEC2Prop81C (ellE ℓ h) (ellS N h U))
    (ep : (n : ℕ) → WeilPairingData (ellS N h U) (ellE ℓ h) n) (hM81 : MilneEC2Prop81All) :
    Nonempty (RealCoords (ellS N h U) (ellE ℓ h)) := by
  have := ecurve_isElliptic_of_ne_zero hℓ
  obtain ⟨C⟩ := exists_realCoords_ecurve (S := ellS N h U) (ℓ := ℓ) (twistDataEllS hℓ hNp hh hM hM81).hM
    (twistDataEllS hℓ hNp hh hM hM81).W (twistDataEllS hℓ hNp hh hM hM81).hW
    (twistDataEllS hℓ hNp hh hM hM81).h2 (twistDataEllS hℓ hNp hh hM hM81).hgood
    (fun n _ => (twistDataEllS hℓ hNp hh hM hM81).untwistWP n (ep n))
  exact ⟨C.twist (twistDataEllS hℓ hNp hh hM hM81)⟩

/-- **`#H⁰(G_ℝ, E_h[2ⁿ⁺¹]) = 2ⁿ⁺²`** at every level, for every `invv`, `invR`. -/
theorem natCard_HR0_ellS (hℓ : ℓ ≠ 0) (hNp : EllPinnedN ℓ N) (hh : h ≠ 0)
    (hM : MilneEC2Prop81C (ellE ℓ h) (ellS N h U))
    (ep : (n : ℕ) → WeilPairingData (ellS N h U) (ellE ℓ h) n) (hM81 : MilneEC2Prop81All)
    (invv : (v : placesS (ellS N h U)) → Abelian.Ext (trivialZDisc (GvS (ellS N h U) v))
      ((pullbackDisc (φvS (ellS N h U) v)).obj (μS (ellS N h U))) 2 →+ Λ₂)
    (invR : Abelian.Ext (trivialZDisc ↥(HrealS (ellS N h U)))
      ((pullbackDisc (subgroupIncl (HrealS (ellS N h U)))).obj (μS (ellS N h U))) 2 →+ Λ₂) (n : ℕ) :
    Nat.card ((gsDataS (ellS N h U) invv invR).HR 0 ((gsTowerS (ellS N h U) (ellE ℓ h) invv invR).A (n + 1))) =
      2 ^ (n + 2) := by
  obtain ⟨C⟩ := realCoords_ellS hℓ hNp hh hM ep hM81
  exact C.natCard_HR0 invv invR n

/-- **`T_p ≃ ℤ₂`**, sending a spanning generator to `1`, for every `invv`, `invR` and finiteness proof. -/
theorem tp_equiv_ellS (hℓ : ℓ ≠ 0) (hNp : EllPinnedN ℓ N) (hh : h ≠ 0)
    (hM : MilneEC2Prop81C (ellE ℓ h) (ellS N h U))
    (ep : (n : ℕ) → WeilPairingData (ellS N h U) (ellE ℓ h) n) (hM81 : MilneEC2Prop81All)
    (invv : (v : placesS (ellS N h U)) → Abelian.Ext (trivialZDisc (GvS (ellS N h U) v))
      ((pullbackDisc (φvS (ellS N h U) v)).obj (μS (ellS N h U))) 2 →+ Λ₂)
    (invR : Abelian.Ext (trivialZDisc ↥(HrealS (ellS N h U)))
      ((pullbackDisc (subgroupIncl (HrealS (ellS N h U)))).obj (μS (ellS N h U))) 2 →+ Λ₂)
    (h3 : (gsDataS (ellS N h U) invv invR).FiniteCohReal) :
    ∃ t₀ : ((gsTowerS (ellS N h U) (ellE ℓ h) invv invR).sysHR 0 h3).L, ℤ_[2] ∙ t₀ = ⊤ ∧
      ∃ e : ((gsTowerS (ellS N h U) (ellE ℓ h) invv invR).sysHR 0 h3).L ≃ₗ[ℤ_[2]] ℤ_[2], e t₀ = 1 := by
  obtain ⟨C⟩ := realCoords_ellS hℓ hNp hh hM ep hM81
  obtain ⟨t₀, hspan, -, e, he⟩ := C.tp_equiv invv invR h3
  exact ⟨t₀, hspan, e, he⟩

end ZInQ.Contrib.GaloisPT.TpReal
