import ZInQKernel.Contrib.OneProof.Ms6Final.EmptyChain.Producer
import ZInQKernel.Contrib.OneProof.Ms7E11.ArtinConj

/-!
# The producer argument `hconj`, proved

The producer `EmptyChain.coreFamily6_ofGaps` takes the argument

`hconj : ∀ ℓ h (hadm : Adm ℓ) F (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).kfin F),
  MovingConjInversion (coreCharK hc)`.

This file proves it with no hypothesis (`hconj_proved`). The coefficient field of `coreCharK hc`
is `ℚ(√k)` for `k = kfin`, of degree `1` or `2` over `ℚ` (`finrank_coreCoefK_eq_one_or_two`).

* Degree `2`: the Galois-side bridge `RingClassArtinConjCompat` holds at every stage
  (`ringClassArtinConjCompat_of_finrank_eq_two`, from `artinConjCompat_ringClass`), and with the
  inversion of `Pic(ℤ + r𝒪_K)` it gives `MovingConjInversion`
  (`movingConjInversion_of_finrank_eq_two`; the argument of the conjugation adapter).
* Degree `1`: the field has no ring automorphism other than the identity, so the condition
  `κ ≠ 1` of `MovingConjInversion` is never met (`movingConjInversion_of_finrank_eq_one`).
-/

noncomputable section

open NumberField IsDedekindDomain

namespace ZInQ.Contrib.OneProof.Ms7E11

/-! ### The bridge at the tree's objects -/

/-- **The Galois-side bridge for a genuine family moving character** (the statement of the
conjugation adapter): at every stage `i` and every actual conjugation `Cc` of `K` over the moving
support with `κ ≠ 1`, the ring-class Artin isomorphism `Pic(ℤ + r_i 𝒪_K) ≃* Gal(H_{r_i}/K)`
intertwines conjugation of classes by `κ` with `σ ↦ τ σ τ⁻¹` on `G_{K,S_{r_i}}`, through the
restriction to `H_{r_i}`. -/
def RingClassArtinConjCompat {ℓ : ℕ}
    {C : ZInQ.Manuscript.RC.Wiring.TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)}
    {F : ZInQ.Manuscript.RC.Family}
    (G : ZInQ.Manuscript.RC.Wiring.GenuineFamilyMovingCharacter C.K ℓ F.Q) : Prop :=
  ∀ (i : ℕ) (Cc : ZInQ.Manuscript.RC.CoefModules.ActualConj C.K (G.C.Sr (G.r i))),
    Cc.κ ≠ RingEquiv.refl C.K →
      Ms7E8.ArtinConjCompat
        (ZInQ.Contrib.CloudB3E1RingClass.ringClassOrder (K := C.K) (max (G.r i) 1)
          (ZInQ.Contrib.CloudB3E1RingClass.max_one_ne_zero (G.r i))).toSubalgebra
        (RingEquiv.toRatAlgEquiv Cc.κ)
        (Ms7E8.ringClassOrder_image_eq (K := C.K) (max (G.r i) 1)
          (ZInQ.Contrib.CloudB3E1RingClass.max_one_ne_zero (G.r i))
          (RingEquiv.toRatAlgEquiv Cc.κ))
        (ZInQ.Contrib.CloudB3E1RingClass.ringClassPicEquiv (max (G.r i) 1)
          (ZInQ.Contrib.CloudB3E1RingClass.max_one_ne_zero (G.r i)) (G.C.Sr (G.r i))
          (G.C.hSr (G.r i))).toMonoidHom
        (ZInQ.Contrib.CloudB3E1RingClass.ringClassRes (max (G.r i) 1)
          (ZInQ.Contrib.CloudB3E1RingClass.max_one_ne_zero (G.r i)) (G.C.Sr (G.r i))
          (G.C.hSr (G.r i)))
        Cc.conj

/-- **The bridge holds for a quadratic coefficient field.** -/
theorem ringClassArtinConjCompat_of_finrank_eq_two {ℓ : ℕ}
    {C : ZInQ.Manuscript.RC.Wiring.TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)}
    {F : ZInQ.Manuscript.RC.Family}
    (G : ZInQ.Manuscript.RC.Wiring.GenuineFamilyMovingCharacter C.K ℓ F.Q)
    (hK : Module.finrank ℚ C.K = 2) : RingClassArtinConjCompat G :=
  fun i Cc hκ => artinConjCompat_ringClass hK (max (G.r i) 1)
    (ZInQ.Contrib.CloudB3E1RingClass.max_one_ne_zero (G.r i)) (G.C.Sr (G.r i))
    (G.C.hSr (G.r i)) Cc hκ

/-- **`MovingConjInversion G` for a quadratic coefficient field.** -/
theorem movingConjInversion_of_finrank_eq_two {ℓ : ℕ}
    {C : ZInQ.Manuscript.RC.Wiring.TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)}
    {F : ZInQ.Manuscript.RC.Family}
    (G : ZInQ.Manuscript.RC.Wiring.GenuineFamilyMovingCharacter C.K ℓ F.Q)
    (hK : Module.finrank ℚ C.K = 2) :
    ZInQ.Contrib.OneProof.Ms4Address.MovingConjInversion G := by
  intro i Cc hκ σ
  have : Module.Finite ℤ (ZInQ.Contrib.CloudB3E1RingClass.ringClassOrder (K := C.K)
      (max (G.r i) 1) (ZInQ.Contrib.CloudB3E1RingClass.max_one_ne_zero (G.r i))).toSubalgebra :=
    (ZInQ.Contrib.CloudB3E1RingClass.ringClassOrder (K := C.K) (max (G.r i) 1)
      (ZInQ.Contrib.CloudB3E1RingClass.max_one_ne_zero (G.r i))).finite
  exact Ms7E8.psi_conj_eq_inv
    (ZInQ.Contrib.CloudB3E1RingClass.ringClassOrder (K := C.K) (max (G.r i) 1)
      (ZInQ.Contrib.CloudB3E1RingClass.max_one_ne_zero (G.r i))).toSubalgebra
    (RingEquiv.toRatAlgEquiv Cc.κ) hK (Ms7E8.toRatAlgEquiv_ne_one Cc.κ hκ)
    (Ms7E8.ringClassOrder_image_eq (K := C.K) (max (G.r i) 1)
      (ZInQ.Contrib.CloudB3E1RingClass.max_one_ne_zero (G.r i)) (RingEquiv.toRatAlgEquiv Cc.κ))
    (ZInQ.Contrib.CloudB3E1RingClass.ringClassPicEquiv (max (G.r i) 1)
      (ZInQ.Contrib.CloudB3E1RingClass.max_one_ne_zero (G.r i)) (G.C.Sr (G.r i))
      (G.C.hSr (G.r i))).toMonoidHom
    (ZInQ.Contrib.CloudB3E1RingClass.ringClassPicEquiv (max (G.r i) 1)
      (ZInQ.Contrib.CloudB3E1RingClass.max_one_ne_zero (G.r i)) (G.C.Sr (G.r i))
      (G.C.hSr (G.r i))).surjective
    (ZInQ.Contrib.CloudB3E1RingClass.ringClassRes (max (G.r i) 1)
      (ZInQ.Contrib.CloudB3E1RingClass.max_one_ne_zero (G.r i)) (G.C.Sr (G.r i))
      (G.C.hSr (G.r i)))
    Cc.conj (ringClassArtinConjCompat_of_finrank_eq_two G hK i Cc hκ) (G.ξ₀ i) σ

/-! ### The degenerate case `K = ℚ` -/

/-- A field of degree one over `ℚ` has no ring automorphism other than the identity. -/
theorem ringEquiv_eq_refl_of_finrank_eq_one {K : Type*} [Field K] [CharZero K]
    (h : Module.finrank ℚ K = 1) (κ : K ≃+* K) : κ = RingEquiv.refl K := by
  ext x
  have hx : x ∈ (⊥ : Subalgebra ℚ K) := by
    rw [Subalgebra.bot_eq_top_of_finrank_eq_one h]
    exact Algebra.mem_top
  obtain ⟨q, rfl⟩ := Algebra.mem_bot.mp hx
  rw [eq_ratCast, map_ratCast]
  rfl

/-- **`MovingConjInversion G` for a coefficient field of degree one**: vacuous. -/
theorem movingConjInversion_of_finrank_eq_one {ℓ : ℕ}
    {C : ZInQ.Manuscript.RC.Wiring.TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)}
    {F : ZInQ.Manuscript.RC.Family}
    (G : ZInQ.Manuscript.RC.Wiring.GenuineFamilyMovingCharacter C.K ℓ F.Q)
    (hK : Module.finrank ℚ C.K = 1) :
    ZInQ.Contrib.OneProof.Ms4Address.MovingConjInversion G :=
  fun _ Cc hκ _ => absurd (ringEquiv_eq_refl_of_finrank_eq_one hK Cc.κ) hκ

/-! ### The degree of the coefficient field on the path -/

/-- `ℚ(s)` has degree at most two when `s² ∈ ℚ`. -/
theorem finrank_adjoin_sqrt_le_two {L : Type*} [Field L] [Algebra ℚ L] (s : L) (k : ℚ)
    (hs : s ^ 2 = algebraMap ℚ L k) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ {s}) ≤ 2 := by
  have hmon : (Polynomial.X ^ 2 - Polynomial.C k).Monic :=
    Polynomial.monic_X_pow_sub_C k two_ne_zero
  have hroot : Polynomial.aeval s (Polynomial.X ^ 2 - Polynomial.C k) = 0 := by
    simp [hs]
  have hint : IsIntegral ℚ s := ⟨_, hmon, hroot⟩
  rw [IntermediateField.adjoin.finrank hint]
  calc (minpoly ℚ s).natDegree ≤ (Polynomial.X ^ 2 - Polynomial.C k).natDegree :=
        Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ s hroot) hmon.ne_zero
    _ = 2 := Polynomial.natDegree_X_pow_sub_C

/-- **The coefficient field of the cores has degree one or two over `ℚ`.** -/
theorem finrank_coreCoefK_eq_one_or_two
    (D₀ : (ℓ : ℕ) → ℤ → ZInQ.Manuscript.RC.Wiring.WData ℓ) (kSel : ℕ → ℤ → ℤ)
    (ℓ : ℕ) (h : ℤ) (hℓ : 0 < ℓ) :
    Module.finrank ℚ (ZInQ.Contrib.OneProof.Ms6Final.EmptyChain.coreCoefK D₀ kSel ℓ h hℓ).K = 1 ∨
      Module.finrank ℚ
        (ZInQ.Contrib.OneProof.Ms6Final.EmptyChain.coreCoefK D₀ kSel ℓ h hℓ).K = 2 := by
  have hle : Module.finrank ℚ
      (ZInQ.Contrib.OneProof.Ms6Final.EmptyChain.coreCoefK D₀ kSel ℓ h hℓ).K ≤ 2 :=
    finrank_adjoin_sqrt_le_two _ _ (ZInQ.Contrib.OneProof.GenuineSelmerW.sqrtQbar_sq _)
  have hpos : 0 < Module.finrank ℚ
      (ZInQ.Contrib.OneProof.Ms6Final.EmptyChain.coreCoefK D₀ kSel ℓ h hℓ).K :=
    Module.finrank_pos
  omega

/-! ### The producer argument -/

/-- **The producer argument `hconj`** of `EmptyChain.coreFamily6_ofGaps`, of its exact binder
type, with no hypothesis. -/
theorem hconj_proved
    (D₀ : (ℓ : ℕ) → ℤ → ZInQ.Manuscript.RC.Wiring.WData ℓ) (kSel : ℕ → ℤ → ℤ)
    (serre : ZInQ.Manuscript.RC.PrintsArith.SerreThm3)
    (cmj : ZInQ.Manuscript.RC.PrintsArith.CMjInteger) :
    ∀ (ℓ : ℕ) (h : ℤ) (hadm : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (F : ZInQ.Manuscript.RC.Family)
      (hc : ZInQ.Contrib.OneProof.Ms4Final.CharOver serre cmj hadm.left
        (ZInQ.Contrib.OneProof.Ms6Final.EmptyChain.idxDataK D₀ kSel ℓ h).kfin F),
      ZInQ.Contrib.OneProof.Ms4Address.MovingConjInversion
        (ZInQ.Contrib.OneProof.Ms6Final.EmptyChain.coreCharK hc) := by
  intro ℓ h hadm F hc
  rcases finrank_coreCoefK_eq_one_or_two D₀ kSel ℓ h hadm.left with h1 | h2
  · exact movingConjInversion_of_finrank_eq_one _ h1
  · exact movingConjInversion_of_finrank_eq_two _ h2

end ZInQ.Contrib.OneProof.Ms7E11
