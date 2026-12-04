import ZInQKernel.Contrib.OneProof.Ms3Coherence.TraceBridge
import ZInQKernel.Contrib.OneProof.Ms7Mx.GE.TwistAt

/-!
# G-E, E4.5 (D), part 1: the restriction `G_{K,S}/G_{H_{hr}} ≅ Gal(H_h H_{hr}/K)`

Manuscript `diophantine_zq.tex`, tex 2914–2936, 3912–3916. Main's `Ms3Coherence.TraceBridge`
restricts `G_{K,S}/G_{H_d}` to `Gal(H_1 H_d/K)` (`resStage`, `resStage_bijective`). Here the same
for the stage at `(h, r)` of `StageAt`: `F = H_h H_{hr} = H_{hr}` (`stageFieldAt_eq`, from main's
`ringClassField_le_mul`).

* `stageFieldAt_eq` (PROVED); `resStageAt` (definition), `resStageAt_spec`,
  `resStageAt_injective`, `card_quotient_eq_card_stageAt`, **`resStageAt_bijective`** (PROVED).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.GE

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.OneProof.MsHeegnerStages
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Contrib.CloudB3E2.NormCochain
open ZInQ.Contrib.OneProof.Ms3Coherence (tauOf tauOf_apply fixesK_tauOf liftQ_tauOf)
open ZInQ.Contrib.CloudB3RC53.RankCounts (unramifiedOutside resAbs resAbs_surjective resUnr_comp
  resAbs_apply_coe resUnr_surjective)
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields ZInQ.Contrib.CloudB3RC53.CST
open NumberField IsDedekindDomain

variable {K : Type} [Field K] [NumberField K]

/-- **`H_h H_{hr} = H_{hr}`** (PROVED, from main's `ringClassField_le_mul`). -/
theorem stageFieldAt_eq (c r : ℕ) [NeZero c] [NeZero r] :
    stageFieldAt K c r = ringField K (c * r) :=
  sup_eq_right.mpr (ringClassField_le_mul c r)

section Res

variable (κ : ZInQ.Manuscript.RC.PrintsArith.Qbar ≃ₐ[ℚ] AlgebraicClosure K)
  {S S'' : Set (HeightOneSpectrum (𝓞 K))} (h'' : S'' ⊆ S) (c r : ℕ) [NeZero c] [NeZero r]
  (hSd : ∀ v : HeightOneSpectrum (𝓞 K), ((c * r : ℕ) : 𝓞 K) ∈ v.asIdeal → v ∈ S'')

/-- **The restriction `G_{K,S}/G_{H_{hr}} → Gal(H_h H_{hr}/K)`** of the chosen representative
(definition). -/
def resStageAt (δ : GKS K S ⧸ fixH h'' (heegnerL (c * r) hSd)) :
    stageFieldAt K c r ≃ₐ[K] stageFieldAt K c r :=
  liftQ κ (stageFieldAt K c r) (tauOf κ (liftAbs (Quotient.out δ))) (fixesK_tauOf κ _)

theorem resStageAt_spec (δ : GKS K S ⧸ fixH h'' (heegnerL (c * r) hSd))
    (z : stageFieldAt K c r) :
    sepIncl K (resStageAt κ h'' c r hSd δ z : SeparableClosure K) =
      liftAbs (Quotient.out δ) (sepIncl K (z : SeparableClosure K)) :=
  liftQ_tauOf κ (stageFieldAt K c r) _ z

/-- **The restriction is injective** (PROVED). -/
theorem resStageAt_injective : Function.Injective (resStageAt κ h'' c r hSd) := by
  intro δ δ' he
  have key : ∀ z : stageFieldAt K c r,
      liftAbs (Quotient.out δ) (sepIncl K (z : SeparableClosure K)) =
      liftAbs (Quotient.out δ') (sepIncl K (z : SeparableClosure K)) := fun z => by
    rw [← resStageAt_spec κ h'' c r hSd δ z, ← resStageAt_spec κ h'' c r hSd δ' z, he]
  rw [← QuotientGroup.out_eq' δ, ← QuotientGroup.out_eq' δ', QuotientGroup.eq, mem_fixH]
  intro x hx
  apply Subtype.ext
  rw [inflMap_apply_of_resAbs h'' _ ((liftAbs (Quotient.out δ))⁻¹ * liftAbs (Quotient.out δ'))
    (by rw [map_mul, map_inv, resAbs_liftAbs, resAbs_liftAbs]; rfl)]
  rw [mem_heegnerL] at hx
  obtain ⟨y, hy, hyx⟩ := (IntermediateField.mem_map _).1 hx
  let w : stageFieldAt K c r := ⟨y, le_sup_right (a := ringField K c) hy⟩
  have hw : sepIncl K (w : SeparableClosure K) = (x : AlgebraicClosure K) := hyx
  rw [← hw, AlgEquiv.mul_apply, ← key w, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]

/-- `G_{K,S}/G_{H_{hr}}` and `Gal(H_h H_{hr}/K)` have the same number of elements (PROVED). -/
theorem card_quotient_eq_card_stageAt :
    Nat.card (GKS K S ⧸ fixH h'' (heegnerL (c * r) hSd)) =
      Nat.card (stageFieldAt K c r ≃ₐ[K] stageFieldAt K c r) := by
  have hs : Function.Surjective ((AlgEquiv.restrictNormalHom (heegnerL (c * r) hSd)).comp
      (show GKS K S →* (KS K S'' ≃ₐ[K] KS K S'') from (inflMap K h'').toMonoidHom)) :=
    (AlgEquiv.restrictNormalHom_surjective (KS K S'')).comp (resUnr_surjective K h'')
  let ε0 : heegnerL (c * r) hSd ≃ₐ[K] ringField K (c * r) :=
    (IntermediateField.restrictAlgEquiv (ringClassField_le_KS _ S''
      (cond_primes (c * r) hSd))).symm.trans
      (IntermediateField.equivMap (ringClassField (conductorOrder K (c * r)))
        (separableClosure K (AlgebraicClosure K)).val).symm
  let ε : heegnerL (c * r) hSd ≃ₐ[K] stageFieldAt K c r :=
    ε0.trans (IntermediateField.equivOfEq (stageFieldAt_eq c r).symm)
  exact (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ hs).toEquiv).trans
    (Nat.card_congr (AlgEquiv.autCongr ε).toEquiv)

/-- **The restriction `G_{K,S}/G_{H_{hr}} → Gal(H_h H_{hr}/K)` is a bijection** (PROVED). -/
theorem resStageAt_bijective : Function.Bijective (resStageAt κ h'' c r hSd) := by
  have := finite_quotient_fixH h'' (heegnerL (c * r) hSd)
  exact (resStageAt_injective κ h'' c r hSd).bijective_of_nat_card_le
    (card_quotient_eq_card_stageAt h'' c r hSd).ge

end Res

/-! ### The two square roots of `h_x` give the same sign -/

section Sign

attribute [local instance] charZero_sub

variable (κ : ZInQ.Manuscript.RC.PrintsArith.Qbar ≃ₐ[ℚ] AlgebraicClosure K)
  {S₀ S S'' : Set (HeightOneSpectrum (𝓞 K))} (hS0 : S₀ ⊆ S) (h'' : S'' ⊆ S) (c r : ℕ)
  [NeZero c] [NeZero r]
  (hSd : ∀ v : HeightOneSpectrum (𝓞 K), ((c * r : ℕ) : 𝓞 K) ∈ v.asIdeal → v ∈ S'')

/-- **`quadChar` is the sign of the action on the square root** (PROVED). -/
theorem quadChar_spec (u : KS K S₀) {a : K} (hu : u ^ 2 = algebraMap K (KS K S₀) a)
    (hu0 : u ≠ 0) (g : GKS K S₀) :
    galS K S₀ g u = ((quadChar u hu hu0 g : ℤˣ) : ℤ) * u := by
  have h := apply_sqrt_eq_or u a hu (galS K S₀ g)
  unfold quadChar
  simp only [MonoidHom.coe_mk, OneHom.coe_mk]
  split_ifs with h1
  · simp [h1]
  · rcases h with h2 | h2
    · exact absurd h2 h1
    · simp [h2]

/-- **The sign of `χ_{h_x}` on `K_{S₀}` equals the sign of `χ_h` on `H_h H_{hr}`** for the
restriction of a representative (PROVED): both are the signs of one automorphism of `K̄` on a
square root of `a`, and the two square roots differ by `±1`. -/
theorem quadChar_eq_chiF (u : KS K S₀) {a : K} (hu : u ^ 2 = algebraMap K (KS K S₀) a)
    (hu0 : u ≠ 0) {s : ringField K c} (hs : s ^ 2 = algebraMap K _ a) (hs0 : s ≠ 0)
    (δ : GKS K S ⧸ fixH h'' (heegnerL (c * r) hSd)) :
    quadChar u hu hu0 (inflMap K hS0 (Quotient.out δ)) =
      chiF r hs hs0 (resStageAt κ h'' c r hSd δ) := by
  set σ := liftAbs (Quotient.out δ)
  have hQ : ((galS K S₀ (inflMap K hS0 (Quotient.out δ)) u : KS K S₀) : AlgebraicClosure K) =
      σ (u : AlgebraicClosure K) :=
    inflMap_apply_of_resAbs hS0 _ σ (resAbs_liftAbs _) u
  have hF := resStageAt_spec κ h'' c r hSd δ (inclh K c r s)
  set t : AlgebraicClosure K := sepIncl K (s : SeparableClosure K) with ht
  have e1 : sepIncl K ((inclh K c r s : stageFieldAt K c r) : SeparableClosure K) = t := rfl
  rw [e1] at hF
  let φ : ringField K c →ₐ[K] AlgebraicClosure K :=
    (separableClosure K (AlgebraicClosure K)).val.comp (ringField K c).val
  have ht2 : t ^ 2 = algebraMap K (AlgebraicClosure K) a := by
    change φ s ^ 2 = _
    rw [← map_pow, hs, AlgHom.commutes]
  have hu2 : (u : AlgebraicClosure K) ^ 2 = algebraMap K (AlgebraicClosure K) a := by
    change (unramifiedOutside K S₀).val u ^ 2 = _
    rw [← map_pow, hu, AlgHom.commutes]
  have ht0 : t ≠ 0 := by
    change φ s ≠ 0
    exact (map_ne_zero_iff _ φ.toRingHom.injective).mpr hs0
  -- the sign on `t` from `chiF`
  have hσt : σ t = ((((chiF r hs hs0 (resStageAt κ h'' c r hSd δ) : ℤˣ) : ℤ)) :
      AlgebraicClosure K) * t := by
    rw [← hF, show (resStageAt κ h'' c r hSd δ) (inclh K c r s) =
      ((((chiF r hs hs0 (resStageAt κ h'' c r hSd δ) : ℤˣ) : ℤ)) : stageFieldAt K c r) *
        inclh K c r s from sqrtChar_spec _ _ _ _ _]
    simp only [sepIncl, IntermediateField.coe_mul]
    push_cast
    rfl
  -- the sign on `u` from `quadChar`
  have hσu : σ (u : AlgebraicClosure K) =
      ((((quadChar u hu hu0 (inflMap K hS0 (Quotient.out δ))) : ℤˣ) : ℤ) : AlgebraicClosure K) *
        (u : AlgebraicClosure K) := by
    rw [← hQ, quadChar_spec u hu hu0]
    push_cast
    rfl
  have hσt' : σ t = ((((quadChar u hu hu0 (inflMap K hS0 (Quotient.out δ))) : ℤˣ) : ℤ) :
      AlgebraicClosure K) * t := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (ht2.trans hu2.symm) with h | h
    · rw [h, hσu]
    · rw [h, map_neg, hσu, mul_neg]
  exact (units_eq_of_mul t ht0 (hσt.symm.trans hσt')).symm

end Sign

end ZInQ.Contrib.OneProof.Ms7Mx.GE
