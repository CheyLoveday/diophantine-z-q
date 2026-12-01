import ZInQKernel.Contrib.OneProof.KatoEtaleKatoLiterature
import ZInQKernel.Contrib.OneProof.K16UnramInertia
import ZInQKernel.Contrib.OneProof.RC.Even.CycCharacter
import ZInQKernel.Contrib.OneProof.RC.Even.EllMilneConstrainedDefs

/-! # Kato's setting hypotheses at `T = T₂E(χ)`

Let `E/ℚ` be an elliptic curve, `T = T₂E` its `2`-adic Tate module over an algebraic closure
`ℚ̄` of `ℚ`, and `χ : Gal(ℚ̄/ℚ) →* ℤˣ` a character with open kernel. The twisted representation
`ρ_χ(σ) = χ(σ) · ρ(σ)` is `ellTateTwistRep E ℚ̄ χ`.

* `katoContinuous_ellTateTwistRep`: `KatoContinuous T ρ_χ`. The set `{σ | ρ_χ(σ) t − t ∈ 2ⁿT}`
  contains `σ₀ · (V ∩ ker χ)` around each of its points `σ₀`, where `V` is the open set of
  `ellTateRep_twoAdicOpen`.
* `katoContinuous_comp`: continuity is preserved by composition with a continuous homomorphism.
* `ellTateRep_eq_one_of_inertia`: if `σ` acts trivially modulo a prime `P` above `p` and every
  `ℚ(E[2ⁿ])` is unramified at `p`, then `ρ(σ) = 1`. Each `E[2ⁿ]` is fixed
  (`fix_of_inertia_of_unramified`), and `T₂E` is the inverse limit of the `E[2ⁿ]`.
* `quadChar_eq_one_of_inertia`: for `s² = h` with `h` a nonzero integer and `p ∤ 2h`, such a `σ`
  fixes `s`. Otherwise `σ s − s = −2s ∈ P`, so `4h ∈ P ∩ ℤ = pℤ`.
* **`katoGlobalTHyp_ellTateTwist`**: `KatoGlobalTHyp Qb T ρ_χ` for `Qb = AlgebraicClosure ℚ` and
  `χ = quadChar s`, from the constrained form of Milne's Proposition 8.1. Here
  `S = S_Milne ∪ {2} ∪ {p ∣ h}`.
* **`katoLocalTHyp_ellTateTwist_comp`**: `KatoLocalTHyp Ω₂ T (ρ_χ ∘ r)` for any continuous
  `r : Gal(Ω₂/ℚ₂) →* Gal(ℚ̄/ℚ)`.
* **`katoLocalTHyp_ellTateTwist`**: the same with `ℚ̄ = algebraicClosure ℚ Ω₂` and
  `r = galRestrictQbar ℚ₂ Ω₂`, for `Ω₂` algebraically closed of characteristic zero.
-/

open WeierstrassCurve
open ZInQ.Manuscript.RC.KatoSupport
open scoped Pointwise

noncomputable section

namespace ZInQ.Manuscript.RC.Even

section Twist

variable (E : WeierstrassCurve ℚ) (Qbar : Type) [Field Qbar] [CharZero Qbar] [DecidableEq Qbar]
  (χ : Gal(Qbar/ℚ) →* ℤˣ)

/-- **The twisted representation** `ρ_χ(σ) = χ(σ) · ρ(σ)` on `T₂E`. -/
def ellTateTwistRep : Gal(Qbar/ℚ) →* (ellTate E Qbar →ₗ[ℤ_[2]] ellTate E Qbar) where
  toFun σ := (((χ σ : ℤˣ) : ℤ) : ℤ_[2]) • (ellTateRep E Qbar σ).toLinearMap
  map_one' := by
    rw [map_one, map_one, Units.val_one, Int.cast_one, one_smul]
    rfl
  map_mul' σ τ := by
    rw [map_mul, map_mul, Units.val_mul, Int.cast_mul, smul_mul_smul_comm]
    rfl

theorem ellTateTwistRep_apply (σ : Gal(Qbar/ℚ)) (t : ellTate E Qbar) :
    ellTateTwistRep E Qbar χ σ t = (((χ σ : ℤˣ) : ℤ) : ℤ_[2]) • ellTateRep E Qbar σ t := rfl

variable [IsAlgClosure ℚ Qbar]

/-- **`KatoContinuous` for the twisted representation.** -/
theorem katoContinuous_ellTateTwistRep (hχ : IsOpen (χ.ker : Set Gal(Qbar/ℚ))) :
    KatoContinuous (ellTate E Qbar) (ellTateTwistRep E Qbar χ) := by
  intro n t
  rw [isOpen_iff_forall_mem_open]
  rintro σ₀ ⟨u, hu⟩
  set V : Set Gal(Qbar/ℚ) := {τ | ellTateRep E Qbar τ t - t ∈
    (nsmulAddMonoidHom (α := ellTate E Qbar) (2 ^ n)).range} with hVdef
  have hV : IsOpen V := ellTateRep_twoAdicOpen E Qbar n t
  have h1 : (1 : Gal(Qbar/ℚ)) ∈ V ∩ (χ.ker : Set Gal(Qbar/ℚ)) := by
    refine ⟨?_, one_mem _⟩
    change ellTateRep E Qbar 1 t - t ∈ (nsmulAddMonoidHom (α := ellTate E Qbar) (2 ^ n)).range
    rw [map_one, LinearEquiv.coe_one, id_eq, sub_self]
    exact zero_mem _
  refine ⟨σ₀ • (V ∩ (χ.ker : Set Gal(Qbar/ℚ))), ?_, (hV.inter hχ).leftCoset σ₀,
    Set.mem_smul_set.mpr ⟨1, h1, mul_one σ₀⟩⟩
  rintro σ hσ
  obtain ⟨τ, ⟨⟨w, hw⟩, hτK⟩, rfl⟩ := Set.mem_smul_set.mp hσ
  have hχτ : χ τ = 1 := hτK
  have hw' : ellTateRep E Qbar τ t = t + (2 ^ n : ℤ_[2]) • w := by
    have hw2 : (2 ^ n : ℕ) • w = ellTateRep E Qbar τ t - t := hw
    rw [← Nat.cast_smul_eq_nsmul ℤ_[2], Nat.cast_pow, Nat.cast_ofNat] at hw2
    rw [hw2]
    abel
  refine ⟨u + (((χ σ₀ : ℤˣ) : ℤ) : ℤ_[2]) • ellTateRep E Qbar σ₀ w, ?_⟩
  have hu' : (((χ σ₀ : ℤˣ) : ℤ) : ℤ_[2]) • ellTateRep E Qbar σ₀ t - t = (2 ^ n : ℤ_[2]) • u := hu
  change ellTateTwistRep E Qbar χ (σ₀ * τ) t - t = _
  rw [ellTateTwistRep_apply, map_mul, map_mul, hχτ, mul_one, LinearEquiv.mul_apply, hw',
    map_add, map_smul, smul_add, smul_add, ← hu', smul_comm (((χ σ₀ : ℤˣ) : ℤ) : ℤ_[2])]
  abel

end Twist

/-- Continuity is preserved by composition with a continuous homomorphism. -/
theorem katoContinuous_comp {G H : Type} [Group G] [TopologicalSpace G] [Group H]
    [TopologicalSpace H] {T : Type} [AddCommGroup T] [Module ℤ_[2] T]
    {ρ : H →* (T →ₗ[ℤ_[2]] T)} (hρ : KatoContinuous T ρ) (r : G →* H) (hr : Continuous r) :
    KatoContinuous T (ρ.comp r) :=
  fun n t => (hρ n t).preimage hr

section Global

/-- **Inertia acts trivially on `T₂E`** at primes where every `ℚ(E[2ⁿ])` is unramified. -/
theorem ellTateRep_eq_one_of_inertia (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (σ : Gal(AlgebraicClosure ℚ/ℚ)) (p : ℕ) (hp : p.Prime)
    (P : Ideal (integralClosure ℤ (AlgebraicClosure ℚ))) (hP : P.IsPrime)
    (hpP : ((p : ℤ) : integralClosure ℤ (AlgebraicClosure ℚ)) ∈ P)
    (hσ : ∀ x : integralClosure ℤ (AlgebraicClosure ℚ), ∃ y : integralClosure ℤ (AlgebraicClosure ℚ),
      (y : AlgebraicClosure ℚ) = σ (x : AlgebraicClosure ℚ) ∧ y - x ∈ P)
    (hU : ∀ n, ∀ P' : Ideal (NumberField.RingOfIntegers (ellTorsionField E (AlgebraicClosure ℚ) n)),
      P'.IsPrime → P'.LiesOver (Ideal.span {(p : ℤ)}) → Ideal.ramificationIdx P' ℤ = 1)
    (t : ellTate E (AlgebraicClosure ℚ)) : ellTateRep E (AlgebraicClosure ℚ) σ t = t := by
  refine TauCeti.TateModule.ext fun n => Subtype.ext ?_
  have hfix := ZInQ.Contrib.K16CoeffSheaf.fix_of_inertia_of_unramified σ p hp P hP hpP hσ
    (ellTorsionField E (AlgebraicClosure ℚ) n) (hU n)
  rw [coe_proj_ellTateRep, ← coe_ellTateProj, ← coe_smul_ellTorsion,
    ell_smul_eq_self_of_forall_mem E (AlgebraicClosure ℚ) hfix]

/-- **Inertia fixes `√h`** at primes `p ∤ 2h`. -/
theorem quadChar_eq_one_of_inertia (h : ℤ) (s : AlgebraicClosure ℚ)
    (hs : s ^ 2 = ((h : ℚ) : AlgebraicClosure ℚ)) (hs0 : s ≠ 0)
    (σ : Gal(AlgebraicClosure ℚ/ℚ)) (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hph : ¬ (p : ℤ) ∣ h)
    (P : Ideal (integralClosure ℤ (AlgebraicClosure ℚ)))
    (hcomap : P.comap (algebraMap ℤ (integralClosure ℤ (AlgebraicClosure ℚ))) =
      Ideal.span {(p : ℤ)})
    (hσ : ∀ x : integralClosure ℤ (AlgebraicClosure ℚ), ∃ y : integralClosure ℤ (AlgebraicClosure ℚ),
      (y : AlgebraicClosure ℚ) = σ (x : AlgebraicClosure ℚ) ∧ y - x ∈ P) :
    quadChar s hs hs0 σ = 1 := by
  have hsint : s ∈ integralClosure ℤ (AlgebraicClosure ℚ) := by
    refine IsIntegral.of_pow two_pos ?_
    rw [hs, Rat.cast_intCast, ← eq_intCast (algebraMap ℤ (AlgebraicClosure ℚ))]
    exact isIntegral_algebraMap
  have hfix : σ s = s := by
    rcases sq_eq_sq_of_galois σ hs with h1 | h1
    · exact h1
    · exfalso
      obtain ⟨y, hy, hyP⟩ := hσ ⟨s, hsint⟩
      have hy' : (y : AlgebraicClosure ℚ) = -s := hy.trans h1
      have hsq : (y - ⟨s, hsint⟩) ^ 2 =
          algebraMap ℤ (integralClosure ℤ (AlgebraicClosure ℚ)) (4 * h) := by
        apply Subtype.ext
        change ((y : AlgebraicClosure ℚ) - s) ^ 2 =
          algebraMap ℤ (AlgebraicClosure ℚ) (4 * h)
        rw [hy', eq_intCast]
        push_cast
        rw [← Rat.cast_intCast, ← hs]
        ring
      have hmem : (4 * h) ∈ P.comap (algebraMap ℤ (integralClosure ℤ (AlgebraicClosure ℚ))) := by
        rw [Ideal.mem_comap, ← hsq]
        exact P.pow_mem_of_mem hyP 2 two_pos
      have hmem' := hcomap.le hmem
      rw [Ideal.mem_span_singleton] at hmem'
      rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hmem' with h4 | h4
      · have h4' : p ∣ 2 ^ 2 := by exact_mod_cast h4
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h4'))
      · exact hph h4
  have hsm := quadChar_smul s hs hs0 σ
  rw [hfix] at hsm
  rcases Int.units_eq_one_or (quadChar s hs hs0 σ) with h1 | h1
  · exact h1
  · exfalso
    rw [h1, Units.val_neg, Units.val_one, neg_one_zsmul] at hsm
    have : (2 : AlgebraicClosure ℚ) * s = 0 := by linear_combination hsm
    exact hs0 ((mul_eq_zero.mp this).resolve_left two_ne_zero)

/-- **`KatoUnramAlmostAll` for `T₂E(χ)`**, `χ = quadChar s`, `s² = h`, from the constrained form
of Milne's Proposition 8.1; `S' = S ∪ {2} ∪ {p ∣ h}`. -/
theorem katoUnramAlmostAll_ellTateTwist (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (W : WeierstrassCurve ℤ) (hW : W.map (Int.castRingHom ℚ) = E) (S : Finset ℕ) (h2 : 2 ∈ S)
    (hΔ : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0) (hM : MilneEC2Prop81C E S)
    (h : ℤ) (hh : h ≠ 0) (s : AlgebraicClosure ℚ) (hs : s ^ 2 = ((h : ℚ) : AlgebraicClosure ℚ))
    (hs0 : s ≠ 0) :
    KatoUnramAlmostAll (AlgebraicClosure ℚ) (ellTate E (AlgebraicClosure ℚ))
      (ellTateTwistRep E (AlgebraicClosure ℚ) (quadChar s hs hs0)) := by
  refine ⟨S ∪ insert 2 h.natAbs.primeFactors, fun p hp hpS P hP hcomap σ hσ => ?_⟩
  have hpS0 : p ∉ S := fun hm => hpS (Finset.mem_union_left _ hm)
  have hp2 : p ≠ 2 := fun he => hpS (Finset.mem_union_right _ (Finset.mem_insert.mpr (Or.inl he)))
  have hph : ¬ (p : ℤ) ∣ h := fun hd => hpS (Finset.mem_union_right _ (Finset.mem_insert_of_mem
    (Nat.mem_primeFactors.mpr ⟨hp, Int.ofNat_dvd_left.mp hd, Int.natAbs_ne_zero.mpr hh⟩)))
  have hpP : ((p : ℤ) : integralClosure ℤ (AlgebraicClosure ℚ)) ∈ P := by
    have hm := hcomap.ge (Ideal.subset_span (Set.mem_singleton (p : ℤ)))
    rw [Ideal.mem_comap, eq_intCast] at hm
    exact hm
  have hσ' : ∀ x : integralClosure ℤ (AlgebraicClosure ℚ),
      ∃ y : integralClosure ℤ (AlgebraicClosure ℚ),
        (y : AlgebraicClosure ℚ) = σ (x : AlgebraicClosure ℚ) ∧ y - x ∈ P :=
    fun x => ⟨_, rfl, hσ x⟩
  have hU := hM W hW h2 hΔ
  have hρ := ellTateRep_eq_one_of_inertia E σ p hp P hP hpP hσ'
    (fun n => hU n p hp hpS0)
  have hχ := quadChar_eq_one_of_inertia h s hs hs0 σ p hp hp2 hph P hcomap hσ'
  apply LinearMap.ext
  intro t
  rw [ellTateTwistRep_apply, hχ, Units.val_one, Int.cast_one, one_smul, hρ]
  rfl

/-- **`KatoGlobalTHyp` for `T₂E(χ)`**, `χ = quadChar s`, from the constrained form of Milne's
Proposition 8.1. -/
theorem katoGlobalTHyp_ellTateTwist (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (W : WeierstrassCurve ℤ) (hW : W.map (Int.castRingHom ℚ) = E) (S : Finset ℕ) (h2 : 2 ∈ S)
    (hΔ : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0) (hM : MilneEC2Prop81C E S)
    (h : ℤ) (hh : h ≠ 0) (s : AlgebraicClosure ℚ) (hs : s ^ 2 = ((h : ℚ) : AlgebraicClosure ℚ))
    (hs0 : s ≠ 0) :
    KatoGlobalTHyp (AlgebraicClosure ℚ) (ellTate E (AlgebraicClosure ℚ))
      (ellTateTwistRep E (AlgebraicClosure ℚ) (quadChar s hs hs0)) where
  fg := finite_ellTate E (AlgebraicClosure ℚ)
  cont := katoContinuous_ellTateTwistRep E (AlgebraicClosure ℚ) _ (isOpen_ker_quadChar s hs hs0)
  unram := katoUnramAlmostAll_ellTateTwist E W hW S h2 hΔ hM h hh s hs hs0

end Global

section Local

/-- **`KatoLocalTHyp` through any continuous `r : Gal(Ω₂/ℚ₂) →* Gal(ℚ̄/ℚ)`.** -/
theorem katoLocalTHyp_ellTateTwist_comp (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (Qbar : Type) [Field Qbar] [CharZero Qbar] [DecidableEq Qbar] [IsAlgClosure ℚ Qbar]
    (χ : Gal(Qbar/ℚ) →* ℤˣ) (hχ : IsOpen (χ.ker : Set Gal(Qbar/ℚ)))
    (Ω₂ : Type) [Field Ω₂] [Algebra ℚ_[2] Ω₂]
    (r : (Ω₂ ≃ₐ[ℚ_[2]] Ω₂) →* Gal(Qbar/ℚ)) (hr : Continuous r) :
    KatoLocalTHyp Ω₂ (ellTate E Qbar) ((ellTateTwistRep E Qbar χ).comp r) where
  fg := finite_ellTate E Qbar
  cont := katoContinuous_comp (katoContinuous_ellTateTwistRep E Qbar χ hχ) r hr

/-- **`KatoLocalTHyp` through restriction** `Gal(Ω₂/ℚ₂) → Gal(ℚ̄/ℚ)`,
`ℚ̄ = algebraicClosure ℚ Ω₂`. -/
theorem katoLocalTHyp_ellTateTwist (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (Ω₂ : Type) [Field Ω₂] [Algebra ℚ_[2] Ω₂] [CharZero Ω₂] [IsAlgClosed Ω₂] [DecidableEq Ω₂]
    (χ : Gal(algebraicClosure ℚ Ω₂/ℚ) →* ℤˣ)
    (hχ : IsOpen (χ.ker : Set Gal(algebraicClosure ℚ Ω₂/ℚ))) :
    KatoLocalTHyp Ω₂ (ellTate E (algebraicClosure ℚ Ω₂))
      ((ellTateTwistRep E (algebraicClosure ℚ Ω₂) χ).comp (galRestrictQbar ℚ_[2] Ω₂)) :=
  katoLocalTHyp_ellTateTwist_comp E _ χ hχ Ω₂ _ (continuous_galRestrictQbar ℚ_[2] Ω₂)

end Local

end ZInQ.Manuscript.RC.Even
