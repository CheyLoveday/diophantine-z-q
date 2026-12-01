import ZInQKernel.Contrib.OneProof.K16KatoDSNode
import ZInQKernel.Contrib.OneProof.K16UnramInertia

/-! # Arithmetic Frobenius elements exist at every prime of `𝒪_{ℚ̄}`

For a prime `p` and a prime `𝔓` of `𝒪_{ℚ̄}` above `p`, there is `σ ∈ Gal(ℚ̄/ℚ)` with
`σ x ≡ x^p (mod 𝔓)` for all `x ∈ 𝒪_{ℚ̄}` (`exists_isGalArithFrobAtP`). At a finite Galois level `L`
this is Mathlib's `IsArithFrobAt.exists_of_isInvariant` for `Gal(L/ℚ)` acting on `𝓞 L`; the
conditions `σ x ≡ x^p` are closed in the Krull topology (`σ ↦ σ x` is locally constant), so
compactness of `Gal(ℚ̄/ℚ)` gives one `σ` for all `x`.

Consequences for the hypotheses of `DeligneSerre32`:
* `katoRepUnramOutside_iff`: `KatoRepUnramOutside ρ S` iff `ρ` is trivial on the inertia group of
  every prime of `𝒪_{ℚ̄}` above every `p ∉ S`; `katoRepUnramOutside.exists_place`: it gives
  Deligne–Serre's "triviale sur le groupe d'inertie d'une place de `ℚ̄` prolongeant `p`".
* `exists_isGalArithFrobAt`: a Frobenius substitution relative to `p` exists, so the trace
  hypothesis "at every arithmetic Frobenius at `p`" contains Deligne–Serre's `Tr(F_{ρ,p})`.
-/

noncomputable section

open NumberField

namespace ZInQ.Contrib.K16KatoDS

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.KatoSupport

/-- **A Frobenius at a finite Galois level**, lifted to `Gal(ℚ̄/ℚ)`. -/
theorem exists_frob_finite (p : ℕ) (hp : p.Prime) (𝔓 : Ideal KatoOk) (h𝔓 : 𝔓.IsPrime)
    (hp𝔓 : ((p : ℤ) : KatoOk) ∈ 𝔓) (L : IntermediateField ℚ katoGTOmega) [FiniteDimensional ℚ L]
    [Normal ℚ L] :
    ∃ σ : KatoGal, ∀ x : KatoOk, (x : katoGTOmega) ∈ L →
      ∃ y : KatoOk, (y : katoGTOmega) = σ (x : katoGTOmega) ∧ y - x ^ p ∈ 𝔓 := by
  have : NumberField L := {}
  have : IsGalois ℚ L := {}
  let f : 𝓞 L →+* KatoOk :=
    ((L.val.toRingHom).comp (algebraMap (𝓞 L) L)).codRestrict
      (integralClosure ℤ katoGTOmega) (fun x => x.2.map (L.val.restrictScalars ℤ))
  have hf : ∀ x : 𝓞 L, ((f x : KatoOk) : katoGTOmega) = ((x : L) : katoGTOmega) := fun _ => rfl
  let P : Ideal (𝓞 L) := 𝔓.comap f
  have : P.IsPrime := Ideal.comap_isPrime f 𝔓
  have hpP : algebraMap ℤ (𝓞 L) (p : ℤ) ∈ P := by
    show f (algebraMap ℤ (𝓞 L) (p : ℤ)) ∈ 𝔓
    simpa using hp𝔓
  have hpprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hlies : P.LiesOver (Ideal.span {(p : ℤ)}) :=
    (Ideal.liesOver_span_iff Ideal.IsPrime.ne_top' hpprime).mpr hpP
  have hne : P ≠ ⊥ := by
    intro h0
    have h1 : algebraMap ℤ (𝓞 L) (p : ℤ) ∈ (⊥ : Ideal (𝓞 L)) := h0 ▸ hpP
    rw [Ideal.mem_bot, map_natCast] at h1
    exact hp.ne_zero (by exact_mod_cast h1)
  have : Finite (𝓞 L ⧸ P) := Ideal.finiteQuotientOfFreeOfNeBot P hne
  let G := Gal(L/ℚ)
  have : Algebra.IsInvariant ℤ (𝓞 L) G := IsGaloisGroup.isInvariant
  obtain ⟨τ, hτ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ G P
  have hcard : Nat.card (ℤ ⧸ P.under ℤ) = p := by
    rw [← hlies.over]
    rw [Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, Nat.card_zmod]
  refine ⟨τ.liftNormal katoGTOmega, fun x hx => ?_⟩
  have hxint : IsIntegral ℤ (⟨(x : katoGTOmega), hx⟩ : L) := by
    have h := x.2
    rw [mem_integralClosure_iff] at h
    exact (isIntegral_algHom_iff (L.val.restrictScalars ℤ) L.val.injective).mp h
  let xL : 𝓞 L := ⟨⟨(x : katoGTOmega), hx⟩, hxint⟩
  have hfx : f xL = x := Subtype.ext rfl
  have h := hτ xL
  rw [hcard] at h
  refine ⟨f (τ • xL), ?_, ?_⟩
  · rw [hf]
    have := AlgEquiv.liftNormal_commutes τ katoGTOmega (⟨(x : katoGTOmega), hx⟩ : L)
    exact this.symm
  · have h2 : f ((MulSemiringAction.toAlgHom ℤ (𝓞 L) τ) xL - xL ^ p) ∈ 𝔓 := h
    rwa [map_sub, map_pow, hfx] at h2

/-- `σ ↦ σ z` is locally constant on `Gal(ℚ̄/ℚ)`. -/
theorem isLocallyConstant_galApply (z : katoGTOmega) :
    IsLocallyConstant fun σ : KatoGal => σ z := by
  rw [IsLocallyConstant.iff_exists_open]
  intro σ₀
  let E : IntermediateField ℚ katoGTOmega := IntermediateField.adjoin ℚ {z}
  have : FiniteDimensional ℚ E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral z)
  refine ⟨(fun σ => σ₀⁻¹ * σ) ⁻¹' (E.fixingSubgroup : Set KatoGal),
    E.fixingSubgroup_isOpen.preimage (continuous_const.mul continuous_id), ?_, fun σ hσ => ?_⟩
  · show σ₀⁻¹ * σ₀ ∈ E.fixingSubgroup
    rw [inv_mul_cancel]
    exact Subgroup.one_mem _
  · have h := (IntermediateField.mem_fixingSubgroup_iff E _).mp hσ z
      (IntermediateField.mem_adjoin_simple_self ℚ z)
    rw [AlgEquiv.mul_apply] at h
    have h2 := congrArg σ₀ h
    rwa [← AlgEquiv.mul_apply σ₀ σ₀⁻¹, mul_inv_cancel, AlgEquiv.one_apply] at h2

/-- **Existence of an arithmetic Frobenius at every prime `𝔓` of `𝒪_{ℚ̄}` above `p`.** -/
theorem exists_isGalArithFrobAtP (p : ℕ) (hp : p.Prime) (𝔓 : Ideal KatoOk) (h𝔓 : 𝔓.IsPrime)
    (hp𝔓 : ((p : ℤ) : KatoOk) ∈ 𝔓) : ∃ σ : KatoGal, IsGalArithFrobAtP σ 𝔓 p := by
  let C : KatoOk → Set KatoGal := fun x =>
    {σ | ∃ y : KatoOk, (y : katoGTOmega) = σ (x : katoGTOmega) ∧ y - x ^ p ∈ 𝔓}
  have hC : ∀ x, IsClosed (C x) := by
    intro x
    let T : Set katoGTOmega := {w | ∃ y : KatoOk, (y : katoGTOmega) = w ∧ y - x ^ p ∈ 𝔓}
    have hpre : C x = (fun σ : KatoGal => σ (x : katoGTOmega)) ⁻¹' T := rfl
    rw [hpre, ← isOpen_compl_iff, ← Set.preimage_compl]
    exact isLocallyConstant_galApply (x : katoGTOmega) Tᶜ
  have hfin : ∀ u : Finset KatoOk, (Set.univ ∩ ⋂ x ∈ u, C x).Nonempty := by
    intro u
    let s : Set katoGTOmega := (fun x : KatoOk => (x : katoGTOmega)) '' (u : Set KatoOk)
    have : Finite s := (u.finite_toSet.image _).to_subtype
    let E : IntermediateField ℚ katoGTOmega := IntermediateField.adjoin ℚ s
    have : FiniteDimensional ℚ E :=
      IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
    let L : IntermediateField ℚ katoGTOmega := IntermediateField.normalClosure ℚ E katoGTOmega
    obtain ⟨σ, hσ⟩ := exists_frob_finite p hp 𝔓 h𝔓 hp𝔓 L
    refine ⟨σ, Set.mem_univ _, Set.mem_iInter₂.mpr fun x hx => hσ x ?_⟩
    apply IntermediateField.le_normalClosure E
    exact IntermediateField.subset_adjoin ℚ s ⟨x, hx, rfl⟩
  obtain ⟨σ, -, hσ⟩ := isCompact_univ.inter_iInter_nonempty C hC hfin
  exact ⟨σ, h𝔓, hp𝔓, fun x => Set.mem_iInter.mp hσ x⟩

/-- A prime of `𝒪_{ℚ̄}` above `p` exists. -/
theorem exists_prime_above (p : ℕ) (hp : p.Prime) :
    ∃ 𝔓 : Ideal KatoOk, 𝔓.IsPrime ∧ ((p : ℤ) : KatoOk) ∈ 𝔓 := by
  have hpprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have : (Ideal.span {(p : ℤ)}).IsPrime := (Ideal.span_singleton_prime hpprime.ne_zero).mpr hpprime
  obtain ⟨Q, -, hQ, hQu⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := KatoOk)
    (Ideal.span {(p : ℤ)}) ⊥ (by
      intro a ha
      rw [Ideal.under_def, Ideal.mem_comap, Ideal.mem_bot] at ha
      have h0 : ((a : ℤ) : katoGTOmega) = 0 := by
        have := congrArg (fun y : KatoOk => (y : katoGTOmega)) ha
        simpa using this
      have : a = 0 := by exact_mod_cast h0
      rw [this]
      exact Ideal.zero_mem _)
  refine ⟨Q, hQ, ?_⟩
  have hmem : (p : ℤ) ∈ Ideal.under ℤ Q := by
    rw [hQu]
    exact Ideal.mem_span_singleton_self _
  rw [Ideal.under_def, Ideal.mem_comap] at hmem
  simpa using hmem

/-- **A Frobenius substitution relative to `p` exists.** -/
theorem exists_isGalArithFrobAt (p : ℕ) (hp : p.Prime) :
    ∃ σ : KatoGal, IsGalArithFrobAt katoGTOmega σ p := by
  obtain ⟨𝔓, h𝔓, hp𝔓⟩ := exists_prime_above p hp
  obtain ⟨σ, hσ⟩ := exists_isGalArithFrobAtP p hp 𝔓 h𝔓 hp𝔓
  exact ⟨σ, 𝔓, hσ⟩

section Unram

variable {V : Type} [AddCommGroup V] [Module ℚ_[2] V]

/-- **`KatoRepUnramOutside` is unramifiedness at every place**: trivial on the inertia group of
every prime of `𝒪_{ℚ̄}` above every `p ∉ S`. -/
theorem katoRepUnramOutside_iff (ρ : KatoGal →* (V →ₗ[ℚ_[2]] V)) (S : Finset ℕ) :
    KatoRepUnramOutside ρ S ↔ ∀ p : ℕ, p.Prime → p ∉ S → ∀ 𝔓 : Ideal KatoOk, 𝔓.IsPrime →
      ((p : ℤ) : KatoOk) ∈ 𝔓 → ∀ τ, IsGalInertiaAt τ 𝔓 → ρ τ = 1 := by
  constructor
  · intro h p hp hpS 𝔓 h𝔓 hp𝔓 τ hτ
    obtain ⟨σ, hσ⟩ := exists_isGalArithFrobAtP p hp 𝔓 h𝔓 hp𝔓
    exact h p hp hpS σ 𝔓 hσ τ hτ
  · intro h p hp hpS σ 𝔓 hσ τ hτ
    exact h p hp hpS 𝔓 hσ.1 hσ.2.1 τ hτ

/-- **Deligne–Serre's form**: for `p ∉ S`, `ρ` is trivial on the inertia group of a place above
`p`. -/
theorem katoRepUnramOutside.exists_place {ρ : KatoGal →* (V →ₗ[ℚ_[2]] V)} {S : Finset ℕ}
    (h : KatoRepUnramOutside ρ S) (p : ℕ) (hp : p.Prime) (hpS : p ∉ S) :
    ∃ 𝔓 : Ideal KatoOk, 𝔓.IsPrime ∧ ((p : ℤ) : KatoOk) ∈ 𝔓 ∧ ∀ τ, IsGalInertiaAt τ 𝔓 → ρ τ = 1 := by
  obtain ⟨𝔓, h𝔓, hp𝔓⟩ := exists_prime_above p hp
  exact ⟨𝔓, h𝔓, hp𝔓, (katoRepUnramOutside_iff ρ S).mp h p hp hpS 𝔓 h𝔓 hp𝔓⟩

end Unram

end ZInQ.Contrib.K16KatoDS
