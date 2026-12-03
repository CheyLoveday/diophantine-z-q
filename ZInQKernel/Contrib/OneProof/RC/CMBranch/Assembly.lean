import ZInQKernel.Contrib.OneProof.RC.CMBranch.PrimeStep
import ZInQKernel.Contrib.OneProof.RC.CMBranch.PrimeSupply
import ZInQKernel.Contrib.OneProof.RC.CMBranch.RingClassKernel
import ZInQKernel.Contrib.OneProof.RC.CMScope.Field
import ZInQKernel.Contrib.OneProof.RC.CMField2.Descent
import ZInQKernel.Contrib.CloudB3E2Norm.RingClassMono

/-! **The CM field of definition** for the branch model `X₀(N)`: the finite-chart coordinates of a
Heegner point of conductor `c` lie in (an embedding of) the ring class field of conductor `c`. Two
good primes `ℓ₁, ℓ₂` place them in the ring class fields of conductors `c ℓ₁` and `c ℓ₂`, which meet
in the ring class field of conductor `c`. -/

noncomputable section

open UpperHalfPlane IntermediateField
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields ZInQ.Contrib.CloudB3RC53.CST

namespace ZInQ.Manuscript.RC.CMBranch

/-- Two embeddings of a normal extension into `ℂ` have the same image. -/
theorem range_eq_of_normal {K E : Type*} [Field K] [Field E] [Algebra K E] [Normal K E]
    [Algebra K ℂ] (f g : E →ₐ[K] ℂ) : Set.range f = Set.range g := by
  let e : E ≃ₐ[K] g.fieldRange := AlgEquiv.ofInjectiveField g
  have : Normal K g.fieldRange := Normal.of_algEquiv e
  have h := AlgHom.fieldRange_of_normal (f.comp e.symm.toAlgHom)
  have h1 : Set.range (f.comp e.symm.toAlgHom) = Set.range f := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨e x, by simp⟩
  have h2 : Set.range g = (g.fieldRange : Set ℂ) := by
    ext y
    exact (AlgHom.mem_fieldRange).symm
  rw [← h1, h2]
  have h3 : Set.range (f.comp e.symm.toAlgHom) = ((f.comp e.symm.toAlgHom).fieldRange : Set ℂ) := by
    ext y
    exact (AlgHom.mem_fieldRange).symm
  rw [h3]
  exact congrArg (fun S : IntermediateField K ℂ => (S : Set ℂ)) h

theorem finiteDimensional_fieldRange {E : Type*} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    (f : E →ₐ[ℚ] ℂ) : FiniteDimensional ℚ f.fieldRange :=
  LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField f).toLinearEquiv

/-- Facts on a large prime. -/
theorem large_prime_facts {N c ℓ : ℕ} [NeZero N] [NeZero c] {A : ℤ} (hA : A ≠ 0) (hℓp : ℓ.Prime)
    (hℓ : 2 * N * A.natAbs + c + N < ℓ) :
    2 * N * A.natAbs < ℓ ∧ ¬ (ℓ : ℤ) ∣ A ∧ ¬ (ℓ : ℤ) ∣ (N : ℤ) ∧ Nat.Coprime c ℓ := by
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hc1 : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr (NeZero.ne c)
  have hA1 : 1 ≤ A.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hA)
  have hAl : A.natAbs < ℓ := by nlinarith
  refine ⟨by omega, fun h => ?_, fun h => ?_, ?_⟩
  · have h' : ℓ ∣ A.natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr h
      simpa using this
    exact absurd (Nat.le_of_dvd (by omega) h') (by omega)
  · have h' : ℓ ∣ N := Int.natCast_dvd_natCast.mp h
    exact absurd (Nat.le_of_dvd (by omega) h') (by omega)
  · refine Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hℓp).mpr fun h => ?_)
    exact absurd (Nat.le_of_dvd (by omega) h) (by omega)

/-- **The CM field of definition of the branch model.** -/
theorem cmFieldOfDefinitionScoped_model (N : ℕ) [NeZero N] :
    CMScope.CMFieldOfDefinitionScoped (X0Branch.model N) := by
  intro K _ _ hk hc _ _ _ _ _ c _ _ d A B C hO hd hdN hform _ H
  -- an embedding of `K` and of its separable closure
  let κ : K →+* ℂ := (IsAlgClosed.lift : K →ₐ[ℚ] ℂ).toRingHom
  let _ : Algebra K ℂ := κ.toAlgebra
  let Ψ : SeparableClosure K →ₐ[K] ℂ := IsAlgClosed.lift
  let ιH (O : NumberFieldOrder K) : ringClassField O →ₐ[K] ℂ := Ψ.comp (ringClassField O).val
  -- singular moduli lie in the image of `ιH O`
  have htransfer (O : NumberFieldOrder K) :
      ∀ I, CMField2.singularModulus O hk hc κ I ∈ Set.range (ιH O) := by
    obtain ⟨ι', hι'κ, hι'⟩ := CMField2.singularModulusMemRingClass K O hk hc κ
    have hcomm : ∀ x : K, ι' (algebraMap K (ringClassField O) x) = algebraMap K ℂ x := by
      intro x
      have := congrArg (fun f : K →+* ℂ => f x) hι'κ
      simp only [RingHom.comp_apply] at this
      rw [this]
      rfl
    let ι'' : ringClassField O →ₐ[K] ℂ := { ι' with commutes' := hcomm }
    have : Normal K (ringClassField O) := (isAbelianGalois_ringClassField O).toIsGalois.to_normal
    have hr := range_eq_of_normal ι'' (ιH O)
    intro I
    rw [← hr]
    exact hι' I
  have hfinH (O : NumberFieldOrder K) : FiniteDimensional ℚ (ringClassField O) := by
    have := finiteDimensional_ringClassField O
    exact Module.Finite.trans K _
  -- the discriminant
  have hdK : d = NumberField.discr K * c ^ 2 :=
    hO.symm.trans (HeegnerAnchor.conductorOrder_discr hk c)
  subst hdK
  obtain ⟨I₀, -, hI₀, -⟩ :=
    CMField2.exists_heegner_singularModuli_in_embedding (conductorOrder K c) hk hc κ hO hd hdN hform
  have hprim := heegner_primitive (conductorOrder K c) hk hc hO hd hdN hform
  obtain ⟨hA, -, -⟩ := isHeegnerForm_clauses hform
  set τ := cmPoint A B (NumberField.discr K * c ^ 2) with hτ
  have hjc : X0Model.analyticJ τ ∈ Set.range (ιH (conductorOrder K c)) := hI₀ ▸ htransfer _ I₀
  -- the prime step at a good prime
  have hstep (ℓ : ℕ) [NeZero (c * ℓ)] (hℓp : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
      (hns : ∀ x : ZMod ℓ, x ^ 2 ≠ ((NumberField.discr K * c ^ 2 : ℤ) : ZMod ℓ))
      (hℓ : 2 * N * A.natAbs + c + N < ℓ) (r : ChartSections N) :
      X0Branch.finitePointEval N τ r ∈ Set.range (ιH (conductorOrder K (c * ℓ))) := by
    have : Fact ℓ.Prime := ⟨hℓp⟩
    have : NeZero ℓ := ⟨hℓp.ne_zero⟩
    have : NeZero (N * ℓ) := ⟨Nat.mul_ne_zero (NeZero.ne N) hℓp.ne_zero⟩
    obtain ⟨hbig, hℓA, hℓN, -⟩ := large_prime_facts hA.ne' hℓp hℓ
    let f := (ιH (conductorOrder K (c * ℓ))).toRingHom.toRatAlgHom
    have := hfinH (conductorOrder K (c * ℓ))
    have := finiteDimensional_fieldRange f
    have hmem (y : ℂ) (hy : y ∈ Set.range (ιH (conductorOrder K (c * ℓ)))) : y ∈ f.fieldRange := by
      obtain ⟨x, rfl⟩ := hy
      exact ⟨x, rfl⟩
    have hle : ringClassField (conductorOrder K c) ≤ ringClassField (conductorOrder K (c * ℓ)) :=
      ZInQ.Contrib.CloudB3E2.NormCochain.ringClassField_le_mul c ℓ
    have hj : X0Model.analyticJ τ ∈ f.fieldRange := by
      obtain ⟨x, hx⟩ := hjc
      refine hmem _ ⟨⟨x.1, hle x.2⟩, ?_⟩
      rw [← hx]
      rfl
    have h := values_mem_of_prime N hk hc κ (c := c) (ℓ := ℓ) hd hdN hform hprim hℓ2 hns hbig hℓA
      hℓN f.fieldRange (fun I => hmem _ (htransfer _ I)) hj r
    obtain ⟨x, hx⟩ := h
    exact ⟨x, hx⟩
  -- two good primes
  obtain ⟨ℓ₁, hℓ₁gt, hℓ₁p, hℓ₁2, hℓ₁ns⟩ := exists_prime_nonsquare hd (2 * N * A.natAbs + c + N)
  obtain ⟨ℓ₂, hℓ₂gt, hℓ₂p, hℓ₂2, hℓ₂ns⟩ :=
    exists_prime_nonsquare hd (2 * N * A.natAbs + c + N + ℓ₁)
  have : NeZero ℓ₁ := ⟨hℓ₁p.ne_zero⟩
  have : NeZero ℓ₂ := ⟨hℓ₂p.ne_zero⟩
  have : NeZero (c * ℓ₁) := ⟨Nat.mul_ne_zero (NeZero.ne c) hℓ₁p.ne_zero⟩
  have : NeZero (c * ℓ₂) := ⟨Nat.mul_ne_zero (NeZero.ne c) hℓ₂p.ne_zero⟩
  have : NeZero (c * ℓ₁ * ℓ₂) :=
    ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (NeZero.ne c) hℓ₁p.ne_zero) hℓ₂p.ne_zero⟩
  have h1 := (large_prime_facts (N := N) (c := c) hA.ne' hℓ₁p hℓ₁gt).2.2.2
  have h2 := (large_prime_facts (N := N) (c := c) hA.ne' hℓ₂p (by omega)).2.2.2
  have h12 : Nat.Coprime ℓ₁ ℓ₂ := (Nat.coprime_primes hℓ₁p hℓ₂p).mpr (by omega)
  have hmeet := ringClassField_conductor_meet (K := K) hk h1 h2 h12 hℓ₁p.one_lt
  -- the field point
  let ι := (ιH (conductorOrder K c)).toRingHom.toRatAlgHom
  have hall : ∀ r : ChartSections N, X0Branch.finitePointEval N τ r ∈ Set.range ι := by
    intro r
    obtain ⟨x₁, hx₁⟩ := hstep ℓ₁ hℓ₁p hℓ₁2 hℓ₁ns hℓ₁gt r
    obtain ⟨x₂, hx₂⟩ := hstep ℓ₂ hℓ₂p hℓ₂2 hℓ₂ns (by omega) r
    have heq : (x₁ : SeparableClosure K) = x₂ := by
      apply Ψ.toRingHom.injective
      exact hx₁.trans hx₂.symm
    have hx : (x₁ : SeparableClosure K) ∈ ringClassField (conductorOrder K c) :=
      hmeet ⟨x₁.2, heq ▸ x₂.2⟩
    exact ⟨⟨x₁, hx⟩, hx₁⟩
  obtain ⟨x, hx⟩ := CMField2.fieldPoint_of_finitePointEval_range N τ ι hall
  exact ⟨ι, x, hx⟩

/-- **`cmField`**, in the binder form read by the headline's genus leaves. -/
theorem cmField_proved :
    ∀ (N : ℕ) [NeZero N], CMScope.CMFieldOfDefinitionScoped (X0Branch.model N) :=
  fun N _ => cmFieldOfDefinitionScoped_model N

end ZInQ.Manuscript.RC.CMBranch
