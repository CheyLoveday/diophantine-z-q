import ZInQKernel.Contrib.OneProof.RC.Even.KatoK15Transfer

/-!
# Theorem 5.3, Lane RC11-even: (K15) for every identification `e : M_j ≃ A_𝔭`

The receiver's (K15) quantifies over every `A_𝔭`-linear identification `e : M_j ≃ A_𝔭`, while
Kato's 13.4(2) (through `k15_at_prime`) is read at one fixed identification. Any two
identifications differ by a unit, so the ideal `(e y)` does not depend on `e`
(`span_singleton_eq_of_linearEquiv`, PROVED), and the bound at one `e₀` gives it at every `e`
(`length_le_forall_of_one`, PROVED).
-/

namespace ZInQ.Manuscript.RC.Even

/-- **`(e y)` does not depend on the identification `e : M ≃ R`** (PROVED). -/
theorem span_singleton_eq_of_linearEquiv {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (e₁ e₂ : M ≃ₗ[R] R) (y : M) : Ideal.span {e₂ y} = Ideal.span {e₁ y} := by
  let f : R ≃ₗ[R] R := e₁.symm.trans e₂
  have hf : ∀ r : R, f r = r * f 1 := by
    intro r
    have := f.map_smul r 1
    rw [smul_eq_mul, mul_one, smul_eq_mul] at this
    exact this
  have hu : IsUnit (f 1) := by
    have h1 := hf (f.symm 1)
    rw [LinearEquiv.apply_symm_apply] at h1
    exact ⟨⟨f 1, f.symm 1, by rw [mul_comm]; exact h1.symm, h1.symm⟩, rfl⟩
  have hy : e₂ y = e₁ y * f 1 := by
    rw [← hf]
    simp [f]
  rw [hy]
  exact Ideal.span_singleton_mul_right_unit hu _

/-- **The bound at one identification gives it at all** (PROVED). -/
theorem length_le_forall_of_one {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e₀ : M ≃ₗ[R] R) (y : M)
    (h : Module.length R N ≤ Module.length R (R ⧸ Ideal.span {e₀ y})) :
    ∀ e : M ≃ₗ[R] R, Module.length R N ≤ Module.length R (R ⧸ Ideal.span {e y}) := by
  intro e
  rw [span_singleton_eq_of_linearEquiv e₀ e y]
  exact h

attribute [local instance] lamHalfAlgebra

/-- **(K15) at the receiver from Kato's bound at `katoPrime 𝔭`** (PROVED: assembly). Kato's
13.4(2) bounds the `katoPrime 𝔭`-localized kernel `X_𝔮` by `Λ_𝔮 ⧸ J_𝔮`, `J = iwasawaJ H c`.
Given:
* `f : X_𝔮 ≃+ K`, semilinear along `katoLocalizationEquiv 𝔭`, onto the receiver's `K = ker loc`;
* `B : H_𝔮 ≃+ M_j`, semilinear (the cone identification `M_j ≃ A_𝔭 ⊗ H` with
  `A_𝔭 ⊗ H ≃ H_𝔮`);
* one identification `eC : M_j ≃ A_𝔭` and an `A_𝔭`-automorphism `φ` with `y = φ (B (c/1))`;

the bound `length K ≤ length (A_𝔭 ⧸ (e y))` holds for every `e : M_j ≃ A_𝔭`. -/
theorem k15_receiver_of_kato (𝔭 : Ideal lamHalf) [𝔭.IsPrime] {H : Type*} [AddCommGroup H]
    [Module KatoLam H] [Module.FinitePresentation KatoLam H] (c : H) {X : Type*} [AddCommGroup X]
    [Module KatoLam X]
    (hKato : Module.length (Localization.AtPrime (katoPrime 𝔭))
        (LocalizedModule (katoPrime 𝔭).primeCompl X) ≤
      Module.length (Localization.AtPrime (katoPrime 𝔭))
        (Localization.AtPrime (katoPrime 𝔭) ⧸
          (iwasawaJ H c).map (algebraMap KatoLam (Localization.AtPrime (katoPrime 𝔭)))))
    {Mj K : Type*} [AddCommGroup Mj] [Module (Localization.AtPrime 𝔭) Mj] [AddCommGroup K]
    [Module (Localization.AtPrime 𝔭) K]
    (f : LocalizedModule (katoPrime 𝔭).primeCompl X ≃+ K)
    (hf : ∀ (r : Localization.AtPrime (katoPrime 𝔭)) (x), f (r • x) = katoLocalizationEquiv 𝔭 r • f x)
    (B : LocalizedModule (katoPrime 𝔭).primeCompl H ≃+ Mj)
    (hB : ∀ (r : Localization.AtPrime (katoPrime 𝔭)) (m), B (r • m) = katoLocalizationEquiv 𝔭 r • B m)
    (eC : Mj ≃ₗ[Localization.AtPrime 𝔭] Localization.AtPrime 𝔭) (y : Mj)
    (φ : Mj ≃ₗ[Localization.AtPrime 𝔭] Mj)
    (hy : y = φ (B (LocalizedModule.mkLinearMap (katoPrime 𝔭).primeCompl H c))) :
    ∀ e : Mj ≃ₗ[Localization.AtPrime 𝔭] Localization.AtPrime 𝔭,
      Module.length (Localization.AtPrime 𝔭) K ≤
        Module.length (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔭 ⧸ Ideal.span {e y}) := by
  let κ := katoLocalizationEquiv 𝔭
  let e' : LocalizedModule (katoPrime 𝔭).primeCompl H ≃ₗ[Localization.AtPrime (katoPrime 𝔭)]
      Localization.AtPrime (katoPrime 𝔭) :=
    { toFun := fun m => κ.symm (eC (B m))
      invFun := fun r => B.symm (eC.symm (κ r))
      left_inv := fun m => by simp
      right_inv := fun r => by simp
      map_add' := fun m m' => by simp
      map_smul' := fun r m => by
        rw [hB, LinearEquiv.map_smul, smul_eq_mul, map_mul, RingEquiv.symm_apply_apply,
          smul_eq_mul, RingHom.id_apply] }
  have hk := k15_at_prime 𝔭 c hKato e' f hf
  have hval : κ (e' (LocalizedModule.mkLinearMap (katoPrime 𝔭).primeCompl H c)) =
      eC (B (LocalizedModule.mkLinearMap (katoPrime 𝔭).primeCompl H c)) := by
    simp [e', κ]
  rw [hval] at hk
  intro e
  subst hy
  have hs := span_singleton_eq_of_linearEquiv eC (φ.trans e)
    (B (LocalizedModule.mkLinearMap (katoPrime 𝔭).primeCompl H c))
  rw [LinearEquiv.trans_apply] at hs
  rw [hs]
  exact hk

/-- **A rank-one torsion-free finite module over a PID is the ring** (PROVED). -/
theorem exists_linearEquiv_self_of_rank_one {R M : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    [NoZeroSMulDivisors R M] (h : Module.finrank R M = 1) : Nonempty (M ≃ₗ[R] R) := by
  have : Module.Free R M := Module.free_of_finite_type_torsion_free'
  exact ⟨(Module.finBasisOfFinrankEq R M h).equivFun.trans (LinearEquiv.funUnique (Fin 1) R R)⟩

end ZInQ.Manuscript.RC.Even
