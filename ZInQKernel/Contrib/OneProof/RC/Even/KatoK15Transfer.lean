import ZInQKernel.Contrib.OneProof.RC.Even.KatoLambdaComponent
import ZInQKernel.Contrib.OneProof.RC.Even.KatoJIdeal

/-!
# Theorem 5.3, Lane RC11-even: Kato's (K15) at a height-one prime, read over `A_𝔭`

Kato's Theorem 13.4 (2) gives, at a height-one prime `𝔓` of `Λ_Kato = ℤ₂[Δ][[T]]` not containing
`2`, `ℓ_{Λ_𝔓}(𝐇²_{0,𝔓}) ≤ ℓ_{Λ_𝔓}(Λ_𝔓 / J_𝔓)`. The manuscript (tex ¶7, (K15)) reads this over the
localization `A_𝔭` of the real cyclotomic `A = Λ[1/2]`, with `J_𝔭 = (a)` for `z/1 = a e`. This file
proves the transfer, as used in the field `hK15` of `E4aRest`:

* `length_quotient_map_ringEquiv`: `ℓ_{R₁}(R₁/J) = ℓ_{R₂}(R₂/φ(J))` along a ring isomorphism `φ`;
* `length_eq_of_addEquiv_semilinear`: lengths agree along an additive isomorphism that is
  semilinear over `φ`;
* `k15_transfer`: a length bound `ℓ(M₁) ≤ ℓ(R₁/J)` transfers along such an isomorphism `M₁ ≃ M₂`
  when `φ(J) = (a)`;
* `katoLocalizationEquiv 𝔭`: `(Λ_Kato)_{katoPrime 𝔭} ≃+* A_𝔭` (`KatoLambdaComponent.lean`);
* `k15_at_prime` (PROVED): the composite statement. Suppose Kato's bound holds at
  `𝔓 = katoPrime 𝔭` with `J = iwasawaJ H¹ z` (`KatoJIdeal.lean`), `H¹` is finitely presented, and
  `H¹_𝔓` is free of rank one with `z/1 ↦ a`. Then for any `A_𝔭`-module `M` semilinearly isomorphic to
  `𝐇²_{0,𝔓}`, `ℓ_{A_𝔭}(M) ≤ ℓ_{A_𝔭}(A_𝔭/(φ a))`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even

/-- **Lengths agree along an additive isomorphism that is semilinear over a ring isomorphism**
(PROVED). -/
theorem length_eq_of_addEquiv_semilinear {R₁ R₂ M₁ M₂ : Type*} [CommRing R₁] [CommRing R₂]
    [AddCommGroup M₁] [Module R₁ M₁] [AddCommGroup M₂] [Module R₂ M₂] (φ : R₁ ≃+* R₂)
    (f : M₁ ≃+ M₂) (hf : ∀ (r : R₁) (x : M₁), f (r • x) = φ r • f x) :
    Module.length R₁ M₁ = Module.length R₂ M₂ := by
  let _ : RingHomInvPair (φ : R₁ →+* R₂) (φ.symm : R₂ →+* R₁) := RingHomInvPair.of_ringEquiv φ
  let _ : RingHomInvPair (φ.symm : R₂ →+* R₁) (φ : R₁ →+* R₂) := RingHomInvPair.of_ringEquiv_symm φ
  let g : M₁ ≃ₛₗ[(φ : R₁ →+* R₂)] M₂ :=
    { f with map_smul' := fun r x => by simpa using hf r x }
  exact length_eq_of_semilinearEquiv g

/-- **Lengths of quotients along a ring isomorphism** (PROVED). -/
theorem length_quotient_map_ringEquiv {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] (φ : R₁ ≃+* R₂)
    (J : Ideal R₁) :
    Module.length R₁ (R₁ ⧸ J) = Module.length R₂ (R₂ ⧸ J.map (φ : R₁ →+* R₂)) := by
  refine length_eq_of_addEquiv_semilinear φ
    (Ideal.quotientEquiv J (J.map (φ : R₁ →+* R₂)) φ rfl).toAddEquiv (fun r x => ?_)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.quotientEquiv J (J.map (φ : R₁ →+* R₂)) φ rfl (Ideal.Quotient.mk J r * Ideal.Quotient.mk J x) =
    Ideal.Quotient.mk _ (φ r) * Ideal.quotientEquiv J (J.map (φ : R₁ →+* R₂)) φ rfl (Ideal.Quotient.mk J x)
  rw [map_mul, Ideal.quotientEquiv_mk]

/-- **Transfer of a length bound along a ring isomorphism** (PROVED). -/
theorem k15_transfer {R₁ R₂ M₁ M₂ : Type*} [CommRing R₁] [CommRing R₂] [AddCommGroup M₁]
    [Module R₁ M₁] [AddCommGroup M₂] [Module R₂ M₂] (φ : R₁ ≃+* R₂) (f : M₁ ≃+ M₂)
    (hf : ∀ (r : R₁) (x : M₁), f (r • x) = φ r • f x) (J : Ideal R₁) (a : R₂)
    (hJ : J.map (φ : R₁ →+* R₂) = Ideal.span {a})
    (h : Module.length R₁ M₁ ≤ Module.length R₁ (R₁ ⧸ J)) :
    Module.length R₂ M₂ ≤ Module.length R₂ (R₂ ⧸ Ideal.span {a}) := by
  rw [← length_eq_of_addEquiv_semilinear φ f hf, ← hJ, ← length_quotient_map_ringEquiv φ J]
  exact h

attribute [local instance] lamHalfAlgebra

/-- **`(Λ_Kato)_{katoPrime 𝔭} ≃+* A_𝔭`** (from `katoLocalization_isLocalization`). -/
def katoLocalizationEquiv (𝔭 : Ideal lamHalf) [𝔭.IsPrime] :
    Localization.AtPrime (katoPrime 𝔭) ≃+* Localization.AtPrime 𝔭 :=
  letI := katoLocalizationAlgebra 𝔭
  haveI := katoLocalization_isLocalization 𝔭
  (IsLocalization.algEquiv (katoPrime 𝔭).primeCompl (Localization.AtPrime (katoPrime 𝔭))
    (Localization.AtPrime 𝔭)).toRingEquiv

theorem katoLocalizationEquiv_algebraMap (𝔭 : Ideal lamHalf) [𝔭.IsPrime] (x : KatoLam) :
    katoLocalizationEquiv 𝔭 (algebraMap KatoLam (Localization.AtPrime (katoPrime 𝔭)) x) =
      katoToLocalization 𝔭 x := by
  let _ := katoLocalizationAlgebra 𝔭
  have := katoLocalization_isLocalization 𝔭
  exact (IsLocalization.algEquiv (katoPrime 𝔭).primeCompl (Localization.AtPrime (katoPrime 𝔭))
    (Localization.AtPrime 𝔭)).commutes x

/-- **Kato's (K15) at `𝔓 = katoPrime 𝔭`, read over `A_𝔭`** (PROVED). Given Kato's bound at `𝔓`
for `J = iwasawaJ H z` with `H` finitely presented, a basis `e'` of `H_𝔓` and an `A_𝔭`-module `M`
semilinearly isomorphic to the `𝔓`-localized `𝐇²₀`, the bound holds over `A_𝔭` with
`J_𝔭 = (φ (e' (z/1)))`. -/
theorem k15_at_prime (𝔭 : Ideal lamHalf) [𝔭.IsPrime] {H : Type*} [AddCommGroup H] [Module KatoLam H]
    [Module.FinitePresentation KatoLam H] (z : H) {N : Type*} [AddCommGroup N]
    [Module (Localization.AtPrime (katoPrime 𝔭)) N]
    (hKato : Module.length (Localization.AtPrime (katoPrime 𝔭)) N ≤
      Module.length (Localization.AtPrime (katoPrime 𝔭))
        (Localization.AtPrime (katoPrime 𝔭) ⧸
          (iwasawaJ H z).map (algebraMap KatoLam (Localization.AtPrime (katoPrime 𝔭)))))
    (e' : LocalizedModule (katoPrime 𝔭).primeCompl H ≃ₗ[Localization.AtPrime (katoPrime 𝔭)]
      Localization.AtPrime (katoPrime 𝔭))
    {M : Type*} [AddCommGroup M] [Module (Localization.AtPrime 𝔭) M] (f : N ≃+ M)
    (hf : ∀ (r : Localization.AtPrime (katoPrime 𝔭)) (x : N),
      f (r • x) = katoLocalizationEquiv 𝔭 r • f x) :
    Module.length (Localization.AtPrime 𝔭) M ≤
      Module.length (Localization.AtPrime 𝔭)
        (Localization.AtPrime 𝔭 ⧸ Ideal.span
          {katoLocalizationEquiv 𝔭 (e' (LocalizedModule.mkLinearMap (katoPrime 𝔭).primeCompl H z))}) := by
  have hJ := iwasawaJ_map_eq_span (katoPrime 𝔭).primeCompl (Localization.AtPrime (katoPrime 𝔭))
    (LocalizedModule.mkLinearMap (katoPrime 𝔭).primeCompl H) e' z
  rw [hJ] at hKato
  refine k15_transfer (katoLocalizationEquiv 𝔭) f hf _ _ ?_ hKato
  rw [Ideal.map_span, Set.image_singleton]
  rfl

end ZInQ.Manuscript.RC.Even
