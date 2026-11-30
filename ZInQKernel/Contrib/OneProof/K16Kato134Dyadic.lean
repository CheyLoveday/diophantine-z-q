import ZInQKernel.Contrib.OneProof.K16KatoPsiEquiv
import ZInQKernel.Contrib.OneProof.K16Kato134Two
import ZInQKernel.Contrib.OneProof.K16LengthTransport

/-! # Transport of Kato 13.4 (2) along the dyadic twist `ψ`

For `ρ₁ = ψ · ρ₀` (`ψ = ψ̄ ∘ χ₁ ∘ q₁`, `ψ̄ : (ℤ/8)ˣ → ℤˣ`; e.g. `χ₋₄`), the twist `Ψ = katoPsiTwEquiv`
is a `τ`-semilinear equivalence `𝐇^q(T, ρ₀) ≃ 𝐇^q(T, ρ₁)` for the ring automorphism
`τ = katoPsiTau ψ̄` (read on `Λ = KatoLam` through `katoFullEquiv`: `katoPsiTauLam`). A length bound of
Kato 13.4 (2) for `(T, ρ₀)` at every height-one prime `𝔮 ∌ 2` therefore gives the same bound for
`(T, ρ₁)`, with `𝔮 ↦ τ(𝔮)` (`τ` permutes the height-one primes and fixes `2`), the `𝐇²₀` transported
along `Ψ` and the class `Ψ(z₁)`:

* `katoPsiTauLam`, `katoPsiTwEquivLam` (the `KatoLam`-semilinear form), `katoLinEquivLam`;
* **`kato134Two_psi_transport`** (PROVED): from the bound for `(ker loc₀, J(𝐇¹(T ⊗ ℤ₂[(ℤ/1)ˣ]), z₁))`
  and `ker loc₁ = Ψ(ker loc₀)` (as sets), the bound for `(ker loc₁, J(𝐇¹(T, ρ₁), Ψ(aug z₁)))`, where
  `aug : 𝐇¹(T ⊗ ℤ₂[(ℤ/1)ˣ]) ≃ 𝐇¹(T)` is any `Λ`-linear equivalence (the augmentation).

The hypothesis `hker` is the compatibility of the concrete local maps with the twist (the C2 lane's
`katoR1LocTate_ker_psiTw`); the identification of `Ψ(aug z₁)` with the receiver's class is lane (b)'s
`katoZDDyNat_eq_psi`.

Local instances: `RingHomInvPair.of_ringEquiv`, `RingHomInvPair.of_ringEquiv_symm`.
-/

noncomputable section

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

namespace ZInQ.Contrib.K16Kato134

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.Even ZInQ.Contrib.K16LocalCone
  ZInQ.Contrib.K16KatoTwist ZInQ.Contrib.KatoDeltaComponent

/-- `τ = katoPsiTau ψ̄` on `KatoLam` (through `katoFullEquiv`). -/
def katoPsiTauLam (ψb : FullGroup 1 →* ℤˣ) : KatoLam ≃+* KatoLam :=
  (katoFullEquiv.trans (katoPsiTau ψb)).trans katoFullEquiv.symm

theorem katoFullEquiv_psiTauLam (ψb : FullGroup 1 →* ℤˣ) (r : KatoLam) :
    katoFullEquiv (katoPsiTauLam ψb r) = katoPsiTau ψb (katoFullEquiv r) := by
  simp [katoPsiTauLam]

section Lam

variable {T : Type} [AddCommGroup T] [Module ℤ_[2] T] {M : ℕ} [NeZero M]

/-- A `fullIwasawaRing`-linear equivalence of Kato objects, read `KatoLam`-linearly. -/
def katoLinEquivLam {T' : Type} [AddCommGroup T'] [Module ℤ_[2] T']
    {ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T)}
    {ρ' : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T' →ₗ[ℤ_[2]] T')}
    {hc : KatoContinuous T ρ} {hc' : KatoContinuous T' ρ'} {q : ℕ}
    (a : katoNATH M T ρ hc q ≃ₗ[fullIwasawaRing] katoNATH M T' ρ' hc' q) :
    katoNATH M T ρ hc q ≃ₗ[KatoLam] katoNATH M T' ρ' hc' q :=
  { a.toAddEquiv with
    map_smul' := fun r x => a.map_smul (katoFullEquiv r) x }

end Lam

variable (M : ℕ) [NeZero M] (ψb : FullGroup 1 →* ℤˣ) (ψ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ)
  (hψ : ∀ σ, ψ σ = ψb (deltaCChi 1 (katoGBQ 1 σ)))
  (T : Type) [AddCommGroup T] [Module ℤ_[2] T]
  (ρ₀ ρ₁ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T))
  (hρ : ∀ σ, ρ₁ σ = (((ψ σ : ℤˣ) : ℤ) : ℤ_[2]) • ρ₀ σ)
  (hc₀ : KatoContinuous T ρ₀) (hc₁ : KatoContinuous T ρ₁)

/-- **The ψ-twist, `KatoLam`-semilinear for `katoPsiTauLam`.** -/
def katoPsiTwEquivLam (q : ℕ) :
    katoNATH M T ρ₀ hc₀ q ≃ₛₗ[((katoPsiTauLam ψb : KatoLam ≃+* KatoLam) : KatoLam →+* KatoLam)]
      katoNATH M T ρ₁ hc₁ q :=
  { (katoPsiTwEquiv M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁).toAddEquiv with
    map_smul' := fun r x => by
      change katoPsiTwEquiv M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ (katoFullEquiv r • x) =
        katoFullEquiv (katoPsiTauLam ψb r) • katoPsiTwEquiv M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ x
      rw [LinearEquiv.map_smulₛₗ, katoFullEquiv_psiTauLam]
      rfl }

theorem katoPsiTwEquivLam_apply (q : ℕ) (x : katoNATH M T ρ₀ hc₀ q) :
    katoPsiTwEquivLam M ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ q x =
      katoPsiTwH M q ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ x := rfl

/-- **Kato 13.4 (2) transported along the ψ-twist** (PROVED). -/
theorem kato134Two_psi_transport {Hloc₀ Hloc₁ : Type} [AddCommGroup Hloc₀]
    [Module fullIwasawaRing Hloc₀] [AddCommGroup Hloc₁] [Module fullIwasawaRing Hloc₁]
    (loc₀ : katoNATH M T ρ₀ hc₀ 2 →ₗ[fullIwasawaRing] Hloc₀)
    (loc₁ : katoNATH M T ρ₁ hc₁ 2 →ₗ[fullIwasawaRing] Hloc₁)
    (hker : {x | loc₁ x = 0} = katoPsiTwH M 2 ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ '' {x | loc₀ x = 0})
    (z₁ : katoZSHgen T ρ₀ hc₀ M 1)
    (aug : katoZSHgen T ρ₀ hc₀ M 1 ≃ₗ[fullIwasawaRing] katoNATH M T ρ₀ hc₀ 1)
    (hK : ∀ (𝔮 : Ideal KatoLam) [𝔮.IsPrime], 𝔮.height = 1 → (2 : KatoLam) ∉ 𝔮 →
      Module.length (Localization.AtPrime 𝔮)
          (LocalizedModule 𝔮.primeCompl (katoKerLoc ρ₀ hc₀ M loc₀)) ≤
        Module.length (Localization.AtPrime 𝔮)
          (Localization.AtPrime 𝔮 ⧸
            (iwasawaJ (katoZSHgen T ρ₀ hc₀ M 1) z₁).map
              (algebraMap KatoLam (Localization.AtPrime 𝔮)))) :
    ∀ (𝔮 : Ideal KatoLam) [𝔮.IsPrime], 𝔮.height = 1 → (2 : KatoLam) ∉ 𝔮 →
      Module.length (Localization.AtPrime 𝔮)
          (LocalizedModule 𝔮.primeCompl (katoKerLoc ρ₁ hc₁ M loc₁)) ≤
        Module.length (Localization.AtPrime 𝔮)
          (Localization.AtPrime 𝔮 ⧸
            (iwasawaJ (katoNATH M T ρ₁ hc₁ 1)
              (katoPsiTwH M 1 ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ (aug z₁))).map
              (algebraMap KatoLam (Localization.AtPrime 𝔮))) := by
  set τ := katoPsiTauLam ψb
  set e2 := katoPsiTwEquivLam M ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ 2
  set e1 := katoPsiTwEquivLam M ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ 1
  have hK1 : katoKerLoc ρ₁ hc₁ M loc₁ =
      (katoKerLoc ρ₀ hc₀ M loc₀).map (e2 : katoNATH M T ρ₀ hc₀ 2 →ₛₗ[(τ : KatoLam →+* KatoLam)] _) := by
    apply SetLike.coe_injective
    rw [coe_submodule_map]
    exact hker
  have hJ : iwasawaJ (katoNATH M T ρ₁ hc₁ 1) (katoPsiTwH M 1 ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ (aug z₁)) =
      (iwasawaJ (katoZSHgen T ρ₀ hc₀ M 1) z₁).map τ := by
    have h1 := iwasawaJ_semilinearEquiv τ e1 (katoLinEquivLam aug z₁)
    have h0 := iwasawaJ_semilinearEquiv (RingEquiv.refl KatoLam)
      (katoLinEquivLam aug : _ ≃ₛₗ[((RingEquiv.refl KatoLam : KatoLam ≃+* KatoLam) :
        KatoLam →+* KatoLam)] _) z₁
    have hrefl : ∀ I : Ideal KatoLam, I.map (RingEquiv.refl KatoLam) = I := fun I => by
      ext x
      rw [Ideal.mem_map_of_equiv]
      exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
    rw [hrefl] at h0
    rw [← katoPsiTwEquivLam_apply M ψb ψ hψ T ρ₀ ρ₁ hρ hc₀ hc₁ 1]
    change iwasawaJ _ (e1 (katoLinEquivLam aug z₁)) = _
    rw [h1]
    exact congrArg (fun I => Ideal.map (τ : KatoLam →+* KatoLam) I) h0
  intro 𝔮' _ hh h2
  obtain ⟨𝔮, h𝔮, rfl⟩ : ∃ 𝔮 : Ideal KatoLam, 𝔮.IsPrime ∧ 𝔮.map τ = 𝔮' :=
    ⟨𝔮'.comap τ, inferInstance, Ideal.map_comap_of_surjective τ τ.surjective 𝔮'⟩
  have hh' : 𝔮.height = 1 := by rwa [RingEquiv.height_map] at hh
  have h2' : (2 : KatoLam) ∉ 𝔮 := fun h => h2 ((mem_map_equiv_iff τ 𝔮 2).2 (by rw [map_ofNat]; exact h))
  have key := hK 𝔮 hh' h2'
  rw [length_localizedModule_submodule_map_eq τ e2 _ 𝔮,
    length_quotient_map_eq τ (iwasawaJ (katoZSHgen T ρ₀ hc₀ M 1) z₁) 𝔮] at key
  rw [hK1, hJ]
  exact key

end ZInQ.Contrib.K16Kato134
