import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.OPLocalGal
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.OPPlaces
import ZInQKernel.Contrib.OneProof.Ms7Mx.R16.QuadSplitFrob

/-!
# S2-OP: the moving exponent is odd on inertia at both moving places (M2)

Manuscript `diophantine_zq.tex`, tex 2729–2731 (the moving exponent is onto on inertia at a place
above `r_s`), tex 2781–2790 (the conjugation inverts it), tex 3756–3779 (`ψ_s(τ)` odd at the moving
places, so `c − 1 = t · unit`).

Frame-independent: a family moving character `Ψ`, an actual conjugation `Cc` of the moving support
with `κ ≠ 1` inverting `ψ_s`, and the conjugation of inertia groups at `v ↦ κ(v)` (taken as the
hypothesis `hCI` in the exact form a2's transport exports).

* `exists_inertia_one_placeR`, `exists_inertia_one_conjPlace`: an inertia element with value `1`
  at `placeR s` and at its conjugate;
* `moving_place_cases`: in a quadratic field every place above `r_s` is `placeR s` or its conjugate;
* **M2** `psi_odd_moving`: for an Iwasawa triple `(φ, σ, P)` at any place above `r_s`,
  `ψ_s(σ)` is odd.

Kinds: PROVED (from the named hypotheses).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW.OP

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.CoefModules (ActualConj conjPlace)
open ZInQ.Manuscript.RC.Local (IsIwasawaTriple)

variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} {Q : Finset ℕ}

/-- At `placeR s`, some inertia element has moving value `1`. -/
theorem exists_inertia_one_placeR (Ψ : FamilyMovingCharacter K ℓ Q) (s : ℕ) :
    ∃ σ ∈ TauCeti.inertiaSubgroup ((Ψ.placeR s).adicCompletion K),
      Ψ.ψ s (locMap K (Ψ.Sr s) (Ψ.placeR s) σ) = Multiplicative.ofAdd 1 :=
  Ψ.inertia_onto s 1

/-- **At the conjugate of `placeR s`**, some inertia element has moving value `1`, from the
inversion by the conjugation and the conjugation of inertia groups. -/
theorem exists_inertia_one_conjPlace (Ψ : FamilyMovingCharacter K ℓ Q) (s : ℕ)
    (Cc : ActualConj K (Ψ.Sr s))
    (hconj : ∀ g, Ψ.ψ s (Cc.conj g) = (Ψ.ψ s g)⁻¹)
    (hCI : ∀ σ : Gloc K (Ψ.placeR s), σ ∈ TauCeti.inertiaSubgroup ((Ψ.placeR s).adicCompletion K) →
      ∃ σ' : Gloc K (conjPlace Cc.κ (Ψ.placeR s)),
        σ' ∈ TauCeti.inertiaSubgroup ((conjPlace Cc.κ (Ψ.placeR s)).adicCompletion K) ∧
        ∃ γ : GKS K (Ψ.Sr s), locMap K (Ψ.Sr s) (conjPlace Cc.κ (Ψ.placeR s)) σ' =
          γ * Cc.conj (locMap K (Ψ.Sr s) (Ψ.placeR s) σ) * γ⁻¹) :
    ∃ σ ∈ TauCeti.inertiaSubgroup ((conjPlace Cc.κ (Ψ.placeR s)).adicCompletion K),
      Ψ.ψ s (locMap K (Ψ.Sr s) (conjPlace Cc.κ (Ψ.placeR s)) σ) = Multiplicative.ofAdd 1 := by
  obtain ⟨σ₀, hσ₀, h₀⟩ := exists_inertia_one_placeR Ψ s
  obtain ⟨σ', hσ', γ, hγ⟩ := hCI σ₀ hσ₀
  refine ⟨σ'⁻¹, Subgroup.inv_mem _ hσ', ?_⟩
  rw [map_inv, map_inv, hγ, map_mul, map_mul, map_inv, hconj, h₀]
  rw [mul_comm (Ψ.ψ s γ), mul_assoc, mul_inv_cancel, mul_one, inv_inv]

/-- **The places above the moving prime**: in a quadratic field with a non-trivial conjugation,
a place above `r_s` is `placeR s` or its conjugate. -/
theorem moving_place_cases (Ψ : FamilyMovingCharacter K ℓ Q) (s : ℕ)
    (hK : Module.finrank ℚ K = 2) (κ : K ≃+* K) (hκ : κ ≠ RingEquiv.refl K)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∈ placesOf K (Ψ.r s : ℤ)) :
    v = Ψ.placeR s ∨ v = conjPlace κ (Ψ.placeR s) := by
  by_cases h : v = Ψ.placeR s
  · exact Or.inl h
  · exact Or.inr (ZInQKernel.OneProof.R16.QuadSplit.conjPlace_eq_of_ne hK κ hκ (Ψ.r s)
      (Ψ.r_prime s) v (Ψ.placeR s) hv (Ψ.placeR_over s) h).symm

/-- The moving exponent read on the local Galois group has open kernel. -/
theorem isOpen_ker_psi_loc (Ψ : FamilyMovingCharacter K ℓ Q) (s : ℕ)
    (v : HeightOneSpectrum (𝓞 K)) :
    IsOpen (((Ψ.ψ s).comp (locMap K (Ψ.Sr s) v).toMonoidHom).ker : Set (Gloc K v)) :=
  (Ψ.ψ_open s).preimage (locMap K (Ψ.Sr s) v).continuous

/-- **M2.** At every place `v` above `r_s` (`s ≥ 1`), for an Iwasawa triple `(φ, σ, P)` at `v`,
the moving exponent `ψ_s(σ)` is odd. -/
theorem psi_odd_moving (Ψ : FamilyMovingCharacter K ℓ Q) {s : ℕ} (hs : 1 ≤ s)
    (hK : Module.finrank ℚ K = 2) (Cc : ActualConj K (Ψ.Sr s)) (hκ : Cc.κ ≠ RingEquiv.refl K)
    (hconj : ∀ g, Ψ.ψ s (Cc.conj g) = (Ψ.ψ s g)⁻¹)
    (hCI : ∀ σ : Gloc K (Ψ.placeR s), σ ∈ TauCeti.inertiaSubgroup ((Ψ.placeR s).adicCompletion K) →
      ∃ σ' : Gloc K (conjPlace Cc.κ (Ψ.placeR s)),
        σ' ∈ TauCeti.inertiaSubgroup ((conjPlace Cc.κ (Ψ.placeR s)).adicCompletion K) ∧
        ∃ γ : GKS K (Ψ.Sr s), locMap K (Ψ.Sr s) (conjPlace Cc.κ (Ψ.placeR s)) σ' =
          γ * Cc.conj (locMap K (Ψ.Sr s) (Ψ.placeR s) σ) * γ⁻¹)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∈ placesOf K (Ψ.r s : ℤ))
    {φ σ : Gloc K v} {P : Subgroup (Gloc K v)} (hT : IsIwasawaTriple K v φ σ P)
    (h2 : (2 : 𝓞 K) ∉ v.asIdeal) :
    Odd (Multiplicative.toAdd (Ψ.ψ s (locMap K (Ψ.Sr s) v σ))).val := by
  have hex : ∃ σ' ∈ TauCeti.inertiaSubgroup (v.adicCompletion K),
      Ψ.ψ s (locMap K (Ψ.Sr s) v σ') = Multiplicative.ofAdd 1 := by
    rcases moving_place_cases Ψ s hK Cc.κ hκ hv with h | h
    · subst h
      exact exists_inertia_one_placeR Ψ s
    · subst h
      exact exists_inertia_one_conjPlace Ψ s Cc hconj hCI
  obtain ⟨σ', hσ', h1⟩ := hex
  exact iwasawa_tame_odd hT h2 (m := 2 * s) (by omega)
    ((Ψ.ψ s).comp (locMap K (Ψ.Sr s) v).toMonoidHom) (isOpen_ker_psi_loc Ψ s v) hσ' h1

end ZInQ.Contrib.OneProof.Ms7Mx.SPW.OP
