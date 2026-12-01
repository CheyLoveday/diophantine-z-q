import ZInQKernel.Contrib.OneProof.Ms7Mx.E25.Bridge

/-!
# Non-vacuity of the bridge `carayolThmADeterminant_of_ddt`

* `exists_place`: every number field has a place `λ ∣ ℓ` for every prime `ℓ` (the place cut out
  by any embedding into `ℚ̄_ℓ`), so the `λ`-quantifier of `CarayolThmADeterminant` is inhabited.
* `exists_ddt_data`: the data the bridge feeds into `DDTThm31ae` exist for every `f`, `ℓ`, `λ`:
  embeddings `ι_∞`, `ι_ℓ`, algebraic `α_n` with `ι_∞(α_n) = a_n`, `β_n` with `ι_∞(β_n) = ψ(n)`, and
  `ι_ℓ(α_n)` in the image of the embedding `K_{f,λ} → ℚ̄_ℓ`.
* `carayolThmADeterminant_level11`: the leaf at level `11`, from `DDTThm31ae`, for every newform
  of level `11` with number-field coefficients, every `ℓ` and every `λ ∣ ℓ`; with
  `exists_place` the place exists.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E25

open PkgI4 IsDedekindDomain NumberField

/-- **Places above `ℓ` exist.** For a number field `K` and a prime `ℓ`, the place cut out by
an embedding `K → ℚ̄_ℓ` contains `ℓ`. -/
theorem exists_place (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ lam : HeightOneSpectrum (𝓞 K), (ℓ : 𝓞 K) ∈ lam.asIdeal := by
  let τ : K →ₐ[ℚ] PadicAlgCl ℓ := IsAlgClosed.lift
  exact ⟨DSCoeffExt.place τ.toRingHom, DSCoeffExt.natCast_mem_placeIdeal τ.toRingHom⟩

attribute [local instance] algL finiteDimensional_adicCompletion

/-- **The data of the bridge exist** for every newform `f` with number-field coefficients, every
`ℓ` and every place `λ ∣ ℓ` of `K_f`. -/
theorem exists_ddt_data {N : ℕ} [NeZero N] (f : HeckeRing.GL2.Newform N 2)
    [NumberField (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))] (ℓ : ℕ) [Fact ℓ.Prime]
    (lam : HeightOneSpectrum (𝓞 (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))))
    [lam.asIdeal.LiesOver (vQ ℓ).asIdeal] :
    ∃ (ιC : Qbar →ₐ[ℚ] ℂ) (ιL : Qbar →ₐ[ℚ] PadicAlgCl ℓ) (α β : ℕ → Qbar),
      (∀ n : ℕ, ιC (α n) = (UpperHalfPlane.qExpansion 1 f.toCuspForm).coeff n) ∧
      (∀ n : ℕ, ιC (β n) = f.dirichletLift n) ∧
      ∀ n : ℕ, ∃ y, embL ℓ lam y = ιL (α n) := by
  let ιC : Qbar →ₐ[ℚ] ℂ := iotaC
  let α : ℕ → Qbar := fun n => DSCoeffExt.pre ιC (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))
    ⟨coeff (f.toCuspForm : CF N 2) n, DSCoeffExt.coeff_mem_coeffField _ n⟩
  have hβex : ∀ n : ℕ, ∃ y : Qbar, ιC y = f.dirichletLift n := fun n =>
    AlgHom.mem_fieldRange.1 (DSCoeffExt.mem_fieldRange_of_isIntegral ιC (isIntegral_dirichlet _ n))
  choose β hβ using hβex
  obtain ⟨ιL, hιL⟩ := exists_iotaL ιC (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))
    ((embL ℓ lam).toRingHom.comp
      (algebraMap (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))
        (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))))
  exact ⟨ιC, ιL, α, β, fun n => DSCoeffExt.ιC_pre ιC _ _, hβ, fun n => ⟨_, (hιL _).symm⟩⟩

/-- **The leaf at level `11` from `DDTThm31ae`**, for every newform of level `11` with
number-field coefficients, every prime `ℓ` and every place `λ ∣ ℓ`. -/
theorem carayolThmADeterminant_level11
    (hD : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTThm31ae)
    (f : HeckeRing.GL2.Newform 11 2) [NumberField (DSCoeffExt.coeffField (f.toCuspForm : CF 11 2))]
    (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ lam : HeightOneSpectrum (𝓞 (DSCoeffExt.coeffField (f.toCuspForm : CF 11 2))),
      (ℓ : 𝓞 (DSCoeffExt.coeffField (f.toCuspForm : CF 11 2))) ∈ lam.asIdeal ∧
      ∃ ρ : GQ →* GL (Fin 2) (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF 11 2))),
        Continuous ρ ∧
        ∀ (p : ℕ), p.Prime → ∀ (hpN : p.Coprime 11), ¬ p ∣ ℓ →
          (∀ v : ValuationSubring Qbar, LiesOver v p →
            ∀ σ ∈ v.inertiaSubgroup ℚ, ρ ((σ : v.decompositionSubgroup ℚ) : GQ) = 1) ∧
          ∀ (v : ValuationSubring Qbar) (σ : GQ), LiesOver v p → IsArithFrob σ v p →
            (ρ σ : Matrix (Fin 2) (Fin 2)
              (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF 11 2)))).trace =
              algebraMap (DSCoeffExt.coeffField (f.toCuspForm : CF 11 2))
                (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF 11 2)))
                ⟨coeff (f.toCuspForm : CF 11 2) p, DSCoeffExt.coeff_mem_coeffField _ p⟩ ∧
            ∃ c : DSCoeffExt.coeffField (f.toCuspForm : CF 11 2),
              (c : ℂ) = (p : ℂ) * ((f.χ (ZMod.unitOfCoprime p hpN) : ℂˣ) : ℂ) ∧
              (ρ σ : Matrix (Fin 2) (Fin 2)
                (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF 11 2)))).det =
                algebraMap (DSCoeffExt.coeffField (f.toCuspForm : CF 11 2))
                  (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF 11 2))) c := by
  obtain ⟨lam, hl⟩ := exists_place (DSCoeffExt.coeffField (f.toCuspForm : CF 11 2)) ℓ
  exact ⟨lam, hl, carayolThmADeterminant_of_ddt hD 11 f ℓ lam hl⟩

end ZInQ.Contrib.OneProof.Ms7Mx.E25
