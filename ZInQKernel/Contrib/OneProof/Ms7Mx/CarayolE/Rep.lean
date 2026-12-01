import ZInQKernel.Contrib.OneProof.Ms7Mx.E25.Bridge
import ZInQKernel.Contrib.OneProof.MsEvenModel.BridgeBLine

/-!
# The Darmon–Diamond–Taylor representation behind `carayolE`

`ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTThm31ae` (Darmon–Diamond–Taylor, *Fermat's Last
Theorem*, Thm 3.1 (a), (e)) gives, for a weight-two newform `f` of level `N`, a prime `ℓ`, embeddings
`ι_∞ : ℚ̄ → ℂ`, `ι_ℓ : ℚ̄ → ℚ̄_ℓ` and a finite extension `K` of `ℚ_ℓ`, one continuous
`ρ : G_ℚ → GL₂(ℚ̄_ℓ)` with entries in `K(ι_ℓ(a_n))`, satisfying (a) at every `p ∤ Nℓ` and (e) at every
`p ≠ ℓ` with `p ∥ N`.

This file fixes the choices of the E25 coefficient bridge (`Ms7Mx.E25`) once and for all, so that
every clause of `Ms7E14.CarayolThmAJointDetE` can be proved for the SAME representation:
* `alpha`, `beta`: `ι_∞`-preimages of the coefficients `a_n` and of the character values `ψ(n)`;
* `iotaL`: an embedding `ι_ℓ` extending `j ∘ ι_∞⁻¹` on `K_f`, where `j : K_{f,λ} → ℚ̄_ℓ` is `E25.embL`;
* `ddtRep`: the representation of `DDTThm31ae` for these choices and `K = ℚ_ℓ`;
* `rhoL := j⁻¹ ∘ ddtRep : G_ℚ → GL₂(K_{f,λ})` (`E25.pullRep`), continuous;
* `detClause_rhoL`: the determinant clause `BridgeB.DetClause` for `rhoL` (the E25 argument).

The inertia-determinant clause is in `CarayolE.InertiaDet`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.CarayolE

open PkgI4 IsDedekindDomain NumberField Polynomial
open ZInQ.Contrib.OneProof.Ms7Mx.E25
open ZInQ.Manuscript.PoleS12.HRankTwist.Local (DDTThm31ae)
open ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.BridgeA (chiF natCast_mul_chiF)

attribute [local instance] algL finiteDimensional_adicCompletion

section Choices

variable {N : ℕ} [NeZero N] (f : HeckeRing.GL2.Newform N 2)

theorem exists_beta (n : ℕ) : ∃ y : Qbar, iotaC y = f.dirichletLift n :=
  AlgHom.mem_fieldRange.1 (DSCoeffExt.mem_fieldRange_of_isIntegral iotaC (isIntegral_dirichlet _ n))

/-- `β_n := ι_∞⁻¹(ψ(n))`, the algebraic character values. -/
def beta (n : ℕ) : Qbar := (exists_beta f n).choose

theorem iotaC_beta (n : ℕ) : iotaC (beta f n) = f.dirichletLift n :=
  (exists_beta f n).choose_spec

variable [NumberField (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))]

/-- `α_n := ι_∞⁻¹(a_n)`, the algebraic Fourier coefficients (the choice made in E25). -/
def alpha (n : ℕ) : Qbar :=
  DSCoeffExt.pre iotaC (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))
    ⟨coeff (f.toCuspForm : CF N 2) n, DSCoeffExt.coeff_mem_coeffField _ n⟩

theorem iotaC_alpha (n : ℕ) :
    iotaC (alpha f n) = (UpperHalfPlane.qExpansion 1 f.toCuspForm).coeff n :=
  DSCoeffExt.ιC_pre iotaC _ _

variable (ℓ : ℕ) [Fact ℓ.Prime]
  (lam : HeightOneSpectrum (𝓞 (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))))
  [lam.asIdeal.LiesOver (vQ ℓ).asIdeal]

/-- `ι_ℓ : ℚ̄ → ℚ̄_ℓ` extending `j ∘ ι_∞⁻¹` on `K_f` (`E25.exists_iotaL`). -/
def iotaL : Qbar →ₐ[ℚ] PadicAlgCl ℓ :=
  (exists_iotaL iotaC (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))
    ((embL ℓ lam).toRingHom.comp
      (algebraMap (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))
        (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))))).choose

theorem iotaL_pre (x : DSCoeffExt.coeffField (f.toCuspForm : CF N 2)) :
    iotaL f ℓ lam (DSCoeffExt.pre iotaC (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)) x) =
      embL ℓ lam (algebraMap (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))
        (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))) x) :=
  (exists_iotaL iotaC (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))
    ((embL ℓ lam).toRingHom.comp
      (algebraMap (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))
        (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))))).choose_spec x

/-- **The DDT representation** for the choices above and `K = ℚ_ℓ`. -/
def ddtRep (hD : DDTThm31ae) : GaloisRep ℓ 2 :=
  (hD N f ℓ iotaC (iotaL f ℓ lam) (alpha f) (beta f) (iotaC_alpha f) (iotaC_beta f) ⊥
    inferInstance).choose

/-- The entries of `ddtRep` lie in `ℚ_ℓ(ι_ℓ(α_n))` (first conjunct of `DDTThm31ae`). -/
theorem ddtRep_entries (hD : DDTThm31ae) (σ : GQ) (i j : Fin 2) :
    (ddtRep f ℓ lam hD).mat σ i j ∈ IntermediateField.adjoin ℚ_[ℓ]
      (((⊥ : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) : Set (PadicAlgCl ℓ)) ∪
        Set.range fun n => iotaL f ℓ lam (alpha f n)) :=
  (hD N f ℓ iotaC (iotaL f ℓ lam) (alpha f) (beta f) (iotaC_alpha f) (iotaC_beta f) ⊥
    inferInstance).choose_spec.1 σ i j

/-- DDT (a) for `ddtRep`: unramified at `p ∤ Nℓ`, with the Frobenius characteristic polynomial. -/
theorem ddtRep_good (hD : DDTThm31ae) (p : ℕ) (hp : p.Prime) (hpN : ¬ p ∣ N * ℓ) :
    (ddtRep f ℓ lam hD).UnramifiedAt p ∧
      ∀ (v : ValuationSubring Qbar) (σ : GQ), PkgI4.LiesOver v p → PkgI4.IsArithFrob σ v p →
        ((ddtRep f ℓ lam hD).mat σ).charpoly =
          X ^ 2 - C (iotaL f ℓ lam (alpha f p)) * X + C ((p : PadicAlgCl ℓ) * iotaL f ℓ lam (beta f p)) :=
  (hD N f ℓ iotaC (iotaL f ℓ lam) (alpha f) (beta f) (iotaC_alpha f) (iotaC_beta f) ⊥
    inferInstance).choose_spec.2.1 p hp hpN

/-- The entries of `ddtRep` lie in `j(K_{f,λ})`. -/
theorem ddtRep_entriesIn (hD : DDTThm31ae) : EntriesIn lam (ddtRep f ℓ lam hD) := by
  have hle : IntermediateField.adjoin ℚ_[ℓ]
      (((⊥ : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) : Set (PadicAlgCl ℓ)) ∪
        Set.range fun n => iotaL f ℓ lam (alpha f n)) ≤ (embL ℓ lam).fieldRange := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (hx | ⟨n, rfl⟩)
    · obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 hx
      exact ⟨algebraMap _ _ r, (embL ℓ lam).commutes r⟩
    · exact ⟨_, (iotaL_pre f ℓ lam _).symm⟩
  exact fun σ i j => AlgHom.mem_fieldRange.1 (hle (ddtRep_entries f ℓ lam hD σ i j))

/-- **`ρ_λ := j⁻¹ ∘ ddtRep : G_ℚ → GL₂(K_{f,λ})`.** -/
def rhoL (hD : DDTThm31ae) :
    GQ →* GL (Fin 2) (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))) :=
  pullRep (ddtRep f ℓ lam hD) (ddtRep_entriesIn f ℓ lam hD)

theorem continuous_rhoL (hD : DDTThm31ae) : Continuous (rhoL f ℓ lam hD) :=
  continuous_pullRep _ _

theorem embL_trace_rhoL (hD : DDTThm31ae) (σ : GQ) :
    embL ℓ lam ((rhoL f ℓ lam hD σ : GL (Fin 2) (lam.adicCompletion
      (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))) :
        Matrix (Fin 2) (Fin 2) (lam.adicCompletion
          (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))).trace =
      ((ddtRep f ℓ lam hD).mat σ).trace :=
  embL_trace_pullRep _ σ

theorem embL_det_rhoL (hD : DDTThm31ae) (σ : GQ) :
    embL ℓ lam ((rhoL f ℓ lam hD σ : GL (Fin 2) (lam.adicCompletion
      (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))) :
        Matrix (Fin 2) (Fin 2) (lam.adicCompletion
          (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))).det =
      ((ddtRep f ℓ lam hD).mat σ).det :=
  embL_det_pullRep _ σ

/-- `ι_ℓ(β_p) = j(χ(p))` for `p ∤ N` (with `χ(p)` the coefficient-field element `chiF f p`). -/
theorem iotaL_beta {p : ℕ} (hp : p.Prime) (hpN : p.Coprime N) :
    (p : PadicAlgCl ℓ) * iotaL f ℓ lam (beta f p) =
      embL ℓ lam (algebraMap (DSCoeffExt.coeffField (f.toCuspForm : CF N 2))
        (lam.adicCompletion (DSCoeffExt.coeffField (f.toCuspForm : CF N 2)))
          ((p : DSCoeffExt.coeffField (f.toCuspForm : CF N 2)) * chiF f p)) := by
  have hc : (((p : DSCoeffExt.coeffField (f.toCuspForm : CF N 2)) * chiF f p :
      DSCoeffExt.coeffField (f.toCuspForm : CF N 2)) : ℂ) =
      (p : ℂ) * ((f.χ (ZMod.unitOfCoprime p hpN) : ℂˣ) : ℂ) :=
    natCast_mul_chiF f hp hpN
  have hpre : DSCoeffExt.pre iotaC _ ((p : DSCoeffExt.coeffField (f.toCuspForm : CF N 2)) *
      chiF f p) = (p : Qbar) * beta f p := by
    apply DSCoeffExt.pre_eq
    rw [map_mul, map_natCast, iotaC_beta, hc,
      HeckeRing.GL2.Newform.dirichletLift_apply_of_coprime f hpN]
  rw [← iotaL_pre f ℓ lam, hpre, map_mul, map_natCast]

/-- **The determinant clause** for `rhoL` (DDT (a); the argument of `E25.carayolThmADeterminant_of_ddt`). -/
theorem detClause_rhoL (hD : DDTThm31ae) :
    ZInQ.Manuscript.RC.EvenDensity.BridgeB.DetClause f ℓ lam (rhoL f ℓ lam hD) := by
  intro p hp hpN hpℓ
  have hpNℓ : ¬ p ∣ N * ℓ := fun h =>
    (hp.dvd_mul.1 h).elim (fun h' => (Nat.Prime.coprime_iff_not_dvd hp).1 hpN h') hpℓ
  obtain ⟨hun, hfr⟩ := ddtRep_good f ℓ lam hD p hp hpNℓ
  refine ⟨fun v hv σ hσ => pullRep_eq_one _ (hun v hv σ hσ), fun v σ hv hσ => ?_⟩
  have htd := trace_det_of_charpoly' _ _ _ (hfr v σ hv hσ)
  refine ⟨embL_injective ℓ lam ?_, (p : _) * chiF f p, natCast_mul_chiF f hp hpN,
    embL_injective ℓ lam ?_⟩
  · exact (embL_trace_rhoL f ℓ lam hD σ).trans (htd.1.trans (iotaL_pre f ℓ lam _))
  · exact (embL_det_rhoL f ℓ lam hD σ).trans (htd.2.trans (iotaL_beta f ℓ lam hp hpN))

end Choices

end ZInQ.Contrib.OneProof.Ms7Mx.CarayolE
