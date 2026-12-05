import ZInQKernel.Contrib.OneProof.RC.AppE.IW.Extension
import ZInQKernel.Contrib.OneProof.RC.AppE.IW.Transport
import ZInQKernel.Contrib.RC53Assist.NewformGlueG0.VerifiedInputs
import ZInQKernel.Contrib.TauCeti.NumberTheory.ModularForms.TrivialNebentypus
import ZInQKernel.Contrib.TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Eigenvector
import ZInQKernel.Contrib.TauCeti.NumberTheory.ModularForms.Newforms.Decomposition
import ZInQKernel.Contrib.TauCeti.NumberTheory.ModularForms.Newforms.FullEigenform
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows

/-!
# Conjugate eigenforms from the rational-basis statement

From `Shimura71Thm352` (cusp forms of integral weight `k ≥ 2` on `Γ₁(N) ≤ Γ ≤ Γ₀(N)` are spanned
by forms with integral `q`-coefficients) we prove `Shimura1973EmbeddedEigenforms`: for a weight-two
newform `F` of level `M` with trivial character and any embedding `σ` of its coefficient field,
there is a normalized full Hecke eigenform of level `M` whose coefficients are the `σ`-images of
those of `F`.

Steps: extend `σ` to a ring automorphism `τ` of `ℂ`; conjugate `F` coefficientwise inside
`S₂(Γ₀(M))`; the conjugate is a Hecke eigenform with the conjugated eigenvalues away from `M`;
the old/new decomposition gives a newform with those eigenvalues at a level `L ∣ M`; conjugating
back and strong multiplicity one force `L = M`; multiplicity one at level `M` identifies the
conjugate with that newform.
-/

noncomputable section

namespace ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent

open UpperHalfPlane CongruenceSubgroup HeckeRing.GL2 ZInQ.Manuscript.RC.AppE.IW

/-- Every embedding of the coefficient field of a weight-two newform extends to a ring
automorphism of `ℂ`. -/
theorem exists_ringEquiv_extend_coefficientField {M : ℕ} [NeZero M] (F : Newform M 2)
    (σ : coefficientField F →ₐ[ℚ] ℂ) :
    ∃ τ : ℂ ≃+* ℂ, ∀ x : coefficientField F, τ (x : ℂ) = σ x := by
  classical
  have : IsAlgClosed QbarC := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
  have hK : coefficientField F ≤ QbarC := by
    rw [coefficientField, IntermediateField.adjoin_le_iff]
    rintro _ ⟨n, rfl⟩
    exact mem_algebraicClosure_iff.2
      ((F.isIntegral_qExpansion_coeff (by norm_num) n).tower_top.isAlgebraic)
  have hσ : ∀ x : coefficientField F, σ x ∈ QbarC.toSubalgebra := by
    intro x
    have hx : IsAlgebraic ℚ x :=
      IntermediateField.isAlgebraic_iff.2 (mem_algebraicClosure_iff.1 (hK x.2))
    exact mem_algebraicClosure_iff.2 (hx.algHom σ)
  let σ' : coefficientField F →ₐ[ℚ] QbarC := σ.codRestrict QbarC.toSubalgebra hσ
  let e := IntermediateField.restrictAlgEquiv hK
  obtain ⟨φ, hφ⟩ := IntermediateField.exists_algHom_of_splits (F := ℚ) (E := QbarC) (K := QbarC)
    (fun s => ⟨(Algebra.IsIntegral.isIntegral s),
      IsAlgClosed.splits _⟩) (σ'.comp e.symm.toAlgHom)
  let τ₀ : QbarC ≃ₐ[ℚ] QbarC := AlgEquiv.ofBijective φ (Algebra.IsAlgebraic.algHom_bijective φ)
  obtain ⟨τ, hτ⟩ := exists_ringEquiv_extend τ₀
  refine ⟨τ, fun x => ?_⟩
  have h1 : ((x : ℂ)) = ((⟨x, hK x.2⟩ : QbarC) : ℂ) := rfl
  rw [h1, hτ]
  have h2 : τ₀ ⟨x, hK x.2⟩ = σ' x := by
    have := congrArg (fun f => f (e x)) hφ
    simp only [AlgHom.comp_apply] at this
    rw [show (e.symm.toAlgHom : _ →ₐ[ℚ] _) (e x) = x from e.symm_apply_apply x] at this
    exact this
  rw [h2]
  rfl

/-- Coefficientwise conjugation of a weight-two cusp form with trivial character, from the
rational-basis statement: the conjugate is again a cusp form on `Γ₀(N)`, and its restriction to
`Γ₁(N)` lies in the trivial-character space. -/
theorem exists_conj_charSpace_one (hS : Shimura71Thm352) {N : ℕ} [NeZero N] (τ : ℂ ≃+* ℂ)
    (h : CuspForm (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) 2) (hh : h ∈ cuspFormCharSpace 2 1) :
    ∃ g : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2,
      ∃ h' : CuspForm (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) 2,
        h' ∈ cuspFormCharSpace 2 1 ∧ ⇑h' = ⇑g ∧
        qExpansion 1 g = conjPS τ (qExpansion 1 h) := by
  let h0 := TauCeti.cuspFormCharSpaceOneEquiv N 2 ⟨h, hh⟩
  have h0c : ⇑h0 = ⇑h := TauCeti.coe_cuspFormCharSpaceOneEquiv_apply _
  obtain ⟨g, hg⟩ := exists_conj_cuspForm hS (Nat.pos_of_ne_zero (NeZero.ne N))
    (Gamma1_in_Gamma0 N) le_rfl (TauCeti.one_mem_strictPeriods_Gamma0_map N) (by norm_num) τ h0
  let h' := (TauCeti.cuspFormCharSpaceOneEquiv N 2).symm g
  have h'c : ⇑(h' : CuspForm (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) 2) = ⇑g := by
    have := TauCeti.coe_cuspFormCharSpaceOneEquiv_apply (N := N) (k := 2) h'
    rw [LinearEquiv.apply_symm_apply] at this
    exact this.symm
  refine ⟨g, h', h'.2, h'c, ?_⟩
  rw [hg, h0c]

/-- Hecke eigenvalues transport along coefficientwise conjugation. -/
theorem heckeTCuspNat_conj_eq_smul {N p : ℕ} [NeZero N] [NeZero p] (τ : ℂ ≃+* ℂ) (hp : p.Prime)
    (hpN : p.Coprime N) {h h' : CuspForm (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) 2}
    (hh : h ∈ cuspFormCharSpace 2 1) (hh' : h' ∈ cuspFormCharSpace 2 1)
    (hq : qExpansion 1 h' = conjPS τ (qExpansion 1 h)) {c : ℂ}
    (hc : heckeTCuspNat 2 p h = c • h) :
    heckeTCuspNat 2 p h' = τ c • h' := by
  have hcoef : ∀ n, (qExpansion 1 h').coeff n = τ ((qExpansion 1 h).coeff n) := fun n => by
    rw [hq, PowerSeries.coeff_map]
    rfl
  rw [heckeTCuspNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul hp hpN hh] at hc
  rw [heckeTCuspNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul hp hpN hh']
  intro m
  rw [hcoef, hcoef, hc m]
  split_ifs <;> simp [hcoef, map_sub, map_mul]

/-- The first coefficient survives conjugation. -/
theorem qExpansion_coeff_one_conj {N : ℕ} [NeZero N] (τ : ℂ ≃+* ℂ)
    {h h' : CuspForm (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) 2}
    (hq : qExpansion 1 h' = conjPS τ (qExpansion 1 h)) (h1 : (qExpansion 1 h).coeff 1 = 1) :
    (qExpansion 1 h').coeff 1 = 1 := by
  rw [hq, PowerSeries.coeff_map]
  change τ _ = 1
  rw [h1, map_one]

theorem ne_zero_of_qExpansion_coeff_one {N : ℕ} [NeZero N]
    {h : CuspForm (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) 2} (h1 : (qExpansion 1 h).coeff 1 = 1) :
    h ≠ 0 := by
  rintro rfl
  simp [qExpansion_zero] at h1

/-- **Shimura's conjugate eigenforms (Shimura 1973, Theorem 1, the clause on `f_σ`)**, from the
rational-basis statement of Shimura's book, Theorem 3.52, with the old/new theory and strong
multiplicity one proved. -/
theorem shimura1973EmbeddedEigenforms_of_thm352 (hS : Shimura71Thm352) :
    Shimura1973EmbeddedEigenforms := by
  intro M _ F hχ σ
  classical
  obtain ⟨τ, hτ⟩ := exists_ringEquiv_extend_coefficientField F σ
  have hF1 : F.toCuspForm ∈ cuspFormCharSpace 2 1 := hχ ▸ F.mem_charSpace
  obtain ⟨g, h', hh', hh'g, hgq⟩ := exists_conj_charSpace_one hS τ F.toCuspForm hF1
  have hq' : qExpansion 1 h' = conjPS τ (qExpansion 1 F.toCuspForm) := by rw [hh'g, hgq]
  have h'1 : (qExpansion 1 h').coeff 1 = 1 := qExpansion_coeff_one_conj τ hq' F.isNorm
  obtain ⟨L, hL0, hLM, G, hGχ', hG⟩ :=
    Newform.exists_newform_comp_unitsMap_eq_and_eigenvalue_eq_of_forall_heckeTCuspNat_eq_smul
      hh' (ne_zero_of_qExpansion_coeff_one h'1)
      (a := fun p hp hpM => τ (F.eigenvalue ⟨p, hp.pos⟩ hpM))
      (fun p hp hpM => by
        have : NeZero p := ⟨hp.ne_zero⟩
        exact heckeTCuspNat_conj_eq_smul τ hp hpM hF1 hh' hq'
          (F.toEigenformAwayFromLevel.heckeTCuspNat_eq_eigenvalue_smul hp hpM))
  have hGχ : G.χ = 1 := by
    apply MonoidHom.ext
    intro u
    obtain ⟨v, rfl⟩ := ZMod.unitsMap_surjective hLM u
    have h := congrArg (fun c : (ZMod M)ˣ →* ℂˣ => c v) hGχ'
    simpa only [MonoidHom.comp_apply, MonoidHom.one_apply] using h
  -- Conjugating back: a newform of level dividing `L` with the eigenvalues of `F` away from `M`.
  have hG1 : G.toCuspForm ∈ cuspFormCharSpace 2 1 := hGχ ▸ G.mem_charSpace
  obtain ⟨g₂, h₂, hh₂, hh₂g, hg₂q⟩ := exists_conj_charSpace_one hS τ.symm G.toCuspForm hG1
  have hq₂ : qExpansion 1 h₂ = conjPS τ.symm (qExpansion 1 G.toCuspForm) := by rw [hh₂g, hg₂q]
  have h₂1 : (qExpansion 1 h₂).coeff 1 = 1 := qExpansion_coeff_one_conj τ.symm hq₂ G.isNorm
  obtain ⟨L', hL'0, hL'L, F', hF'χ', hF'⟩ :=
    Newform.exists_newform_comp_unitsMap_eq_and_eigenvalue_eq_of_forall_heckeTCuspNat_eq_smul
      hh₂ (ne_zero_of_qExpansion_coeff_one h₂1)
      (a := fun p hp hpL => τ.symm (G.eigenvalue ⟨p, hp.pos⟩ hpL))
      (fun p hp hpL => by
        have : NeZero p := ⟨hp.ne_zero⟩
        exact heckeTCuspNat_conj_eq_smul τ.symm hp hpL hG1 hh₂ hq₂
          (G.toEigenformAwayFromLevel.heckeTCuspNat_eq_eigenvalue_smul hp hpL))
  have hF'χ : F'.χ = 1 := by
    apply MonoidHom.ext
    intro u
    obtain ⟨v, rfl⟩ := ZMod.unitsMap_surjective hL'L u
    have h := congrArg (fun c : (ZMod L)ˣ →* ℂˣ => c v) hF'χ'
    simpa only [MonoidHom.comp_apply, MonoidHom.one_apply] using h
  have hML' : M = L' :=
    Newform.level_eq_of_forall_notMem_prime_eigenvalue_eq F F' (by simp [hχ, hF'χ])
      (S := ∅) (fun p hp hpM hpL' _ => by
        have hpL : p.Coprime L := hpM.coprime_dvd_right hLM
        rw [hF' p hp hpL, hG p hp hpM, RingEquiv.symm_apply_apply])
  have hLMeq : L = M := Nat.dvd_antisymm hLM (hML' ▸ hL'L)
  subst hLMeq
  -- Multiplicity one at the exact level identifies the conjugate with `G`.
  have hh'G : h' = G.toCuspForm := by
    have := G.eq_qExpansion_coeff_one_smul_of_forall_prime_heckeTCuspNat_eq_smul
      (hGχ ▸ hh' : h' ∈ cuspFormCharSpace 2 G.χ) (fun p hp hpM => by
        have : NeZero p := ⟨hp.ne_zero⟩
        rw [hG p hp hpM]
        exact heckeTCuspNat_conj_eq_smul τ hp hpM hF1 hh' hq'
          (F.toEigenformAwayFromLevel.heckeTCuspNat_eq_eigenvalue_smul hp hpM))
    rw [h'1, one_smul] at this
    exact this
  refine ⟨g, ?_, fun n => ?_⟩
  · refine ⟨?_, G.toEigenform, by rw [G.toEigenform_χ, hGχ], fun z => ?_⟩
    · rw [hgq, PowerSeries.coeff_map]
      change τ _ = 1
      rw [F.isNorm, map_one]
    · rw [G.toEigenform_toCuspForm, ← hh'G, hh'g]
  · rw [hgq, PowerSeries.coeff_map]
    exact hτ ⟨_, coeff_mem F n⟩

/-- The narrowed matching statement (a weight-two trivial-character newform whose prime
coefficients agree with an elliptic curve's outside a finite set has rational coefficients),
from the rational-basis statement, with strong multiplicity one proved. -/
theorem shimuraMatchingRational_of_thm352 (hS : Shimura71Thm352) :
    ZInQ.Contrib.OneProof.Ms7Mx.G3a.ShimuraMatchingRational :=
  fun E _ _ F hχ S hF => coefficients_rational_of_almost_all_primes
    (Shimura1973ConjugateEigenforms.of_embedded (shimura1973EmbeddedEigenforms_of_thm352 hS))
    li1975StrongMultiplicityOneWeightTwo_proved E F hχ S hF

end ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent
