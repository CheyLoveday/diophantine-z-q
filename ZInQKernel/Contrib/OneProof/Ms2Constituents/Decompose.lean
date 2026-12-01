import ZInQKernel.Contrib.OneProof.Ms2Constituents.Leaves

/-!
# The constituent decomposition of a weight-two form with character

Manuscript tex 9647–9654 and 9762–9771: a weight-two form with character (`θ B_U`, `θ Θ_J`,
`θ H_U`) is a finite combination of degenerate newforms `f(dz)` and Eisenstein series, and these
constituents are linearly independent. PROVED here from the printed bases of the bundle
`ModularGaloisLeaves` (Atkin–Lehner–Li and the Eisenstein basis):

* `coeffLM`: the coefficient sequence of a cusp form is linear in the form (Tau Ceti's `q`-expansion
  linearity at the strict period one of `Γ₁(N)`);
* `ModularGaloisLeaves.span_all_le`: the span of the degenerate newform sequences consists of
  coefficient sequences of cusp forms of `S_2(N, χ)`;
* `ModularGaloisLeaves.linearIndependent_constituents`: the degenerate newform sequences and the
  Eisenstein sequences together are linearly independent at the positive indices;
* `ModularGaloisLeaves.mem_span_constituents` and `exists_decomposition`: the positive
  coefficients of every weight-two form on `Γ₁(N)` with character `χ` are a finite combination of
  them.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Ms2Constituents

open ZInQ.Contrib.G9.PkgI4 HeckeRing.GL2 UpperHalfPlane CongruenceSubgroup

variable {N : ℕ} [NeZero N]

/-- The restriction to the positive indices as a linear map. -/
def posLM : (ℕ → ℂ) →ₗ[ℂ] ({n : ℕ // n ≠ 0} → ℂ) where
  toFun := pos
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem posLM_apply (s : ℕ → ℂ) : posLM s = pos s := rfl

/-- **The coefficient sequence of a cusp form, as a linear map** (PROVED). -/
def coeffLM (N : ℕ) [NeZero N] : CF N 2 →ₗ[ℂ] (ℕ → ℂ) where
  toFun g := coeff g
  map_add' g h := by
    funext n
    simp only [coeff, Pi.add_apply]
    rw [show ⇑(g + h) = ⇑g + ⇑h from rfl,
      ModularForm.qExpansion_add one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map N) g h,
      map_add]
  map_smul' a g := by
    funext n
    simp only [coeff, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [show ⇑(a • g) = a • ⇑g from rfl,
      ModularForm.qExpansion_smul one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map N) a g,
      PowerSeries.coeff_smul, smul_eq_mul]

theorem coeffLM_apply (g : CF N 2) : coeffLM N g = coeff g := rfl

/-- The positive coefficient sequences of the cusp forms of `S_2(N, χ)`. -/
def cuspSeqs (χ : DirichletCharacter ℂ N) : Submodule ℂ ({n : ℕ // n ≠ 0} → ℂ) :=
  (cuspFormCharSpace 2 (MulChar.toUnitHom χ)).map (posLM ∘ₗ coeffLM N)

namespace ModularGaloisLeaves

variable (h : ModularGaloisLeaves)
include h

/-- **The degenerate newform sequences span cusp-form sequences** (PROVED from the first clause of
`AtkinLehnerLiBasis`). -/
theorem span_all_le (χ : DirichletCharacter ℂ N) :
    Submodule.span ℂ (Set.range fun i : ALLIndex N χ => pos i.seq) ≤ cuspSeqs χ := by
  rw [Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  obtain ⟨g, hg, hgi⟩ := (h.newformBasis N χ).1 i
  exact ⟨g, hg, by simp [posLM_apply, coeffLM_apply, hgi]⟩

/-- **The constituents are linearly independent** (PROVED): the degenerate newform sequences
(Atkin–Lehner–Li) and the Eisenstein sequences are independent separately, and their spans meet
only in zero by the direct sum `M_2 = S_2 ⊕ E_2`. -/
theorem linearIndependent_constituents (χ : DirichletCharacter ℂ N) :
    LinearIndependent ℂ (Sum.elim (fun i : ALLIndex N χ => pos i.seq)
      (eisFamily (N := N) (χ := χ))) := by
  refine LinearIndependent.sum_type (h.newformBasis N χ).2.1 (h.eisensteinBasis N χ).2.1 ?_
  rw [Submodule.disjoint_def]
  intro x hx hxE
  obtain ⟨g, hg, rfl⟩ := h.span_all_le χ hx
  exact (h.eisensteinBasis N χ).2.2.1 g hg hxE

/-- **Every weight-two form with character is a combination of the constituents** at the
positive indices (PROVED from the third clause of `EisensteinBasisWt2` and the span clause of
`AtkinLehnerLiBasis`). -/
theorem mem_span_constituents (χ : DirichletCharacter ℂ N)
    (F : ModularForm (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) 2) (hF : HasCharWt2 χ F) :
    pos (fourierCoeff F) ∈ Submodule.span ℂ (Set.range (Sum.elim
      (fun i : ALLIndex N χ => pos i.seq) (eisFamily (N := N) (χ := χ)))) := by
  obtain ⟨g, hg, hFg⟩ := (h.eisensteinBasis N χ).2.2.2 F hF
  have hg' := (h.newformBasis N χ).2.2 g hg
  rw [Set.Sum.elim_range, Submodule.span_union]
  have : pos (fourierCoeff F) = pos (coeff g) + (pos (fourierCoeff F) - pos (coeff g)) := by
    abel
  rw [this]
  exact Submodule.add_mem_sup hg' hFg

/-- **The finite constituent decomposition** (PROVED): finitely supported coefficients on the
degenerate newforms and on the Eisenstein sequences, unique by
`linearIndependent_constituents`. -/
theorem exists_decomposition (χ : DirichletCharacter ℂ N)
    (F : ModularForm (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) 2) (hF : HasCharWt2 χ F) :
    ∃ c : (ALLIndex N χ ⊕ EisKey N χ) →₀ ℂ,
      (c.sum fun k a => a • Sum.elim (fun i : ALLIndex N χ => pos i.seq)
        (eisFamily (N := N) (χ := χ)) k) = pos (fourierCoeff F) :=
  Finsupp.mem_span_range_iff_exists_finsupp.1 (h.mem_span_constituents χ F hF)

end ModularGaloisLeaves

end ZInQ.Manuscript.RC.Ms2Constituents
