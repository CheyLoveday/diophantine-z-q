import ZInQKernel.Contrib.OneProof.Ms2Constituents.Leaves
import ZInQKernel.Contrib.EisensteinWt2.Basis

/-!
# The weight-two Eisenstein basis in the form of `EisensteinBasisWt2`

`EisensteinBasisWt2` states the four clauses of the weight-two Eisenstein basis with its own index
data (`EisKey`), coefficient family (`eisFamily`), character law (`HasCharWt2`) and space of cusp forms
with character (`cuspFormCharSpace`). This file transports `eisensteinBasis_wt2` to that form: the
index data correspond field for field (`toKeyW`, `ofKeyW`), the coefficient families agree, the two
character laws are the same statement (`hasCharWt2_iff_charLaw`), and a cusp form satisfying the
character law lies in `cuspFormCharSpace` (`mem_cuspFormCharSpace_of_charLaw`).

## Main result

* `eisensteinBasisWt2_proved : EisensteinBasisWt2`.
-/

noncomputable section

open ZInQ.Manuscript.RC.Ms2Constituents CongruenceSubgroup ModularForm

namespace ZInQ.Contrib.EisensteinWt2

/-- The index data of `EisensteinBasisWt2`, as index data of this directory. -/
def toKeyW {N : ℕ} {χ : DirichletCharacter ℂ N} : EisKey N χ → EisKeyW N χ
  | .inl i => .inl ⟨i.u, i.v, i.t, i.ψ, i.φ, i.primψ, i.primφ, i.hu, i.hv, i.ht, i.hdiv, i.parity,
      i.char, i.nontrivial⟩
  | .inr t => .inr t

/-- The index data of this directory, as index data of `EisensteinBasisWt2`. -/
def ofKeyW {N : ℕ} {χ : DirichletCharacter ℂ N} : EisKeyW N χ → EisKey N χ
  | .inl i => .inl ⟨i.u, i.v, i.t, i.ψ, i.φ, i.primψ, i.primφ, i.hu, i.hv, i.ht, i.hdiv, i.parity,
      i.char, i.nontrivial⟩
  | .inr t => .inr t

theorem toKeyW_injective {N : ℕ} {χ : DirichletCharacter ℂ N} :
    Function.Injective (toKeyW (N := N) (χ := χ)) := by
  intro a b h
  rcases a with i | t <;> rcases b with j | t'
  · simp only [toKeyW, Sum.inl.injEq, EisIdx.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    rcases i with ⟨u, v, t, ψ, φ, _, _, _, _, _, _, _, _, _⟩
    rcases j with ⟨u', v', t'', ψ', φ', _, _, _, _, _, _, _, _, _⟩
    dsimp only at h1 h2 h3 h4 h5
    subst h1 h2 h3
    cases h4
    cases h5
    rfl
  · simp [toKeyW] at h
  · simp [toKeyW] at h
  · simp only [toKeyW] at h
    exact congrArg Sum.inr (Sum.inr.inj h)

theorem eisFamily_eq_toKeyW {N : ℕ} {χ : DirichletCharacter ℂ N} (k : EisKey N χ) :
    eisFamily k = posSeq (keySeq (toKeyW k)) := by
  rcases k with i | t <;> rfl

theorem eisFamily_ofKeyW {N : ℕ} {χ : DirichletCharacter ℂ N} (k : EisKeyW N χ) :
    eisFamily (ofKeyW k) = posSeq (keySeq k) := by
  rcases k with i | t <;> rfl

/-- The two coefficient families have the same range. -/
theorem range_eisFamily {N : ℕ} {χ : DirichletCharacter ℂ N} :
    Set.range (eisFamily (N := N) (χ := χ)) =
      Set.range (fun k : EisKeyW N χ => posSeq (keySeq k)) := by
  ext s
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨toKeyW k, (eisFamily_eq_toKeyW k).symm⟩
  · rintro ⟨k, rfl⟩
    exact ⟨ofKeyW k, eisFamily_ofKeyW k⟩

/-- The character law of `EisensteinBasisWt2` is `CharLaw`. -/
theorem hasCharWt2_iff_charLaw {N : ℕ} (χ : DirichletCharacter ℂ N)
    (F : ModularForm (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) 2) : HasCharWt2 χ F ↔ CharLaw χ F :=
  Iff.rfl

/-- A cusp form satisfying the character law lies in `cuspFormCharSpace`. -/
theorem mem_cuspFormCharSpace_of_charLaw {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (g : CuspForm (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) 2) (hg : CharLaw χ g) :
    g ∈ cuspFormCharSpace 2 (MulChar.toUnitHom χ) := by
  rw [mem_cuspFormCharSpace_iff_nebentypus]
  intro γ
  have h := slash_of_charLaw hg γ.2
  change ⇑g ∣[(2 : ℤ)] (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) = _
  rw [h]
  congr 1

/-- **The weight-two Eisenstein basis**, in the form of `EisensteinBasisWt2`. -/
theorem eisensteinBasisWt2_proved : EisensteinBasisWt2 := by
  intro N _ χ
  obtain ⟨h1, h2, h3, h4⟩ := eisensteinBasis_wt2 N χ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    obtain ⟨F, hF, hc⟩ := h1 (toKeyW k)
    exact ⟨F, (hasCharWt2_iff_charLaw χ F).mpr hF, by rw [eisFamily_eq_toKeyW]; exact hc⟩
  · have h : eisFamily (N := N) (χ := χ) =
        (fun k : EisKeyW N χ => posSeq (keySeq k)) ∘ toKeyW := by
      funext k
      exact eisFamily_eq_toKeyW k
    rw [h]
    exact h2.comp _ toKeyW_injective
  · intro g _ hg
    rw [range_eisFamily] at hg
    exact h3 g hg
  · intro F hF
    obtain ⟨g, hg, hmem⟩ := h4 F ((hasCharWt2_iff_charLaw χ F).mp hF)
    refine ⟨g, mem_cuspFormCharSpace_of_charLaw g hg, ?_⟩
    rw [range_eisFamily]
    exact hmem

end ZInQ.Contrib.EisensteinWt2
