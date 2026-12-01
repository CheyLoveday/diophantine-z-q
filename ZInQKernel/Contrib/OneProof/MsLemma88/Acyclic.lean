import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.QuasiIso

/-!
# Local vanishing gives quasi-isomorphisms

Manuscript `diophantine_zq.tex`, Lemma 8.8 (`ex:arith-central-specialization`, tex 3895–3986),
the step "All three maps are quasi-isomorphisms, by the preceding local vanishing and the unchanged
old conditions" (tex 3955–3957).

The comparison maps of the lemma change the local conditions only at the active and moving
places; there the full and Kummer local objects, and hence their quotients, are rationally acyclic
(tex 3925–3936). The homological content is: in a degreewise short exact sequence of complexes
`0 → X₁ → X₂ → X₃ → 0`, if `X₃` is acyclic then `X₁ → X₂` is a quasi-isomorphism, and if `X₁` is
acyclic then `X₂ → X₃` is a quasi-isomorphism (long exact cohomology sequence).

* `quasiIso_f_of_acyclic_X₃`, `quasiIso_g_of_acyclic_X₁` (PROVED);
* `acyclic_X₃_of_acyclic` (PROVED): if `X₁`, `X₂` are acyclic so is `X₃`;
* `quasiIso_comp_of`, re-exported for the factorisation `j₀ = q s` (PROVED, Mathlib).

Kinds: PROVED.
-/

namespace ZInQ.Contrib.OneProof.MsLemma88

open CategoryTheory Limits HomologicalComplex

variable {C : Type*} [Category C] [Abelian C] {ι : Type*} {c : ComplexShape ι}
  {S : ShortComplex (HomologicalComplex C c)}

/-- **An acyclic quotient gives a quasi-isomorphism** `X₁ → X₂` (tex 3925–3957). PROVED. -/
theorem quasiIso_f_of_acyclic_X₃ (hS : S.ShortExact) (h₃ : S.X₃.Acyclic) : QuasiIso S.f := by
  rw [quasiIso_iff]
  intro j
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hz : ∀ i, IsZero (S.X₃.homology i) := fun i => (exactAt_iff_isZero_homology _ _).mp (h₃ i)
  have hepi : Epi (homologyMap S.f j) := (hS.homology_exact₂ j).epi_f ((hz j).eq_of_tgt _ _)
  have hmono : Mono (homologyMap S.f j) := by
    by_cases! h : ∃ i, c.Rel i j
    · obtain ⟨i, hij⟩ := h
      exact (hS.homology_exact₁ i j hij).mono_g ((hz i).eq_of_src _ _)
    · have := hS.mono_f
      exact mono_homologyMap_of_mono_of_not_rel S.f j h
  exact isIso_of_mono_of_epi _

/-- **An acyclic subcomplex gives a quasi-isomorphism** `X₂ → X₃` (tex 3925–3957). PROVED. -/
theorem quasiIso_g_of_acyclic_X₁ (hS : S.ShortExact) (h₁ : S.X₁.Acyclic) : QuasiIso S.g := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hz : ∀ i, IsZero (S.X₁.homology i) := fun i => (exactAt_iff_isZero_homology _ _).mp (h₁ i)
  have hmono : Mono (homologyMap S.g i) := (hS.homology_exact₂ i).mono_g ((hz i).eq_of_src _ _)
  have hepi : Epi (homologyMap S.g i) := by
    by_cases! h : ∃ j, c.Rel i j
    · obtain ⟨j, hij⟩ := h
      exact (hS.homology_exact₃ i j hij).epi_f ((hz j).eq_of_tgt _ _)
    · have := hS.epi_g
      exact epi_homologyMap_of_epi_of_not_rel S.g i h
  exact isIso_of_mono_of_epi _

/-- **Two acyclic terms give an acyclic quotient** (tex 3930–3935: the full local complexes and the
Kummer local objects are rationally acyclic, "thus the full/Kummer quotients are rationally acyclic
as well"). PROVED. -/
theorem acyclic_X₃_of_acyclic (hS : S.ShortExact) (h₁ : S.X₁.Acyclic) (h₂ : S.X₂.Acyclic) :
    S.X₃.Acyclic := by
  intro i
  rw [exactAt_iff_isZero_homology]
  have z1 : ∀ i, IsZero (S.X₁.homology i) := fun i => (exactAt_iff_isZero_homology _ _).mp (h₁ i)
  have z2 : ∀ i, IsZero (S.X₂.homology i) := fun i => (exactAt_iff_isZero_homology _ _).mp (h₂ i)
  by_cases! hi : ∃ j, c.Rel i j
  · obtain ⟨j, hij⟩ := hi
    exact (hS.homology_exact₃ i j hij).isZero_X₂ ((z2 i).eq_of_src _ _) ((z1 j).eq_of_tgt _ _)
  · have := hS.epi_g
    have he : Epi (homologyMap S.g i) := epi_homologyMap_of_epi_of_not_rel S.g i hi
    rw [IsZero.iff_id_eq_zero, ← cancel_epi (homologyMap S.g i)]
    exact (z2 i).eq_of_src _ _

/-- **The factorisation `j₀ = q s` of two quasi-isomorphisms is a quasi-isomorphism**
(tex 3953–3957). PROVED. -/
theorem quasiIso_comp_of {K₁ K₂ K₃ : HomologicalComplex C c} (s : K₁ ⟶ K₂) (q : K₂ ⟶ K₃)
    [QuasiIso s] [QuasiIso q] : QuasiIso (s ≫ q) :=
  inferInstance

end ZInQ.Contrib.OneProof.MsLemma88
