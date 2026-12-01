import ZInQKernel.Contrib.OneProof.StrictHenselization

/-!
# The strict henselization is henselian

Stacks, Lemma 10.155.2 (section 10.155, tag 0BSK) and Lemma 10.155.11 (tag 04GW): the colimit
of the pointed étale neighbourhoods is a henselian local ring.  The proof follows the proof of
Stacks Lemma 10.155.1: a monic polynomial with a simple root modulo the maximal ideal is defined
over some neighbourhood, and adjoining a root there (a standard étale extension, which is again a
pointed étale neighbourhood) produces the required root in the colimit.

Combined with `StrictHenselization.isSepClosed_residueField` this says that `A^{sh}` is strictly
henselian (Stacks, Definition 10.153.1, tag 04GE).
-/

universe u

open IsLocalRing
open scoped Polynomial

namespace StrictHenselization

variable {A : Type u} [CommRing A] {K : Type u} [Field K] [Algebra A K]

/-- Stacks 0BSK (Lemma 10.155.2) / 04GW: the strict henselization is henselian. -/
instance henselianLocalRing : HenselianLocalRing (StrictHenselization A K) where
  is_henselian f hf a₀ h₁ h₂ := by
    obtain ⟨X₁, q, hqm, rfl⟩ := exists_monic_rep f hf
    obtain ⟨X₂, a, rfl⟩ := exists_rep a₀
    let Z := CategoryTheory.IsFiltered.max X₁ X₂
    let l := CategoryTheory.IsFiltered.leftToMax X₁ X₂
    let r := CategoryTheory.IsFiltered.rightToMax X₁ X₂
    let qZ := q.map l.1.toRingHom
    have hq : q.map (ι X₁) = qZ.map (ι Z) := by
      rw [Polynomial.map_map, ι_comp']
    have ha : ι X₂ a = ι Z (r.1 a) := (ι_comp r a).symm
    rw [hq, ha] at h₁ h₂ ⊢
    rw [eval_ι, mem_maximalIdeal_iff, toK_ι] at h₁
    rw [Polynomial.derivative_map, eval_ι, isUnit_ι_iff] at h₂
    obtain ⟨x, hx, hθ⟩ := exists_ι_root Z qZ (hqm.map _) (Z.pt (r.1 a))
      (by
        rw [Polynomial.eval_map]
        exact (Polynomial.eval₂_at_apply (p := qZ) Z.pt.toRingHom (r.1 a)).trans h₁)
      (by
        rw [Polynomial.eval_map]
        exact fun h => h₂ ((Polynomial.eval₂_at_apply (p := qZ.derivative) Z.pt.toRingHom
          (r.1 a)).symm.trans h))
    refine ⟨x, hx, ?_⟩
    rw [mem_maximalIdeal_iff, map_sub, hθ, toK_ι, sub_self]

/-- `A^{sh}` is strictly henselian: henselian with separably closed residue field
(Stacks, Definition 10.153.1, tag 04GE; Lemma 10.155.2, tag 0BSK). -/
theorem isStrictlyHenselian [IsLocalRing A] [Algebra (ResidueField A) K]
    [IsScalarTower A (ResidueField A) K] [IsSepClosure (ResidueField A) K] :
    HenselianLocalRing (StrictHenselization A K) ∧
      IsSepClosed (ResidueField (StrictHenselization A K)) :=
  ⟨inferInstance, inferInstance⟩

end StrictHenselization
