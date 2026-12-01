import ZInQKernel.Contrib.OneProof.Ms7E15.Descent

/-!
# Satisfiability of the input of the descent, and the adapters

* `carayolDescentWt2_of_cycInertiaSurj` (in `Descent`) is the adapter producing
  `CarayolDescentWt2` from the one input `CycInertiaSurj`.
* `carayolThmAJointDet_of_E_of_cycInertiaSurj`: the repository's leaf `CarayolThmAJointDet` from
  Carayol's coefficient form `CarayolThmAJointDetE` and `CycInertiaSurj`;
  `carayolThmAJointDet_iff_E`: under `CycInertiaSurj` the leaf is equivalent to the coefficient
  form.
* `CycInertiaSurj` is a statement about `Gal(ℚ̄/ℚ)` only (no `ℓ`, no form). Proved slices at
  concrete data: the value `u = 1` (`cycInertiaSurj_one`), and the whole statement at level
  `N = 22 = 2 · 11` and `q = 2`, the level of the setting `ℓ = 11`
  (`cycInertiaSurj_twentyTwo_two`: there the units `≡ 1 (mod 11)` are trivial). It is not stronger
  than the classical theorem it states (the inertia group of `ℚ(ζ_N)/ℚ` at `q ∥ N` is
  `Gal(ℚ(ζ_N)/ℚ(ζ_{N/q}))`), and its converse inclusion is the tree's
  `cycChar_eq_one_of_mem_inertia` (inertia above `q` acts trivially on the roots of unity of
  order prime to `q`).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E15

open PkgI4 ZInQ.Manuscript.RC.AddressGenuine ZInQ.Manuscript.RC.EvenDensity.BridgeB
open ZInQ.Contrib.OneProof.Ms7E14

/-- **Adapter**: the leaf from Carayol's coefficient form and the input (PROVED). -/
theorem carayolThmAJointDet_of_E_of_cycInertiaSurj (hC : CycInertiaSurj)
    (hE : CarayolThmAJointDetE) : CarayolThmAJointDet :=
  carayolThmAJointDet_of_E hE (carayolDescentWt2_of_cycInertiaSurj hC)

/-- Under `CycInertiaSurj`, the leaf is equivalent to Carayol's coefficient form (PROVED). -/
theorem carayolThmAJointDet_iff_E (hC : CycInertiaSurj) :
    CarayolThmAJointDet ↔ CarayolThmAJointDetE :=
  ⟨carayolThmAJointDetE_of_jointDet, carayolThmAJointDet_of_E_of_cycInertiaSurj hC⟩

/-- The slice `u = 1` of `CycInertiaSurj` (PROVED). -/
theorem cycInertiaSurj_one (N : ℕ) [NeZero N] (v : ValuationSubring Qbar) :
    ∃ σ ∈ v.inertiaSubgroup ℚ, cycChar N ((σ : v.decompositionSubgroup ℚ) : GQ) = 1 :=
  ⟨1, Subgroup.one_mem _, map_one _⟩

theorem units_twentyTwo_eq_one :
    ∀ u : (ZMod 22)ˣ, ((u : ZMod 22).cast : ZMod 11) = 1 → u = 1 := by
  decide

/-- **`CycInertiaSurj` at `N = 22`, `q = 2`** (PROVED): the units `≡ 1 (mod 11)` of `ℤ/22` are
trivial. -/
theorem cycInertiaSurj_twentyTwo_two (v : ValuationSubring Qbar) (_ : LiesOver v 2)
    (u : (ZMod 22)ˣ) (hu : ((u : ZMod 22).cast : ZMod (22 / 2)) = 1) :
    ∃ σ ∈ v.inertiaSubgroup ℚ, cycChar 22 ((σ : v.decompositionSubgroup ℚ) : GQ) = u := by
  have h11 : (22 / 2 : ℕ) = 11 := rfl
  rw [h11] at hu
  rw [units_twentyTwo_eq_one u hu]
  exact cycInertiaSurj_one 22 v

end ZInQ.Contrib.OneProof.Ms7E15
