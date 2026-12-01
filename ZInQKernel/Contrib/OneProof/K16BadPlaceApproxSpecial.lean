import ZInQKernel.Contrib.OneProof.K16BadPlaceApproxLevel

/-!
# K16 deleted odd places: special cases of the uniform approximate construction

The construction of `K16BadPlaceApproxLevel` / `K16BadPlaceApproxTwist` is uniform in the deleted
odd place: it takes any finitely generated `ℤ₂`-module `W_q = H¹(I_q, T(χ))` with Frobenius. This
file records the three special shapes.

* Good inactive `q` (`W_q` torsion free): `torsExp_eq_zero_of_torsionFree` (`torsExp W = 0`, so all
  the approximate identifications are exact: kernels killed by `2 ^ 0`), and
  `freePwMap_injective_of_torsionFree`.
* Active `q` (`W_q` killed by `2`): `torsExp_le_one_of_two_smul` (`torsExp W ≤ 1`) and
  `badFree_eq_zero_of_two_smul` (`W̄_q = 0`, so the cone is on the zero module).
* Old bad `q`: `badConeDet W Fr σ = det (cycCone (badFreeFr W Fr) σ)`, the local factor
  `D_q = det (1 - σ⁻¹ Fr | Λ ⊗ W̄_q)` (a definition).
-/

universe v

noncomputable section

open ZInQ.Manuscript.RC.IwasawaLimit

namespace ZInQ.Contrib.K16LocalCone

section Special

variable (W : Type v) [AddCommGroup W] [Module ℤ_[2] W]

/-- **Good inactive places**: a torsion-free `W` has `torsExp W = 0`. -/
theorem torsExp_eq_zero_of_torsionFree [Module.Finite ℤ_[2] W] (h : badTors W = ⊥) : torsExp W = 0 := by
  refine Nat.eq_zero_of_le_zero (torsExp_le W fun z hz => ?_)
  rw [h, Submodule.mem_bot] at hz
  rw [hz, smul_zero]

/-- For torsion-free `W`, `π_n : W ⧸ 2ⁿW → W̄ ⧸ 2ⁿW̄` is injective (hence bijective). -/
theorem freePwMap_injective_of_torsionFree [Module.Finite ℤ_[2] W] (h : badTors W = ⊥) (n : ℕ) :
    Function.Injective (freePwMap W n) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  have h0 := freePwMap_ker W n z hz
  rwa [torsExp_eq_zero_of_torsionFree W h, pow_zero, one_smul] at h0

theorem two_mem_nonZeroDivisors : (2 : ℤ_[2]) ∈ nonZeroDivisors ℤ_[2] :=
  mem_nonZeroDivisors_of_ne_zero two_ne_zero

/-- **Active places**: if `2` kills `W`, every element is torsion. -/
theorem mem_badTors_of_two_smul (h : ∀ w : W, (2 : ℤ_[2]) • w = 0) (w : W) : w ∈ badTors W :=
  (Submodule.mem_torsion_iff w).mpr ⟨⟨2, two_mem_nonZeroDivisors⟩, h w⟩

/-- **Active places**: if `2` kills `W`, then `torsExp W ≤ 1`. -/
theorem torsExp_le_one_of_two_smul [Module.Finite ℤ_[2] W] (h : ∀ w : W, (2 : ℤ_[2]) • w = 0) : torsExp W ≤ 1 :=
  torsExp_le W fun z _ => by rw [pow_one]; exact h z

/-- **Active places**: if `2` kills `W`, the free quotient is zero. -/
theorem badFree_eq_zero_of_two_smul (h : ∀ w : W, (2 : ℤ_[2]) • w = 0) (x : badFree W) :
    x = 0 := by
  obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ x
  exact (Submodule.Quotient.mk_eq_zero _).mpr (mem_badTors_of_two_smul W h w)

end Special

section Det

variable (W : Type) [AddCommGroup W] [Module ℤ_[2] W]

/-- **Old bad places**: the local factor `D_q = det (1 - σ⁻¹ Fr | Λ ⊗ W̄_q)`. -/
def badConeDet (Fr : W →ₗ[ℤ_[2]] W) (σ : cycIwasawaRingˣ) : cycIwasawaRing :=
  LinearMap.det (cycCone (badFreeFr W Fr) σ)

end Det

end ZInQ.Contrib.K16LocalCone
