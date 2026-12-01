import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Module.Projective

/-!
# K16 bad places, B2: structure of `coker (F - 1 | T^N)` over `ℤ₂`

For a finitely generated `ℤ₂`-module `W` (at a bad place, `W = coker (F_I - 1 | T^N)` with
`T = T₂E`; it is finitely generated because `T^N ≤ T` is) with an endomorphism `Fr` (the
arithmetic Frobenius):

* `badTors W` (the torsion submodule), `badFree W = W ⧸ badTors W`, which is free
  (`Module.free_of_finite_type_torsion_free'`), with the explicit basis
  `badFreeBasis W : Module.Basis (badFreeIdx W) ℤ_[2] (badFree W)` (Mathlib's chosen basis);
* `badFreeFr W Fr`, `badTorsFr W Fr`: the induced Frobenius on the free quotient and on the
  torsion (any linear map preserves torsion, `tors_le_comap`);
* `torsExp W`: the least `k` with `2 ^ k • z = 0` for all torsion `z` (`two_pow_torsExp_smul`,
  `two_pow_torsExp_nsmul`); it exists (`exists_two_pow_smul_tors`) because the torsion is
  finitely generated over the noetherian ring `ℤ₂` and every non-zero element of `ℤ₂` is a unit
  times a power of `2`;
* `exists_section`: a `ℤ₂`-linear section of `W → badFree W` (projectivity); it need not commute
  with `Fr`, but **`twoPowSection`** `2 ^ torsExp W • s` does (`twoPowSection_frob`) and
  `W → badFree W` composed with it is multiplication by `2 ^ torsExp W`
  (`mkQ_twoPowSection`);
* `TorsSplit W Fr`: an `Fr`-equivariant section (the explicit hypothesis needed for an exact
  product decomposition); `TorsSplit.equiv : W ≃ₗ badTors W × badFree W` with
  `TorsSplit.equiv_frob`; it exists when `W` is torsion free (`TorsSplit.ofTorsionFree`) or
  torsion (`TorsSplit.ofTorsion`). It does not exist in general: on `ℤ₂ ⊕ ℤ/2` with
  `Fr (a, t) = (a, t + a mod 2)` there is no `Fr`-stable complement of the torsion.
-/

universe v

noncomputable section

namespace ZInQ.Contrib.K16LocalCone

variable (W : Type v) [AddCommGroup W] [Module ℤ_[2] W]

/-- The torsion submodule. -/
abbrev badTors : Submodule ℤ_[2] W := Submodule.torsion ℤ_[2] W

/-- The free quotient `W ⧸ W_tors`. -/
abbrev badFree : Type v := W ⧸ badTors W

/-- The index type of the chosen basis of the free quotient. -/
abbrev badFreeIdx [Module.Finite ℤ_[2] W] : Type v :=
  Module.Free.ChooseBasisIndex ℤ_[2] (badFree W)

/-- **The explicit basis** of the free quotient. -/
def badFreeBasis [Module.Finite ℤ_[2] W] : Module.Basis (badFreeIdx W) ℤ_[2] (badFree W) :=
  Module.Free.chooseBasis ℤ_[2] (badFree W)

theorem badFree_free [Module.Finite ℤ_[2] W] : Module.Free ℤ_[2] (badFree W) := inferInstance

theorem badFree_finite [Module.Finite ℤ_[2] W] : Module.Finite ℤ_[2] (badFree W) :=
  inferInstance

section Frob

variable {W}

/-- Linear maps preserve torsion. -/
theorem tors_le_comap (Fr : W →ₗ[ℤ_[2]] W) : badTors W ≤ (badTors W).comap Fr := by
  intro x hx
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x).mp hx
  refine (Submodule.mem_torsion_iff _).mpr ⟨a, ?_⟩
  rw [Submonoid.smul_def] at ha ⊢
  rw [← map_smul, ha, map_zero]

variable (W) in
/-- The Frobenius induced on the free quotient. -/
def badFreeFr (Fr : W →ₗ[ℤ_[2]] W) : badFree W →ₗ[ℤ_[2]] badFree W :=
  (badTors W).mapQ (badTors W) Fr (tors_le_comap Fr)

theorem badFreeFr_mk (Fr : W →ₗ[ℤ_[2]] W) (w : W) :
    badFreeFr W Fr (Submodule.Quotient.mk w) = Submodule.Quotient.mk (Fr w) := rfl

variable (W) in
/-- The Frobenius restricted to the torsion. -/
def badTorsFr (Fr : W →ₗ[ℤ_[2]] W) : badTors W →ₗ[ℤ_[2]] badTors W :=
  Fr.restrict (fun _ hx => tors_le_comap Fr hx)

theorem badTorsFr_coe (Fr : W →ₗ[ℤ_[2]] W) (z : badTors W) :
    ((badTorsFr W Fr z : badTors W) : W) = Fr z := rfl

end Frob

section Exponent

/-- The torsion is killed by a power of `2`. -/
theorem exists_two_pow_smul_tors [Module.Finite ℤ_[2] W] :
    ∃ k : ℕ, ∀ z ∈ badTors W, (2 : ℤ_[2]) ^ k • z = 0 := by
  have hfin : Module.Finite ℤ_[2] (badTors W) := inferInstance
  obtain ⟨a, ha, ha0⟩ := Submodule.annihilator_top_inter_nonZeroDivisors (R := ℤ_[2])
    (M := badTors W) (Submodule.torsion_isTorsion)
  have hne : a ≠ 0 := nonZeroDivisors.ne_zero ha0
  refine ⟨a.valuation, fun z hz => ?_⟩
  have h1 : a • (⟨z, hz⟩ : badTors W) = 0 :=
    Submodule.mem_annihilator.mp ha _ Submodule.mem_top
  have h2 : a • z = 0 := congrArg Subtype.val h1
  rw [PadicInt.unitCoeff_spec hne, mul_smul] at h2
  have h3 := ((PadicInt.unitCoeff hne).isUnit.smul_eq_zero).mp h2
  simpa using h3

open Classical in
/-- **The torsion exponent**: the least `k` with `2 ^ k` killing the torsion. -/
def torsExp [Module.Finite ℤ_[2] W] : ℕ := Nat.find (exists_two_pow_smul_tors W)

theorem two_pow_torsExp_smul [Module.Finite ℤ_[2] W] {z : W} (hz : z ∈ badTors W) :
    (2 : ℤ_[2]) ^ torsExp W • z = 0 := by
  classical
  exact Nat.find_spec (exists_two_pow_smul_tors W) z hz

theorem two_pow_torsExp_nsmul [Module.Finite ℤ_[2] W] {z : W} (hz : z ∈ badTors W) :
    2 ^ torsExp W • z = 0 := by
  have h := two_pow_torsExp_smul W hz
  rw [← Nat.cast_smul_eq_nsmul ℤ_[2]]
  simpa using h

theorem torsExp_le [Module.Finite ℤ_[2] W] {k : ℕ}
    (hk : ∀ z ∈ badTors W, (2 : ℤ_[2]) ^ k • z = 0) : torsExp W ≤ k := by
  classical
  exact Nat.find_min' (exists_two_pow_smul_tors W) hk

end Exponent

section Section

/-- A `ℤ₂`-linear section of `W → W ⧸ W_tors` (not necessarily `Fr`-equivariant). -/
theorem exists_section [Module.Finite ℤ_[2] W] :
    ∃ s : badFree W →ₗ[ℤ_[2]] W, (badTors W).mkQ ∘ₗ s = LinearMap.id :=
  Module.projective_lifting_property (badTors W).mkQ LinearMap.id
    (Submodule.mkQ_surjective _)

/-- The chosen section. -/
def badSection [Module.Finite ℤ_[2] W] : badFree W →ₗ[ℤ_[2]] W :=
  Classical.choose (exists_section W)

theorem mkQ_badSection [Module.Finite ℤ_[2] W] (x : badFree W) :
    (badTors W).mkQ (badSection W x) = x :=
  LinearMap.congr_fun (Classical.choose_spec (exists_section W)) x

/-- **The equivariant section up to `2 ^ k`**: `2 ^ torsExp W • badSection W`. -/
def twoPowSection [Module.Finite ℤ_[2] W] : badFree W →ₗ[ℤ_[2]] W :=
  (2 : ℤ_[2]) ^ torsExp W • badSection W

theorem mkQ_twoPowSection [Module.Finite ℤ_[2] W] (x : badFree W) :
    (badTors W).mkQ (twoPowSection W x) = (2 : ℤ_[2]) ^ torsExp W • x := by
  rw [twoPowSection, LinearMap.smul_apply, map_smul, mkQ_badSection]

theorem twoPowSection_frob [Module.Finite ℤ_[2] W] (Fr : W →ₗ[ℤ_[2]] W) (x : badFree W) :
    Fr (twoPowSection W x) = twoPowSection W (badFreeFr W Fr x) := by
  have hd : Fr (badSection W x) - badSection W (badFreeFr W Fr x) ∈ badTors W := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
    have e1 : (Submodule.Quotient.mk (Fr (badSection W x)) : badFree W) =
        badFreeFr W Fr (Submodule.Quotient.mk (badSection W x)) := rfl
    have e2 : (Submodule.Quotient.mk (badSection W x) : badFree W) = x := mkQ_badSection W x
    have e3 : (Submodule.Quotient.mk (badSection W (badFreeFr W Fr x)) : badFree W) =
        badFreeFr W Fr x := mkQ_badSection W _
    rw [e1, e2, e3, sub_self]
  have h := two_pow_torsExp_smul W hd
  rw [smul_sub, sub_eq_zero] at h
  rw [twoPowSection, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, h]

end Section

section Split

/-- **An `Fr`-equivariant section of `W → W ⧸ W_tors`** (explicit hypothesis). -/
structure TorsSplit (Fr : W →ₗ[ℤ_[2]] W) where
  /-- the section -/
  sec : badFree W →ₗ[ℤ_[2]] W
  /-- it is a section -/
  mkQ_sec : ∀ x, (badTors W).mkQ (sec x) = x
  /-- it is `Fr`-equivariant -/
  frob_sec : ∀ x, Fr (sec x) = sec (badFreeFr W Fr x)

namespace TorsSplit

variable {W} {Fr : W →ₗ[ℤ_[2]] W}

theorem sub_mem (S : TorsSplit W Fr) (w : W) : w - S.sec ((badTors W).mkQ w) ∈ badTors W := by
  rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
  have h := S.mkQ_sec ((badTors W).mkQ w)
  change (Submodule.Quotient.mk w : badFree W) - Submodule.Quotient.mk _ = 0
  rw [show (Submodule.Quotient.mk (S.sec ((badTors W).mkQ w)) : badFree W) =
    (badTors W).mkQ w from h]
  exact sub_self _

/-- **`W ≃ W_tors × W_free`** from an equivariant section. -/
def equiv (S : TorsSplit W Fr) : W ≃ₗ[ℤ_[2]] badTors W × badFree W where
  toFun w := (⟨w - S.sec ((badTors W).mkQ w), S.sub_mem w⟩, (badTors W).mkQ w)
  invFun p := (p.1 : W) + S.sec p.2
  map_add' w w' := by
    ext
    · simp only [map_add, Prod.fst_add, Submodule.coe_add]
      abel
    · simp
  map_smul' a w := by
    ext
    · simp [smul_sub]
    · simp
  left_inv w := by simp
  right_inv p := by
    have h1 : (badTors W).mkQ (p.1 : W) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr p.1.2
    have h2 : (badTors W).mkQ ((p.1 : W) + S.sec p.2) = p.2 := by
      rw [map_add, h1, zero_add, S.mkQ_sec]
    ext
    · change (p.1 : W) + S.sec p.2 - S.sec ((badTors W).mkQ ((p.1 : W) + S.sec p.2)) = p.1
      rw [h2, add_sub_cancel_right]
    · exact h2

theorem equiv_fst (S : TorsSplit W Fr) (w : W) :
    ((S.equiv w).1 : W) = w - S.sec ((badTors W).mkQ w) := rfl

theorem equiv_snd (S : TorsSplit W Fr) (w : W) : (S.equiv w).2 = (badTors W).mkQ w := rfl

/-- **Frobenius compatibility of the splitting.** -/
theorem equiv_frob (S : TorsSplit W Fr) (w : W) :
    S.equiv (Fr w) = (badTorsFr W Fr (S.equiv w).1, badFreeFr W Fr (S.equiv w).2) := by
  ext
  · rw [equiv_fst, badTorsFr_coe, equiv_fst, map_sub, S.frob_sec]
    rfl
  · rfl

/-- A torsion-free `W` splits. -/
def ofTorsionFree (h : badTors W = ⊥) : TorsSplit W Fr where
  sec := (LinearEquiv.ofBijective (badTors W).mkQ
    ⟨by rw [← LinearMap.ker_eq_bot, Submodule.ker_mkQ, h], Submodule.mkQ_surjective _⟩).symm
  mkQ_sec x := (LinearEquiv.ofBijective (badTors W).mkQ
    ⟨by rw [← LinearMap.ker_eq_bot, Submodule.ker_mkQ, h], Submodule.mkQ_surjective _⟩).apply_symm_apply x
  frob_sec x := by
    set e := LinearEquiv.ofBijective (badTors W).mkQ
      ⟨by rw [← LinearMap.ker_eq_bot, Submodule.ker_mkQ, h], Submodule.mkQ_surjective _⟩
    apply e.injective
    change Submodule.Quotient.mk (Fr (e.symm x)) = e (e.symm (badFreeFr W Fr x))
    rw [e.apply_symm_apply, ← badFreeFr_mk]
    congr 1
    exact e.apply_symm_apply x

/-- A torsion `W` splits (with free part `0`). -/
def ofTorsion (h : ∀ w : W, w ∈ badTors W) : TorsSplit W Fr where
  sec := 0
  mkQ_sec x := by
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ x
    rw [LinearMap.zero_apply, map_zero]
    exact ((Submodule.Quotient.mk_eq_zero _).mpr (h w)).symm
  frob_sec x := by simp

end TorsSplit

end Split

end ZInQ.Contrib.K16LocalCone
