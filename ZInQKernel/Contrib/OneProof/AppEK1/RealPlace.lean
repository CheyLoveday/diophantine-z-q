import ZInQKernel.Contrib.OneProof.RC.SelmerComplex.Galois

/-!
# The real place of `ℚ`: complex conjugation in `G_{ℚ,S}`, its decomposition group, real cohomology

Appendix E, Proposition `ex:app-even-scalar` (tex 7367–7598), uses the real place of `ℚ` in three
ways: the positive complex `C⁺` is the fiber of the global cochains to the real cochains, real
degree zero is retained, and "real `H¹` is killed by two" (tex 7514–7521). The tree's `G_{ℚ,S}`
(`GKS ℚ S`) carries localization maps only at finite places. This file adds the real place, on the
same pattern as the finite places (Nekovář, *Selmer complexes*, 5.1, an embedding of separable
closures is fixed):

* `GR = Gal(ℝ̄/ℝ)` (Mathlib's absolute Galois group of `ℝ`), `realDecompMap : G_ℝ → G_ℚ` along
  `ℚ → ℝ` (Mathlib's `Field.absoluteGaloisGroup.map`), and the real localization
  `realLocMap S : G_ℝ → G_{ℚ,S}` (decomposition map followed by restriction to `ℚ_S`);
* complex conjugation `complexConjR ∈ G_ℝ`, transported from `Complex.conjAe` along the
  `ℝ`-isomorphism `ℝ̄ ≃ ℂ`; it is an involution, it is nontrivial, and `G_ℝ = {1, c}`
  (`card_GR : Nat.card G_ℝ = 2`); `G_ℝ` is finite and discrete;
* `complexConj S ∈ G_{ℚ,S}`, an involution, and the real decomposition group
  `realDecompGroup S = im(G_ℝ → G_{ℚ,S}) = ⟨complexConj S⟩`, of order at most two;
* the real cohomology terms `realH S M q = H^q_cont(G_ℝ, M)` of a discrete `G_{ℚ,S}`-module and the
  restriction `realRes S M q : H^q(G_{ℚ,S}, M) → H^q(G_ℝ, M)`;
* `realH_one_two_smul` — **real `H¹` is killed by two** (tex 7514–7516): for `G_ℝ = {1, c}` a
  cocycle satisfies `c f(c) = −f(c)`, so `2f` is the coboundary of `−f(c)`.

Only finite (discrete) coefficient modules occur. Kinds: genuine definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Manuscript.AppEK1

open NumberField IsDedekindDomain CategoryTheory ZInQ.Manuscript.RC.SelmerComplex

/-! ### The local group at the real place and complex conjugation -/

/-- **The local Galois group at the real place**, `G_ℝ = Gal(ℝ̄/ℝ)`. -/
abbrev GR : Type := Field.absoluteGaloisGroup ℝ

/-- **The real decomposition map** `G_ℝ → G_ℚ` along `ℚ → ℝ` (for a chosen embedding of algebraic
closures, as at the finite places). -/
def realDecompMap : GR →ₜ* Field.absoluteGaloisGroup ℚ :=
  Field.absoluteGaloisGroup.map (algebraMap ℚ ℝ)

/-- **The real localization map** `p_∞ : G_ℝ → G_{ℚ,S}`: the decomposition map followed by
restriction to `ℚ_S`. -/
def realLocMap (S : Set (HeightOneSpectrum (𝓞 ℚ))) : GR →ₜ* GKS ℚ S :=
  (resAbsCont ℚ S).comp realDecompMap

/-- `ℂ` is an algebraic closure of `ℝ`. -/
theorem isAlgClosure_real_complex : IsAlgClosure ℝ ℂ :=
  ⟨Complex.isAlgClosed, Algebra.IsAlgebraic.of_finite ℝ ℂ⟩

attribute [local instance] isAlgClosure_real_complex

/-- The `ℝ`-isomorphism `ℝ̄ ≃ ℂ` of algebraic closures. -/
def complexEquiv : AlgebraicClosure ℝ ≃ₐ[ℝ] ℂ :=
  IsAlgClosure.equiv ℝ (AlgebraicClosure ℝ) ℂ

/-- The underlying automorphism of `ℝ̄` of an element of `G_ℝ`. -/
def toAut (g : GR) : AlgebraicClosure ℝ ≃ₐ[ℝ] AlgebraicClosure ℝ := g

theorem GR_ext {g h : GR} (H : ∀ x, toAut g x = toAut h x) : g = h :=
  AlgEquiv.ext H

theorem toAut_mul (g h : GR) (x : AlgebraicClosure ℝ) : toAut (g * h) x = toAut g (toAut h x) :=
  rfl

theorem toAut_one (x : AlgebraicClosure ℝ) : toAut 1 x = x :=
  rfl

/-- **Complex conjugation** `c ∈ G_ℝ`, transported from `Complex.conjAe` along `ℝ̄ ≃ ℂ`. -/
def complexConjR : GR :=
  ((complexEquiv.trans Complex.conjAe).trans complexEquiv.symm :
    AlgebraicClosure ℝ ≃ₐ[ℝ] AlgebraicClosure ℝ)

theorem complexConjR_apply (x : AlgebraicClosure ℝ) :
    toAut complexConjR x = complexEquiv.symm (Complex.conjAe (complexEquiv x)) :=
  rfl

/-- **Complex conjugation is an involution.** PROVED. -/
theorem complexConjR_mul_self : complexConjR * complexConjR = 1 := by
  refine GR_ext fun x => ?_
  rw [toAut_mul, toAut_one, complexConjR_apply, complexConjR_apply, AlgEquiv.apply_symm_apply]
  simp

/-- **Complex conjugation is nontrivial.** PROVED. -/
theorem complexConjR_ne_one : complexConjR ≠ 1 := by
  intro h
  have h1 : toAut complexConjR (complexEquiv.symm Complex.I) =
      toAut 1 (complexEquiv.symm Complex.I) := by rw [h]
  rw [complexConjR_apply, toAut_one, AlgEquiv.apply_symm_apply, Complex.conjAe_coe,
    Complex.conj_I] at h1
  have h2 := congrArg complexEquiv h1
  rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply] at h2
  have h3 : (2 : ℂ) * Complex.I = 0 := by linear_combination -h2
  simp at h3

/-- **`G_ℝ = {1, c}`.** PROVED (every `ℝ`-algebra endomorphism of `ℂ` is the identity or
conjugation). -/
theorem eq_one_or_complexConjR (g : GR) : g = 1 ∨ g = complexConjR := by
  rcases Complex.real_algHom_eq_id_or_conj
      ((complexEquiv.symm.trans (toAut g)).trans complexEquiv).toAlgHom with hf | hf
  · left
    refine GR_ext fun x => ?_
    have := DFunLike.congr_fun hf (complexEquiv x)
    change complexEquiv (toAut g (complexEquiv.symm (complexEquiv x))) = complexEquiv x at this
    rw [AlgEquiv.symm_apply_apply] at this
    rw [toAut_one]
    exact complexEquiv.injective this
  · right
    refine GR_ext fun x => ?_
    have := DFunLike.congr_fun hf (complexEquiv x)
    change complexEquiv (toAut g (complexEquiv.symm (complexEquiv x))) =
      Complex.conjAe (complexEquiv x) at this
    rw [AlgEquiv.symm_apply_apply] at this
    rw [complexConjR_apply, ← this, AlgEquiv.symm_apply_apply]

instance : Finite GR := by
  refine Finite.of_surjective (fun b : Bool => if b then complexConjR else 1) fun g => ?_
  rcases eq_one_or_complexConjR g with rfl | rfl
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

/-- **`|G_ℝ| = 2`.** PROVED. -/
theorem card_GR : Nat.card GR = 2 := by
  rw [Nat.card_eq_two_iff]
  refine ⟨1, complexConjR, complexConjR_ne_one.symm, ?_⟩
  ext g
  simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, iff_true]
  exact eq_one_or_complexConjR g

instance : T2Space GR :=
  inferInstanceAs (T2Space (AlgebraicClosure ℝ ≃ₐ[ℝ] AlgebraicClosure ℝ))

/-- `G_ℝ` is discrete (finite and Hausdorff). -/
instance : DiscreteTopology GR := Finite.instDiscreteTopology

/-! ### Complex conjugation in `G_{ℚ,S}` and the real decomposition group -/

variable (S : Set (HeightOneSpectrum (𝓞 ℚ)))

/-- **Complex conjugation in `G_{ℚ,S}`**, the image of `c` under the real localization. -/
def complexConj : GKS ℚ S := realLocMap S complexConjR

/-- **Complex conjugation in `G_{ℚ,S}` is an involution.** PROVED. -/
theorem complexConj_mul_self : complexConj S * complexConj S = 1 := by
  rw [complexConj, ← map_mul, complexConjR_mul_self, map_one]

/-- **The decomposition group of the real place** in `G_{ℚ,S}`: the image of `G_ℝ`. -/
def realDecompGroup : Subgroup (GKS ℚ S) := (realLocMap S).toMonoidHom.range

/-- **The real decomposition group is generated by complex conjugation.** PROVED. -/
theorem realDecompGroup_eq_zpowers : realDecompGroup S = Subgroup.zpowers (complexConj S) := by
  refine le_antisymm ?_ ((Subgroup.zpowers_le).2 ⟨complexConjR, rfl⟩)
  rintro _ ⟨g, rfl⟩
  rcases eq_one_or_complexConjR g with rfl | rfl
  · change realLocMap S 1 ∈ _
    rw [map_one]
    exact Subgroup.one_mem _
  · exact Subgroup.mem_zpowers _

/-- **The real decomposition group has order at most two.** PROVED. -/
theorem card_realDecompGroup_le_two : Nat.card (realDecompGroup S) ≤ 2 := by
  rw [← card_GR]
  exact Nat.card_le_card_of_surjective (fun g => ⟨realLocMap S g, g, rfl⟩)
    (fun ⟨_, g, hg⟩ => ⟨g, Subtype.ext hg⟩)

/-! ### Real cohomology terms -/

section RealCohomology

variable (M : Type) [AddCommGroup M] [DistribMulAction (GKS ℚ S) M] [TopologicalSpace M]
  [DiscreteTopology M] [ContinuousAdd M] [ContinuousSMul (GKS ℚ S) M]

/-- **The real cohomology** `H^q(ℝ, M) = H^q_cont(G_ℝ, M)`, `G_ℝ` acting through `p_∞`. -/
abbrev realH (q : ℕ) : Type := contCohomology ℤ GR (ResMod (realLocMap S) M) q

/-- **The restriction to the real place** `H^q(G_{ℚ,S}, M) → H^q(ℝ, M)`. -/
def realRes (q : ℕ) : contCohomology ℤ (GKS ℚ S) M q ⟶
    contCohomology ℤ GR (ResMod (realLocMap S) M) q :=
  HomologicalComplex.homologyMap (resCochains (k := ℤ) (M := M) (realLocMap S)) q

/-- Two kills a module isomorphic to a module killed by two. -/
theorem two_smul_eq_zero_of_iso {X Y : ModuleCat.{0} ℤ} (e : X ≅ Y)
    (hY : ∀ y : Y, (2 : ℤ) • y = 0) (x : X) : (2 : ℤ) • x = 0 := by
  have h := hY (e.hom x)
  rw [← map_zsmul] at h
  have h' := congrArg e.inv.hom h
  rwa [← ModuleCat.comp_apply, e.hom_inv_id, ModuleCat.id_apply, map_zero] at h'

/-- In `H¹(G, A)` for `G = {1, c}`, two kills every class: `2f = d(−f(c))`. -/
theorem groupCohomology_one_two_smul (A : Rep.{0} ℤ GR) (x : groupCohomology.H1 A) :
    (2 : ℤ) • x = 0 := by
  induction x using groupCohomology.H1_induction_on with
  | _ f =>
    rw [← map_zsmul, groupCohomology.H1π_eq_zero_iff]
    refine ⟨-(f.1 complexConjR), funext fun g => ?_⟩
    have hcoc := (groupCohomology.mem_cocycles₁_iff (A := A) f.1).1 f.2
    have hc := hcoc complexConjR complexConjR
    have h1 : f.1 1 = 0 := groupCohomology.cocycles₁_map_one f
    rw [complexConjR_mul_self, h1] at hc
    rw [groupCohomology.d₀₁_hom_apply]
    rcases eq_one_or_complexConjR g with rfl | rfl
    · change (A.ρ 1) (-f.1 complexConjR) - -f.1 complexConjR = (2 : ℤ) • f.1 1
      rw [h1, map_one, Module.End.one_apply, sub_self]
      exact (zsmul_zero 2).symm
    · change (A.ρ complexConjR) (-f.1 complexConjR) - -f.1 complexConjR =
        (2 : ℤ) • f.1 complexConjR
      have : (A.ρ complexConjR) (f.1 complexConjR) = -(f.1 complexConjR) :=
        eq_neg_of_add_eq_zero_left hc.symm
      rw [map_neg, this]
      abel

/-- **Real `H¹` is killed by two** (tex 7514–7516). PROVED: `G_ℝ` is discrete, so continuous
cohomology is group cohomology (`contCohomologyIsoOfDiscrete`), and there `2f = d(−f(c))`. -/
theorem realH_one_two_smul (x : realH S M 1) : (2 : ℤ) • x = 0 :=
  two_smul_eq_zero_of_iso (contCohomologyIsoOfDiscrete (k := ℤ) (G := GR)
    (M := ResMod (realLocMap S) M) 1) (groupCohomology_one_two_smul _) x

end RealCohomology

end ZInQ.Manuscript.AppEK1
