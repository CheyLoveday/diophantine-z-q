import ZInQKernel.Contrib.OneProof.MsEvenModel.BridgeBMain
import ZInQKernel.Contrib.OneProof.MsAppFLocal.Characters
import ZInQKernel.Contrib.OneProof.RC.EvenJoin.LocalReciprocitySign
import ZInQKernel.Contrib.OneProof.RC.EvenJoin.PlacedRamifiedNewvector

/-!
# Carayol's principal-series comparison from the ramified line

Manuscript `diophantine_zq.tex`, App F (tex 9778–9811, 9866–9873). From the place-level
ramified line of Carayol's Théorème A (`RamLineAt`: a basis diagonalizing the decomposition
group at a place above `q`, with the first character unramified and of Frobenius value `a`)
and the quadratic determinant on inertia (`DetFlip`), we produce the principal-series
comparison `CarayolPrincipal` for the explicit inducing pair:

* `μ₁` unramified with `μ₁(ϖ) = a / r`, where `r² = q`;
* `μ₂` tamely ramified, quadratic on units, with value at `ϖ` read off from the second
  diagonal character at the Frobenius lift and the unit part of its reciprocity image.

The characters `σ₁, σ₂` of the comparison are the inverses of the two diagonal characters
of the decomposition group at the ideal `P.Q` (which lies in the decomposition group of a
place dominating it). The Weil formula is checked on the generators of the Weil subgroup:
on inertia (trivial first character, quadratic second character via the determinant and the
residual cyclotomic reading of reciprocity) and at the Frobenius lift.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Ms2AppFLocal

open ZInQ.Manuscript AddressGenuine EvenJoin O12 O12Local Matrix
open ZInQ.Manuscript.RC.MsAppFLocal ZInQ.Manuscript.RC.PrintsArith
open scoped Pointwise

/-! ## The quadratic residue character with values in a field -/

/-- The quadratic residue character of `(ℤ/q)ˣ`, with values `±1` in a field. -/
def quadResidue (q : ℕ) [Fact q.Prime] (K : Type*) [Field K] : (ZMod q)ˣ →* Kˣ :=
  (Units.map (Int.castRingHom K).toMonoidHom).comp (quadraticChar (ZMod q)).toUnitHom

theorem quadResidue_apply {q : ℕ} [Fact q.Prime] (K : Type*) [Field K] (x : (ZMod q)ˣ) :
    (quadResidue q K x : K) = ((quadraticChar (ZMod q) (x : ZMod q) : ℤ) : K) := by
  simp [quadResidue]

theorem quadResidue_ne_one {q : ℕ} [Fact q.Prime] (K : Type*) [Field K] [CharZero K]
    (hq2 : q ≠ 2) : quadResidue q K ≠ 1 := by
  intro h
  obtain ⟨x, hx⟩ := quadraticChar_exists_neg_one' (F := ZMod q)
    (by rw [ZMod.ringChar_zmod_n]; exact hq2)
  have e := congrArg (fun χ : (ZMod q)ˣ →* Kˣ => (χ x : K)) h
  simp only [quadResidue_apply, hx, MonoidHom.one_apply, Units.val_one] at e
  norm_num at e

/-! ## Diagonal characters -/

section Diagonal

variable {K : Type*} [Field K] {G : Type*} [Group G] (H : Subgroup G)
  (ρ : G →* GL (Fin 2) K) (b : GL (Fin 2) K) (m₁ m₂ : G → K)

/-- A function multiplicative and nonvanishing on a subgroup, as a character of it. -/
def unitChar (m : G → K) (h1 : m 1 = 1) (hmul : ∀ g ∈ H, ∀ h ∈ H, m (g * h) = m g * m h)
    (hne : ∀ g ∈ H, m g ≠ 0) : H →* Kˣ where
  toFun g := Units.mk0 (m g) (hne g g.2)
  map_one' := Units.ext h1
  map_mul' g h := Units.ext (hmul g g.2 h h.2)

theorem unitChar_apply (m : G → K) (h1 : m 1 = 1)
    (hmul : ∀ g ∈ H, ∀ h ∈ H, m (g * h) = m g * m h) (hne : ∀ g ∈ H, m g ≠ 0) (g : H) :
    ((unitChar H m h1 hmul hne g : Kˣ) : K) = m g := rfl

variable (hd : ∀ g ∈ H,
  (↑(b * ρ g * b⁻¹) : Matrix (Fin 2) (Fin 2) K) = diagonal ![m₁ g, m₂ g])

include hd

theorem diag_one : m₁ 1 = 1 ∧ m₂ 1 = 1 := by
  have e := hd 1 H.one_mem
  rw [map_one, mul_one, mul_inv_cancel, Units.val_one] at e
  have e0 := congrFun (congrFun e 0) 0
  have e1 := congrFun (congrFun e 1) 1
  simp at e0 e1
  exact ⟨e0.symm, e1.symm⟩

theorem diag_mul {g h : G} (hg : g ∈ H) (hh : h ∈ H) :
    m₁ (g * h) = m₁ g * m₁ h ∧ m₂ (g * h) = m₂ g * m₂ h := by
  have e : b * ρ (g * h) * b⁻¹ = (b * ρ g * b⁻¹) * (b * ρ h * b⁻¹) := by
    rw [map_mul]
    group
  have e2 : (↑(b * ρ (g * h) * b⁻¹) : Matrix (Fin 2) (Fin 2) K) =
      (↑(b * ρ g * b⁻¹) : Matrix (Fin 2) (Fin 2) K) *
        (↑(b * ρ h * b⁻¹) : Matrix (Fin 2) (Fin 2) K) := by
    rw [e, Units.val_mul]
  rw [hd _ (H.mul_mem hg hh), hd g hg, hd h hh, diagonal_mul_diagonal] at e2
  have e0 := congrFun (congrFun e2 0) 0
  have e1 := congrFun (congrFun e2 1) 1
  simp at e0 e1
  exact ⟨e0, e1⟩

theorem diag_det {g : G} (hg : g ∈ H) :
    (↑(ρ g) : Matrix (Fin 2) (Fin 2) K).det = m₁ g * m₂ g := by
  rw [← EvenDensity.BridgeB.det_conj b (ρ g), hd g hg, det_diagonal, Fin.prod_univ_two]
  rfl

theorem diag_ne {g : G} (hg : g ∈ H) : m₁ g ≠ 0 ∧ m₂ g ≠ 0 := by
  have h := (Matrix.GeneralLinearGroup.det (ρ g)).ne_zero
  rw [Matrix.GeneralLinearGroup.val_det_apply, diag_det H ρ b m₁ m₂ hd hg] at h
  exact mul_ne_zero_iff.mp h

theorem diag_inv {g : G} (hg : g ∈ H) : m₁ g⁻¹ = (m₁ g)⁻¹ ∧ m₂ g⁻¹ = (m₂ g)⁻¹ := by
  have hm := diag_mul H ρ b m₁ m₂ hd hg (H.inv_mem hg)
  have h1 := diag_one H ρ b m₁ m₂ hd
  have hn := diag_ne H ρ b m₁ m₂ hd hg
  rw [mul_inv_cancel] at hm
  constructor
  · exact eq_inv_of_mul_eq_one_right (hm.1.symm.trans h1.1)
  · exact eq_inv_of_mul_eq_one_right (hm.2.symm.trans h1.2)

/-- The first diagonal character. -/
def diagChar₁ : H →* Kˣ :=
  unitChar H m₁ (diag_one H ρ b m₁ m₂ hd).1
    (fun _ hg _ hh => (diag_mul H ρ b m₁ m₂ hd hg hh).1)
    (fun _ hg => (diag_ne H ρ b m₁ m₂ hd hg).1)

/-- The second diagonal character. -/
def diagChar₂ : H →* Kˣ :=
  unitChar H m₂ (diag_one H ρ b m₁ m₂ hd).2
    (fun _ hg _ hh => (diag_mul H ρ b m₁ m₂ hd hg hh).2)
    (fun _ hg => (diag_ne H ρ b m₁ m₂ hd hg).2)

theorem diagChar₁_apply (g : H) : ((diagChar₁ H ρ b m₁ m₂ hd g : Kˣ) : K) = m₁ g := rfl

theorem diagChar₂_apply (g : H) : ((diagChar₂ H ρ b m₁ m₂ hd g : Kˣ) : K) = m₂ g := rfl

/-- The dual comparison: the transpose of the conjugated inverse is diagonal with the inverse
characters. -/
theorem diag_dual (g : H) :
    (↑(b * (ρ g)⁻¹ * b⁻¹) : Matrix (Fin 2) (Fin 2) K).transpose =
      diagonal ![(((diagChar₁ H ρ b m₁ m₂ hd)⁻¹ g : Kˣ) : K),
        (((diagChar₂ H ρ b m₁ m₂ hd)⁻¹ g : Kˣ) : K)] := by
  rw [← map_inv, hd _ (H.inv_mem g.2), diagonal_transpose, MonoidHom.inv_apply,
    MonoidHom.inv_apply, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, diagChar₁_apply,
    diagChar₂_apply, (diag_inv H ρ b m₁ m₂ hd g.2).1, (diag_inv H ρ b m₁ m₂ hd g.2).2]

end Diagonal

/-! ## Characters of the Weil subgroup -/

/-- Two characters of the Weil subgroup agreeing on inertia and at the Frobenius lift agree. -/
theorem weil_hom_ext {q : ℕ} {P : LocalPair q} {M : Type*} [Group M] (f g : weilAt P →* M)
    (hI : ∀ τ (hτ : τ ∈ P.Q.inertia GalQ),
      f ⟨τ, Subgroup.subset_closure (Or.inl hτ)⟩ = g ⟨τ, Subgroup.subset_closure (Or.inl hτ)⟩)
    (hφ : f ⟨P.φ, Subgroup.subset_closure (Or.inr (Set.mem_singleton _))⟩ =
      g ⟨P.φ, Subgroup.subset_closure (Or.inr (Set.mem_singleton _))⟩) : f = g := by
  suffices h : ∀ (x : GalQ)
      (hx : x ∈ Subgroup.closure ((P.Q.inertia GalQ : Set GalQ) ∪ {P.φ})),
      f ⟨x, hx⟩ = g ⟨x, hx⟩ by
    exact MonoidHom.ext fun w => h w.1 w.2
  intro x hx
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with hy | hy
    · exact hI y hy
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      exact hφ
  | one => exact (map_one f).trans (map_one g).symm
  | mul y z hy hz ihy ihz =>
    have e : (⟨y * z, Subgroup.mul_mem _ hy hz⟩ : weilAt P) = ⟨y, hy⟩ * ⟨z, hz⟩ := rfl
    rw [e, map_mul, map_mul, ihy, ihz]
  | inv y hy ihy =>
    have e : (⟨y⁻¹, Subgroup.inv_mem _ hy⟩ : weilAt P) = (⟨y, hy⟩ : weilAt P)⁻¹ := rfl
    rw [e, map_inv, map_inv, ihy]

/-! ## The determinant on inertia -/

theorem det_inertia {K : Type*} [Field K] (ρ : GalQ →* GL (Fin 2) K) {q : ℕ}
    (hdet : EvenDensity.BridgeB.DetFlip ρ q) (P : LocalPair q) {τ : GalQ}
    (hτ : τ ∈ P.Q.inertia GalQ) :
    (↑(ρ τ) : Matrix (Fin 2) (Fin 2) K).det = if bitChar q τ = 1 then 1 else -1 := by
  have h01 : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
  split_ifs with h1
  · have hτ' : τ * P.τ ∈ P.Q.inertia GalQ := Subgroup.mul_mem _ hτ P.inertia
    have hb' : bitChar q (τ * P.τ) = Multiplicative.ofAdd 1 := by
      rw [map_mul, h1, P.flip, one_mul]
    have e := hdet P.Q P.maximal P.above _ hτ' hb'
    have e2 := hdet P.Q P.maximal P.above _ P.inertia P.flip
    rw [map_mul, Units.val_mul, det_mul, e2] at e
    linear_combination -e
  · have hb : bitChar q τ = Multiplicative.ofAdd 1 := by
      generalize bitChar q τ = x at h1 ⊢
      revert x
      decide
    exact hdet P.Q P.maximal P.above τ hτ hb

/-! ## The comparison -/

theorem carayolPrincipal_of_line {K : Type} [Field K] [CharZero K] {q : ℕ} [Fact q.Prime]
    (hq2 : q ≠ 2) (P : LocalPair q) (C : ReciprocityAt P) (hC : ReciprocityAt.ResidueCyclotomic C)
    (ρ : GalQ →* GL (Fin 2) K) {a : K} (ha : a ≠ 0)
    (hline : EvenDensity.BridgeB.RamLineAt ρ q a) (hdet : EvenDensity.BridgeB.DetFlip ρ q)
    (r : Kˣ) :
    ∃ μ₂ : LocalCharacter q K, charConductor q μ₂ 1 ∧
      (∀ u hu, (μ₂ u : K) = (quadraticChar (ZMod q) (localUnitResidue u hu) : K)) ∧
      Nonempty (CarayolPrincipal P ρ C
        (unramChar (p := q) (Units.mk0 (a / r) (div_ne_zero ha r.ne_zero))) μ₂
        (halfModulusOfRoot q r)) := by
  have hqp : q.Prime := Fact.out
  -- a place of `ℚ̄` dominating `ℤ̄` at `P.Q`; it lies over `q`
  obtain ⟨v, hv1, hv2⟩ := EvenDensity.BridgeB.exists_dominating P.maximal
  have hlies : PkgI4.LiesOver v q := by
    have h := hv2 _ P.above
    have e : ((((q : ℤ) : Zbar)) : Qbar) = (q : Qbar) := by simp
    rw [e] at h
    exact (ValuationSubring.mem_nonunits_iff v).2 h
  -- Carayol's ramified line at this place
  obtain ⟨b, m₁, m₂, hdiag, hI, hF⟩ := hline v hlies
  have hdec : ∀ g ∈ DecompositionAt P, g ∈ v.decompositionSubgroup ℚ := by
    intro g hg
    refine EvenDensity.BridgeB.mem_decomposition_of_preserves P.maximal hv1 hv2 hqp P.above
      (fun z => ?_)
    have hg' : g • P.Q = P.Q := hg
    have h := Ideal.smul_mem_pointwise_smul_iff (a := g) (S := P.Q) (x := z)
    rwa [hg'] at h
  have hD : ∀ g ∈ DecompositionAt P,
      (↑(b * ρ g * b⁻¹) : Matrix (Fin 2) (Fin 2) K) = diagonal ![m₁ g, m₂ g] :=
    fun g hg => hdiag ⟨g, hdec g hg⟩
  have hIn : ∀ τ ∈ P.Q.inertia GalQ, m₁ τ = 1 := by
    intro τ hτ
    obtain ⟨_, hτI⟩ :=
      EvenDensity.BridgeB.mem_inertia_of_mem P.maximal hv1 hv2 hqp P.above hτ (v := v)
    exact hI _ hτI
  have hFr : m₁ P.φ = a :=
    hF P.φ (EvenDensity.BridgeB.isArithFrob_of P.maximal hv1 hv2 hqp P.above P.frob)
  have hφD : P.φ ∈ DecompositionAt P :=
    weilAt_le_decomposition P (Subgroup.subset_closure (Or.inr (Set.mem_singleton _)))
  have hτD : ∀ τ ∈ P.Q.inertia GalQ, τ ∈ DecompositionAt P := fun τ hτ =>
    weilAt_le_decomposition P (Subgroup.subset_closure (Or.inl hτ))
  -- the second diagonal character on inertia is the determinant, i.e. the quadratic sign
  have hm₂τ : ∀ τ ∈ P.Q.inertia GalQ, m₂ τ = if bitChar q τ = 1 then 1 else -1 := by
    intro τ hτ
    have e := diag_det _ ρ b m₁ m₂ hD (hτD τ hτ)
    rw [det_inertia ρ hdet P hτ, hIn τ hτ, one_mul] at e
    exact e.symm
  -- the unit part of the reciprocity image of the Frobenius lift
  let wφ : weilAt P := ⟨P.φ, Subgroup.subset_closure (Or.inr (Set.mem_singleton _))⟩
  obtain ⟨u, hu, hwu⟩ := C.frob_value wφ rfl
  have hm₂φ := (diag_ne _ ρ b m₁ m₂ hD hφD).2
  have hm₁φ := (diag_ne _ ρ b m₁ m₂ hD hφD).1
  -- the value at the uniformizer of the ramified inducing character
  obtain ⟨c, hc⟩ : ∃ c : Kˣ,
      c = Units.mk0 (m₂ P.φ) hm₂φ * quadResidue q K (unitResidue u hu) * r⁻¹ := ⟨_, rfl⟩
  have hμ₂u : ∀ u' hu', (tameChar (quadResidue q K) c u' : K) =
      (quadraticChar (ZMod q) (localUnitResidue u' hu') : K) := by
    intro u' hu'
    rw [tameChar_unit _ _ u' hu', quadResidue_apply]
    rfl
  have hsign := reciprocity_quadratic_of_residue hq2 C hC _ hμ₂u
  have hhalfφ : halfModulusOfRoot q r (uniformizer q) = r⁻¹ := by
    simp [halfModulusOfRoot, uniformizer]
  refine ⟨tameChar (quadResidue q K) c,
    tameChar_conductor_one _ _ (quadResidue_ne_one K hq2), hμ₂u, ⟨?_⟩⟩
  have key₁ : ((diagChar₁ (DecompositionAt P) ρ b m₁ m₂ hD)⁻¹).comp
      (Subgroup.inclusion (weilAt_le_decomposition P)) =
      ((unramChar (p := q) (Units.mk0 (a / r) (div_ne_zero ha r.ne_zero))).comp C.toUnits) *
        ((halfModulusOfRoot q r).comp C.toUnits)⁻¹ := by
    apply weil_hom_ext
    · intro τ hτ
      have hun := C.inertia_unit ⟨τ, Subgroup.subset_closure (Or.inl hτ)⟩ hτ
      have e1 : diagChar₁ (DecompositionAt P) ρ b m₁ m₂ hD ⟨τ, hτD τ hτ⟩ = 1 :=
        Units.ext (hIn τ hτ)
      simp only [MonoidHom.comp_apply, MonoidHom.mul_apply, MonoidHom.inv_apply]
      rw [(unramChar_conductor _).1 _ ⟨hun, Or.inl rfl⟩,
        halfModulusOfRoot_units q r _ ⟨hun, Or.inl rfl⟩]
      change (diagChar₁ (DecompositionAt P) ρ b m₁ m₂ hD ⟨τ, hτD τ hτ⟩)⁻¹ = _
      rw [e1]
      simp
    · simp only [MonoidHom.comp_apply, MonoidHom.mul_apply, MonoidHom.inv_apply]
      change (diagChar₁ (DecompositionAt P) ρ b m₁ m₂ hD ⟨P.φ, hφD⟩)⁻¹ =
        unramChar (p := q) (Units.mk0 (a / r) (div_ne_zero ha r.ne_zero)) (C.toUnits wφ) *
          (halfModulusOfRoot q r (C.toUnits wφ))⁻¹
      rw [hwu, map_mul, map_mul, map_inv, map_inv, hhalfφ, unramChar_uniformizer,
        (unramChar_conductor _).1 u ⟨hu, Or.inl rfl⟩,
        halfModulusOfRoot_units q r u ⟨hu, Or.inl rfl⟩]
      apply Units.ext
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_one,
        diagChar₁_apply, hFr]
      field_simp
  have key₂ : ((diagChar₂ (DecompositionAt P) ρ b m₁ m₂ hD)⁻¹).comp
      (Subgroup.inclusion (weilAt_le_decomposition P)) =
      ((tameChar (quadResidue q K) c).comp C.toUnits) *
        ((halfModulusOfRoot q r).comp C.toUnits)⁻¹ := by
    apply weil_hom_ext
    · intro τ hτ
      have hun := C.inertia_unit ⟨τ, Subgroup.subset_closure (Or.inl hτ)⟩ hτ
      have hs := hsign ⟨τ, Subgroup.subset_closure (Or.inl hτ)⟩ hτ
      simp only [MonoidHom.comp_apply, MonoidHom.mul_apply, MonoidHom.inv_apply]
      rw [halfModulusOfRoot_units q r _ ⟨hun, Or.inl rfl⟩]
      apply Units.ext
      change (m₂ τ)⁻¹ = _
      rw [Units.val_mul, hs, inv_one, Units.val_one, mul_one, hm₂τ τ hτ]
      change _ = if bitChar q τ = 1 then (1 : K) else -1
      split_ifs <;> norm_num
    · simp only [MonoidHom.comp_apply, MonoidHom.mul_apply, MonoidHom.inv_apply]
      change (diagChar₂ (DecompositionAt P) ρ b m₁ m₂ hD ⟨P.φ, hφD⟩)⁻¹ =
        tameChar (quadResidue q K) c (C.toUnits wφ) * (halfModulusOfRoot q r (C.toUnits wφ))⁻¹
      rw [hwu, map_mul, map_mul, map_inv, map_inv, hhalfφ, tameChar_uniformizer,
        tameChar_unit _ _ u hu, halfModulusOfRoot_units q r u ⟨hu, Or.inl rfl⟩, hc]
      apply Units.ext
      have hQ := (quadResidue q K (unitResidue u hu)).ne_zero
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_one,
        diagChar₂_apply]
      field_simp
  refine { σ₁ := (diagChar₁ (DecompositionAt P) ρ b m₁ m₂ hD)⁻¹
           σ₂ := (diagChar₂ (DecompositionAt P) ρ b m₁ m₂ hD)⁻¹
           b := b
           dual_compare := diag_dual _ ρ b m₁ m₂ hD
           weil_formula := ?_ }
  intro w
  have k1 := DFunLike.congr_fun key₁ w
  have k2 := DFunLike.congr_fun key₂ w
  simp only [MonoidHom.comp_apply, MonoidHom.mul_apply, MonoidHom.inv_apply] at k1 k2
  simp only [inv_inv]
  exact ⟨k1, k2⟩

end ZInQ.Manuscript.RC.Ms2AppFLocal
