import ZInQKernel.Contrib.TauCeti.Algebra.Module.Torsion.TateModule
import ZInQKernel.Contrib.CloudB2X0Transitive.Vendor.AnthropicFLT.Theorems.Thm_WeierstrassCurve_nonempty_torsionBy_addEquiv_zmod_prod_of_isAlgClosed

/-!
# The `2`-adic Tate module of an elliptic curve over `ℚ` and its Galois action

Let `E` be an elliptic curve over `ℚ`, let `ℚ̄ = Qbar` and let
`G = Gal(ℚ̄/ℚ)`, with its Krull topology. The group `G` acts on `E(ℚ̄)` through its action on
coordinates. The `2^n`-torsion subgroup `E[2^n]` is stable, and since `ℚ̄` is algebraically
closed of characteristic zero, `E[2^n] ≃ (ℤ/2^n)²`. The stabilizer of a point `(x, y)` contains
the subgroup fixing the finite extension `ℚ(x, y)`, so every stabilizer is open. Passing to the
inverse limit along multiplication by `2` gives the Tate module `T₂E`, which is free of rank
two over `ℤ₂`, and the action of `G` on `T₂E` is `ℤ₂`-linear and jointly continuous.

Everything is stated for an arbitrary algebraic closure `ℚ̄` of `ℚ` (a field `Qbar` of
characteristic zero with `IsAlgClosure ℚ Qbar`), with one-line specializations to
`Qbar`. For an algebraically closed field `Ω` over a field `F` of characteristic
zero, the algebraic closure `algebraicClosure ℚ Ω` of `ℚ` in `Ω` is such a field, and restriction
gives a continuous homomorphism `Gal(Ω/F) → Gal(ℚ̄/ℚ)` through which `Gal(Ω/F)` acts continuously
on `T₂E`.

## Main definitions

* `ellPoints E Qbar`: the group `E(ℚ̄)`, with `σ ∈ G` acting by `WeierstrassCurve.Affine.Point.map`.
* `ellTorsion E Qbar n`: the subgroup `E[2^n]` of `E(ℚ̄)`, with the restricted action.
* `ellTate E Qbar`: the `2`-adic Tate module `T₂E = lim_n E[2^n]`.
* `ellTateProj E Qbar n`: the projection `T₂E → E[2^n]`.
* `ellTateRep E Qbar`: the representation `G →* Aut_{ℤ₂}(T₂E)`.

## Main results

* `nonempty_addEquiv_ellTorsion`, `natCard_ellTorsion`: `E[2^n] ≃ (ℤ/2^n)²` and `#E[2^n] = 4^n`.
* `isOpen_stabilizer_ellPoints`, `isOpen_stabilizer_ellTorsion`: every stabilizer is open.
* `finrank_ellTate`: `T₂E` is free of rank `2` over `ℤ₂` (with `Module.Free`, `Module.Finite`).
* `continuous_ellTateRep`: `(σ, t) ↦ ρ(σ) t` is jointly continuous.
* `ellTateProj_ellTateRep`: the level-`n` component of `ρ(σ) t` is `σ` applied to that of `t`.
* `ellTateRep_twoAdicOpen`: `{σ | ρ(σ) x - x ∈ 2^n T₂E}` is open.
* `galRestrictQbar`, `continuous_galRestrictQbar`: restriction `Gal(Ω/F) →* Gal(ℚ̄/ℚ)` for
  `ℚ̄ = algebraicClosure ℚ Ω`, and its continuity.
* `ellTateRepRestrict`, `continuous_ellTateRepRestrict`, `ellTateRepRestrict_twoAdicOpen`: the
  action of `Gal(Ω/F)` on `T₂E` through restriction.
-/

open WeierstrassCurve

namespace ZInQ.Manuscript.RC.Even

noncomputable section

variable (E : WeierstrassCurve ℚ) (Qbar : Type*) [Field Qbar] [CharZero Qbar] [DecidableEq Qbar]

/-! ### Points and the Galois action -/

/-- The group `E(ℚ̄)` of points of `E` with coordinates in `ℚ̄`. -/
abbrev ellPoints : Type _ :=
  (WeierstrassCurve.Affine.baseChange E Qbar).Point

/-- The point map of `σ ∈ Gal(ℚ̄/ℚ)`: apply `σ` to both coordinates. -/
def ellPointMap (σ : Gal(Qbar/ℚ)) : ellPoints E Qbar →+ ellPoints E Qbar :=
  WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom

/-- The Galois action on `E(ℚ̄)` is the point map. -/
theorem ellPointMap_apply (σ : Gal(Qbar/ℚ)) (P : ellPoints E Qbar) :
    ellPointMap E Qbar σ P = σ • P :=
  rfl

/-- `σ` sends the affine point `(x, y)` to `(σ x, σ y)`. -/
theorem ell_smul_some (σ : Gal(Qbar/ℚ)) {x y : Qbar}
    (h : (WeierstrassCurve.Affine.baseChange E Qbar).Nonsingular x y) :
    ∃ h' : (WeierstrassCurve.Affine.baseChange E Qbar).Nonsingular (σ x) (σ y),
      σ • (WeierstrassCurve.Affine.Point.some x y h : ellPoints E Qbar) =
        WeierstrassCurve.Affine.Point.some (σ x) (σ y) h' :=
  ⟨_, rfl⟩

/-- `σ` fixes the point at infinity. -/
theorem ell_smul_zero_point (σ : Gal(Qbar/ℚ)) :
    σ • (WeierstrassCurve.Affine.Point.zero : ellPoints E Qbar) = WeierstrassCurve.Affine.Point.zero :=
  rfl

/-! ### The `2^n`-torsion -/

/-- The subgroup `E[2^n]` of `2^n`-torsion points of `E(ℚ̄)`. The exponent is written as the cast
of the natural number `2^n`, matching the torsion levels of the Tate module; see
`ellTorsion_eq` for the form with the integer `2^n`. -/
abbrev ellTorsion (n : ℕ) : Submodule ℤ (ellPoints E Qbar) :=
  Submodule.torsionBy ℤ (ellPoints E Qbar) ((2 ^ n : ℕ) : ℤ)

theorem ellTorsion_eq (n : ℕ) :
    ellTorsion E Qbar n = Submodule.torsionBy ℤ (ellPoints E Qbar) (2 ^ n) := by
  rw [ellTorsion, Nat.cast_pow, Nat.cast_ofNat]

/-- The action on `E[2^n]` is the restriction of the action on `E(ℚ̄)`. -/
theorem coe_smul_ellTorsion (n : ℕ) (σ : Gal(Qbar/ℚ)) (P : ellTorsion E Qbar n) :
    ((σ • P : ellTorsion E Qbar n) : ellPoints E Qbar) = σ • (P : ellPoints E Qbar) :=
  rfl

section Elliptic

variable [IsAlgClosure ℚ Qbar] [E.IsElliptic]

/-- `E[2^n] ≃ (ℤ/2^n)²`, since `ℚ̄` is algebraically closed of characteristic `0`. -/
theorem nonempty_addEquiv_ellTorsion (n : ℕ) :
    Nonempty (ZMod (2 ^ n) × ZMod (2 ^ n) ≃+ ellTorsion E Qbar n) := by
  have : IsAlgClosed Qbar := IsAlgClosure.isAlgClosed ℚ
  exact WeierstrassCurve.nonempty_torsionBy_addEquiv_zmod_prod_of_isAlgClosed
    (K := Qbar) E (n := 2 ^ n) (Nat.cast_ne_zero.mpr (pow_ne_zero n two_ne_zero))

/-- `#E[2^n] = 4^n`. -/
theorem natCard_ellTorsion (n : ℕ) : Nat.card (ellTorsion E Qbar n) = 4 ^ n := by
  obtain ⟨e⟩ := nonempty_addEquiv_ellTorsion E Qbar n
  rw [← Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_zmod, ← mul_pow]
  norm_num

instance finite_ellTorsion (n : ℕ) : Finite (ellTorsion E Qbar n) :=
  Nat.finite_of_card_ne_zero (by rw [natCard_ellTorsion]; positivity)

end Elliptic

/-! ### Discreteness of the action -/

/-- The stabilizer of every point of `E(ℚ̄)` is open: it contains the subgroup fixing the finite
extension of `ℚ` generated by the coordinates of the point. -/
theorem isOpen_stabilizer_ellPoints [IsAlgClosure ℚ Qbar] (P : ellPoints E Qbar) :
    IsOpen (MulAction.stabilizer Gal(Qbar/ℚ) P : Set Gal(Qbar/ℚ)) := by
  rcases P with _ | ⟨x, y, h⟩
  · have htop : MulAction.stabilizer Gal(Qbar/ℚ)
        (WeierstrassCurve.Affine.Point.zero : ellPoints E Qbar) = ⊤ :=
      Subgroup.eq_top_iff' _ |>.2 fun σ => ell_smul_zero_point E Qbar σ
    rw [htop, Subgroup.coe_top]
    exact isOpen_univ
  · let K : IntermediateField ℚ Qbar :=
      IntermediateField.adjoin ℚ ({x, y} : Set Qbar)
    have : FiniteDimensional ℚ K :=
      IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
    refine Subgroup.isOpen_mono (fun σ hσ => ?_) K.fixingSubgroup_isOpen
    have hx : σ x = x := (K.mem_fixingSubgroup_iff σ).1 hσ x
      (IntermediateField.subset_adjoin ℚ _ (Set.mem_insert x {y}))
    have hy : σ y = y := (K.mem_fixingSubgroup_iff σ).1 hσ y
      (IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem x rfl))
    obtain ⟨h', hσP⟩ := ell_smul_some E Qbar σ h
    rw [MulAction.mem_stabilizer_iff, hσP, WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨hx, hy⟩

/-- The stabilizer of every point of `E[2^n]` is open. -/
theorem isOpen_stabilizer_ellTorsion [IsAlgClosure ℚ Qbar] (n : ℕ) (P : ellTorsion E Qbar n) :
    IsOpen (MulAction.stabilizer Gal(Qbar/ℚ) P : Set Gal(Qbar/ℚ)) := by
  have heq : MulAction.stabilizer Gal(Qbar/ℚ) P =
      MulAction.stabilizer Gal(Qbar/ℚ) (P : ellPoints E Qbar) := by
    ext σ
    rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, Subtype.ext_iff,
      coe_smul_ellTorsion]
  rw [heq]
  exact isOpen_stabilizer_ellPoints E Qbar P

/-- The orbit map `σ ↦ σ • P` of a point of `E(ℚ̄)` is locally constant on `Gal(ℚ̄/ℚ)`: it is
constant on the cosets of the open stabilizer. -/
theorem isLocallyConstant_smul_ellPoints [IsAlgClosure ℚ Qbar] (P : ellPoints E Qbar) :
    IsLocallyConstant fun σ : Gal(Qbar/ℚ) => σ • P := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun σ => ?_
  have hS : (MulAction.stabilizer Gal(Qbar/ℚ) P : Set Gal(Qbar/ℚ)) ∈
      nhds (σ⁻¹ * σ) := by
    rw [inv_mul_cancel]
    exact (isOpen_stabilizer_ellPoints E Qbar P).mem_nhds (one_mem _)
  have hc : Continuous fun τ : Gal(Qbar/ℚ) => σ⁻¹ * τ :=
    continuous_const.mul continuous_id
  filter_upwards [hc.continuousAt.preimage_mem_nhds hS] with τ hτ
  rw [Set.mem_preimage, SetLike.mem_coe, MulAction.mem_stabilizer_iff, mul_smul,
    inv_smul_eq_iff] at hτ
  exact hτ

/-! ### The Tate module -/

/-- The `2`-adic Tate module `T₂E = lim_n E[2^n]`, with transition maps multiplication by `2`. -/
abbrev ellTate : Type _ :=
  TauCeti.TateModule 2 (ellPoints E Qbar)

/-- The `n`-th level of the Tate-module tower is `E[2^n]`. -/
def ellLevelEquiv (n : ℕ) : TauCeti.TateModuleLevel 2 (ellPoints E Qbar) n ≃+ ellTorsion E Qbar n where
  toFun P := ⟨P.1, P.2⟩
  invFun P := ⟨P.1, P.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- The projection `T₂E → E[2^n]`. -/
def ellTateProj (n : ℕ) : ellTate E Qbar →+ ellTorsion E Qbar n :=
  (ellLevelEquiv E Qbar n).toAddMonoidHom.comp (TauCeti.TateModule.proj n)

theorem coe_ellTateProj (n : ℕ) (t : ellTate E Qbar) :
    (ellTateProj E Qbar n t : ellPoints E Qbar) = (TauCeti.TateModule.proj n t : ellPoints E Qbar) :=
  rfl

section Elliptic

variable [IsAlgClosure ℚ Qbar] [E.IsElliptic]

theorem natCard_ellTateModuleLevel (n : ℕ) :
    Nat.card (TauCeti.TateModuleLevel 2 (ellPoints E Qbar) n) = (2 ^ n) ^ 2 := by
  rw [Nat.card_congr (ellLevelEquiv E Qbar n).toEquiv, natCard_ellTorsion, ← pow_mul, mul_comm,
    pow_mul]
  norm_num

/-- `T₂E ≃ ℤ₂²`. -/
theorem nonempty_linearEquiv_ellTate : Nonempty (ellTate E Qbar ≃ₗ[ℤ_[2]] (Fin 2 → ℤ_[2])) :=
  TauCeti.TateModule.nonempty_linearEquiv_of_natCard (natCard_ellTateModuleLevel E Qbar)

instance free_ellTate : Module.Free ℤ_[2] (ellTate E Qbar) :=
  TauCeti.TateModule.free_of_natCard (natCard_ellTateModuleLevel E Qbar)

instance finite_ellTate : Module.Finite ℤ_[2] (ellTate E Qbar) :=
  TauCeti.TateModule.finite_of_natCard (natCard_ellTateModuleLevel E Qbar)

/-- `T₂E` has rank `2` over `ℤ₂`. -/
theorem finrank_ellTate : Module.finrank ℤ_[2] (ellTate E Qbar) = 2 :=
  TauCeti.TateModule.finrank_eq_of_natCard (natCard_ellTateModuleLevel E Qbar)

end Elliptic

/-! ### The Galois representation -/

/-- The `ℤ₂`-linear automorphism of `T₂E` induced by `σ`, with inverse induced by `σ⁻¹`. -/
def ellTateAut (σ : Gal(Qbar/ℚ)) : ellTate E Qbar ≃ₗ[ℤ_[2]] ellTate E Qbar :=
  LinearEquiv.ofLinearMap (TauCeti.TateModule.mapLinearMap (ellPointMap E Qbar σ))
    (TauCeti.TateModule.mapLinearMap (ellPointMap E Qbar σ⁻¹))
    (LinearMap.ext fun t => TauCeti.TateModule.ext fun n => Subtype.ext <| by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, TauCeti.TateModule.mapLinearMap_apply,
        TauCeti.TateModule.proj_map, TauCeti.TateModule.levelMap_apply, ellPointMap_apply,
        smul_inv_smul])
    (LinearMap.ext fun t => TauCeti.TateModule.ext fun n => Subtype.ext <| by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, TauCeti.TateModule.mapLinearMap_apply,
        TauCeti.TateModule.proj_map, TauCeti.TateModule.levelMap_apply, ellPointMap_apply,
        inv_smul_smul])

theorem ellTateAut_apply (σ : Gal(Qbar/ℚ)) (t : ellTate E Qbar) :
    ellTateAut E Qbar σ t = TauCeti.TateModule.map (ellPointMap E Qbar σ) t := by
  rw [ellTateAut, LinearEquiv.coe_ofLinearMap, TauCeti.TateModule.mapLinearMap_apply]

theorem coe_proj_ellTateAut (σ : Gal(Qbar/ℚ)) (t : ellTate E Qbar) (n : ℕ) :
    (TauCeti.TateModule.proj n (ellTateAut E Qbar σ t) : ellPoints E Qbar) =
      σ • (TauCeti.TateModule.proj n t : ellPoints E Qbar) := by
  rw [ellTateAut_apply, TauCeti.TateModule.proj_map, TauCeti.TateModule.levelMap_apply,
    ellPointMap_apply]

/-- The `2`-adic Galois representation `ρ : Gal(ℚ̄/ℚ) →* Aut_{ℤ₂}(T₂E)`,
`ρ(σ) = T₂(σ)`. -/
def ellTateRep : Gal(Qbar/ℚ) →* (ellTate E Qbar ≃ₗ[ℤ_[2]] ellTate E Qbar) where
  toFun := ellTateAut E Qbar
  map_one' := LinearEquiv.ext fun t => TauCeti.TateModule.ext fun n => Subtype.ext <| by
    rw [coe_proj_ellTateAut, one_smul, LinearEquiv.coe_one, id_eq]
  map_mul' σ τ := LinearEquiv.ext fun t => TauCeti.TateModule.ext fun n => Subtype.ext <| by
    change (TauCeti.TateModule.proj n (ellTateAut E Qbar (σ * τ) t) : ellPoints E Qbar) =
      (TauCeti.TateModule.proj n (ellTateAut E Qbar σ (ellTateAut E Qbar τ t)) : ellPoints E Qbar)
    rw [coe_proj_ellTateAut, coe_proj_ellTateAut, coe_proj_ellTateAut, mul_smul]

theorem ellTateRep_apply (σ : Gal(Qbar/ℚ)) (t : ellTate E Qbar) :
    ellTateRep E Qbar σ t = TauCeti.TateModule.mapLinearMap (ellPointMap E Qbar σ) t :=
  (ellTateAut_apply E Qbar σ t).trans (TauCeti.TateModule.mapLinearMap_apply _ _).symm

/-- On the level-`n` component, `ρ(σ)` is the action of `σ` on `E(ℚ̄)`. -/
theorem coe_proj_ellTateRep (σ : Gal(Qbar/ℚ)) (t : ellTate E Qbar) (n : ℕ) :
    (TauCeti.TateModule.proj n (ellTateRep E Qbar σ t) : ellPoints E Qbar) =
      σ • (TauCeti.TateModule.proj n t : ellPoints E Qbar) :=
  coe_proj_ellTateAut E Qbar σ t n

/-- **Compatibility with the projections.** The level-`n` action of `ρ(σ)` is the action of `σ`
on `E[2^n]`. -/
theorem ellTateProj_ellTateRep (σ : Gal(Qbar/ℚ)) (t : ellTate E Qbar) (n : ℕ) :
    ellTateProj E Qbar n (ellTateRep E Qbar σ t) = σ • ellTateProj E Qbar n t :=
  Subtype.ext (coe_proj_ellTateRep E Qbar σ t n)

/-- **Continuity.** The action `(σ, t) ↦ ρ(σ) t` of `Gal(ℚ̄/ℚ)` on `T₂E` is jointly continuous. -/
theorem continuous_ellTateRep [IsAlgClosure ℚ Qbar] :
    Continuous fun q : Gal(Qbar/ℚ) × ellTate E Qbar => ellTateRep E Qbar q.1 q.2 := by
  refine (TauCeti.TateModule.continuous_map_apply (p := 2) (A := ellPoints E Qbar)
    (f := ellPointMap E Qbar) fun n P => ?_).congr fun q => ?_
  · simpa only [ellPointMap_apply] using isLocallyConstant_smul_ellPoints E Qbar (P : ellPoints E Qbar)
  · rw [ellTateRep_apply, TauCeti.TateModule.mapLinearMap_apply]

/-! ### The `2^n`-torsion field and ramification -/

/-- The coordinates of a point of `E(ℚ̄)`: `{x, y}` for the affine point `(x, y)`, and `∅` for the
point at infinity. -/
def ellPointCoords : ellPoints E Qbar → Set Qbar
  | .zero => ∅
  | .some x y _ => {x, y}

omit [DecidableEq Qbar] in
theorem finite_ellPointCoords (P : ellPoints E Qbar) : (ellPointCoords E Qbar P).Finite := by
  rcases P with _ | ⟨x, y, h⟩
  · exact Set.finite_empty
  · exact (Set.finite_singleton y).insert x

/-- `σ` maps the coordinates of `P` to the coordinates of `σ • P`. -/
theorem mem_ellPointCoords_smul (σ : Gal(Qbar/ℚ)) {P : ellPoints E Qbar}
    {z : Qbar} (hz : z ∈ ellPointCoords E Qbar P) : σ z ∈ ellPointCoords E Qbar (σ • P) := by
  rcases P with _ | ⟨x, y, h⟩
  · exact absurd hz (Set.notMem_empty z)
  · obtain ⟨h', hσP⟩ := ell_smul_some E Qbar σ h
    rw [hσP]
    rcases hz with rfl | rfl
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ rfl

/-- If `σ` fixes the coordinates of `P`, then `σ` fixes `P`. -/
theorem ell_smul_eq_self_of_forall_coords {σ : Gal(Qbar/ℚ)} {P : ellPoints E Qbar}
    (h : ∀ z ∈ ellPointCoords E Qbar P, σ z = z) : σ • P = P := by
  rcases P with _ | ⟨x, y, hP⟩
  · exact ell_smul_zero_point E Qbar σ
  · obtain ⟨h', hσP⟩ := ell_smul_some E Qbar σ hP
    rw [hσP, WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨h x (Set.mem_insert _ _), h y (Set.mem_insert_of_mem _ rfl)⟩

/-- The `2^n`-torsion field `ℚ(E[2^n])`: the subfield of `ℚ̄` generated by the coordinates of all
points of `E[2^n]`. -/
def ellTorsionField (n : ℕ) : IntermediateField ℚ Qbar :=
  IntermediateField.adjoin ℚ (⋃ P : ellTorsion E Qbar n, ellPointCoords E Qbar P)

theorem mem_ellTorsionField {n : ℕ} (P : ellTorsion E Qbar n) {z : Qbar}
    (hz : z ∈ ellPointCoords E Qbar P) : z ∈ ellTorsionField E Qbar n :=
  IntermediateField.subset_adjoin ℚ _ (Set.mem_iUnion.2 ⟨P, hz⟩)

/-- `ℚ(E[2^n])` is a finite extension of `ℚ`: it is generated by finitely many algebraic
elements. -/
instance finiteDimensional_ellTorsionField [IsAlgClosure ℚ Qbar] [E.IsElliptic] (n : ℕ) :
    FiniteDimensional ℚ (ellTorsionField E Qbar n) := by
  have : Finite ↑(⋃ P : ellTorsion E Qbar n, ellPointCoords E Qbar P) :=
    (Set.finite_iUnion fun P : ellTorsion E Qbar n => finite_ellPointCoords E Qbar P).to_subtype
  exact IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z

/-- `ℚ(E[2^n])` is a normal extension of `ℚ`: its set of generators is stable under
`Gal(ℚ̄/ℚ)`. -/
instance normal_ellTorsionField [IsAlgClosure ℚ Qbar] (n : ℕ) : Normal ℚ (ellTorsionField E Qbar n) := by
  refine (IntermediateField.normal_iff_forall_map_le' (F := ℚ) (L := Qbar)
    (K := ellTorsionField E Qbar n)).2 fun σ => ?_
  rw [ellTorsionField, IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨P, hP⟩ := Set.mem_iUnion.1 hz
  exact mem_ellTorsionField E Qbar (σ • P) (mem_ellPointCoords_smul E Qbar σ hP)

/-- An element of `Gal(ℚ̄/ℚ)` fixing `ℚ(E[2^n])` pointwise acts trivially on `E[2^n]`. -/
theorem ell_smul_eq_self_of_forall_mem {n : ℕ} {σ : Gal(Qbar/ℚ)}
    (hσ : ∀ z ∈ ellTorsionField E Qbar n, σ z = z) (P : ellTorsion E Qbar n) : σ • P = P :=
  Subtype.ext <| (coe_smul_ellTorsion E Qbar n σ P).trans <|
    ell_smul_eq_self_of_forall_coords E Qbar fun z hz => hσ z (mem_ellTorsionField E Qbar P hz)

/-- If `ℚ(E[2^n])` is contained in the fixed field of a subgroup `H` of `Gal(ℚ̄/ℚ)`, then `H` acts
trivially on `E[2^n]`. (No closedness of `H` is needed.) -/
theorem ell_smul_eq_self_of_le_fixedField {n : ℕ} {H : Subgroup Gal(Qbar/ℚ)}
    (hH : ellTorsionField E Qbar n ≤ IntermediateField.fixedField H) {σ : Gal(Qbar/ℚ)}
    (hσ : σ ∈ H) (P : ellTorsion E Qbar n) : σ • P = P :=
  ell_smul_eq_self_of_forall_mem E Qbar (fun z hz =>
    ((IntermediateField.mem_fixingSubgroup_iff _ σ).1
      ((IntermediateField.le_iff_le H _).1 hH hσ)) z hz) P

/-- Two elements of `Gal(ℚ̄/ℚ)` agreeing on `ℚ(E[2^n])` act in the same way on `E[2^n]`. -/
theorem ell_smul_eq_smul_of_forall_mem {n : ℕ} {σ τ : Gal(Qbar/ℚ)}
    (h : ∀ z ∈ ellTorsionField E Qbar n, σ z = τ z) (P : ellTorsion E Qbar n) : σ • P = τ • P := by
  have h' : (τ⁻¹ * σ) • P = P := ell_smul_eq_self_of_forall_mem E Qbar (fun z hz => by
    rw [AlgEquiv.mul_apply, h z hz, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]) P
  rwa [mul_smul, inv_smul_eq_iff] at h'

/-- The action on `E[2^n]` factors through `Gal(ℚ(E[2^n])/ℚ)`: elements with the same restriction
to `ℚ(E[2^n])` act in the same way. -/
theorem ell_smul_eq_smul_of_restrictNormalHom_eq [IsAlgClosure ℚ Qbar] {n : ℕ} {σ τ : Gal(Qbar/ℚ)}
    (h : AlgEquiv.restrictNormalHom (ellTorsionField E Qbar n) σ =
      AlgEquiv.restrictNormalHom (ellTorsionField E Qbar n) τ) (P : ellTorsion E Qbar n) :
    σ • P = τ • P := by
  refine ell_smul_eq_smul_of_forall_mem E Qbar (fun z hz => ?_) P
  have key (χ : Gal(Qbar/ℚ)) : χ z = algebraMap (ellTorsionField E Qbar n)
      Qbar (AlgEquiv.restrictNormalHom (ellTorsionField E Qbar n) χ ⟨z, hz⟩) :=
    (AlgEquiv.restrictNormal_commutes χ (ellTorsionField E Qbar n) ⟨z, hz⟩).symm
  rw [key σ, key τ, h]

omit [DecidableEq Qbar] in
variable {Qbar} in
/-- A finite extension `L` of `ℚ` inside `ℚ̄` is unramified outside the finite set `S` of
primes if every prime `p ∉ S` is unramified in the ring of integers of `L`: every prime of
`𝓞 L` lying over `p` has ramification index `1`. (The residue fields are finite, so their
extensions are separable and no further condition is needed.) -/
def ellUnramifiedOutsideField (L : IntermediateField ℚ Qbar) [FiniteDimensional ℚ L]
    (S : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∉ S → ∀ P : Ideal (NumberField.RingOfIntegers L), P.IsPrime →
    P.LiesOver (Ideal.span {(p : ℤ)}) → Ideal.ramificationIdx P ℤ = 1

/-- Néron–Ogg–Shafarevich consequence: Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed.,
Prop. VIII.1.5(b) / Thm. VII.7.1 — to be read. -/
def EllUnramifiedOutside [IsAlgClosure ℚ Qbar] [E.IsElliptic] (S : Finset ℕ) : Prop :=
  ∀ n, ellUnramifiedOutsideField (ellTorsionField E Qbar n) S


/-! ### `2`-adic openness -/

/-- The orbit map `σ ↦ σ • P` of a point of `E[2^n]` is locally constant on `Gal(ℚ̄/ℚ)`. -/
theorem isLocallyConstant_smul_ellTorsion [IsAlgClosure ℚ Qbar] (n : ℕ) (P : ellTorsion E Qbar n) :
    IsLocallyConstant fun σ : Gal(Qbar/ℚ) => σ • P :=
  IsLocallyConstant.desc _ Subtype.val (isLocallyConstant_smul_ellPoints E Qbar (P : ellPoints E Qbar))
    Subtype.val_injective

/-- **`2`-adic openness.** For every `n` and `x ∈ T₂E`, the set of `σ` with
`ρ(σ) x - x ∈ 2^n T₂E` is open. It is the stabilizer of the level-`n` component of `x`, because
the kernel of the projection to `E[2^n]` is `2^n T₂E`. -/
theorem ellTateRep_twoAdicOpen [IsAlgClosure ℚ Qbar] (n : ℕ) (x : ellTate E Qbar) :
    IsOpen {σ : Gal(Qbar/ℚ) | ellTateRep E Qbar σ x - x ∈
      (nsmulAddMonoidHom (α := ellTate E Qbar) (2 ^ n)).range} := by
  convert isOpen_stabilizer_ellPoints E Qbar (TauCeti.TateModule.proj n x : ellPoints E Qbar)
    using 1
  ext σ
  rw [Set.mem_ofPred_eq, SetLike.mem_coe, MulAction.mem_stabilizer_iff, AddMonoidHom.mem_range,
    ← coe_proj_ellTateRep, ← Subtype.ext_iff, ← sub_eq_zero, ← map_sub,
    TauCeti.TateModule.proj_eq_zero_iff]
  simp only [nsmulAddMonoidHom_apply]
  exact ⟨fun ⟨y, hy⟩ => ⟨y, hy.symm⟩, fun ⟨y, hy⟩ => ⟨y, hy.symm⟩⟩

/-! ### The case `ℚ̄ = AlgebraicClosure ℚ` -/

/-- The representation for `ℚ̄ = AlgebraicClosure ℚ`. -/
abbrev ellTateRepAlgebraicClosure :
    Gal(AlgebraicClosure ℚ/ℚ) →* (ellTate E (AlgebraicClosure ℚ) ≃ₗ[ℤ_[2]] ellTate E (AlgebraicClosure ℚ)) :=
  ellTateRep E (AlgebraicClosure ℚ)

theorem finrank_ellTate_algebraicClosure [E.IsElliptic] :
    Module.finrank ℤ_[2] (ellTate E (AlgebraicClosure ℚ)) = 2 :=
  finrank_ellTate E (AlgebraicClosure ℚ)

theorem continuous_ellTateRepAlgebraicClosure :
    Continuous fun q : Gal(AlgebraicClosure ℚ/ℚ) × ellTate E (AlgebraicClosure ℚ) =>
      ellTateRepAlgebraicClosure E q.1 q.2 :=
  continuous_ellTateRep E (AlgebraicClosure ℚ)

/-! ### Restriction from `Gal(Ω/F)` to `Gal(ℚ̄/ℚ)` -/

section Restriction

variable (F : Type*) [Field F] [CharZero F] (Ω : Type*) [Field Ω] [CharZero Ω] [Algebra F Ω]

/-- Forgetting `F`-linearity, `Gal(Ω/F) → Gal(Ω/ℚ)`, is continuous for the Krull topologies:
the fixing subgroup of a finite extension `K` of `ℚ` in `Ω` contains the image of the fixing
subgroup of the finite extension of `F` generated by a `ℚ`-basis of `K`. -/
theorem ell_continuous_restrictScalarsHom :
    Continuous (AlgEquiv.restrictScalarsHom ℚ : (Ω ≃ₐ[F] Ω) →* (Ω ≃ₐ[ℚ] Ω)) := by
  refine continuous_of_continuousAt_one _ (continuousAt_def.mpr fun N hN => ?_)
  rw [map_one, krullTopology_mem_nhds_one_iff] at hN
  obtain ⟨K, hK, hKN⟩ := hN
  let b := Module.finBasis ℚ K
  let L : IntermediateField F Ω := IntermediateField.adjoin F (Set.range fun i => (b i : Ω))
  have hL : FiniteDimensional F L := IntermediateField.finiteDimensional_adjoin fun z hz => by
    obtain ⟨i, rfl⟩ := hz
    exact (IntermediateField.isIntegral_iff.1 (Algebra.IsIntegral.isIntegral (b i))).tower_top
  rw [krullTopology_mem_nhds_one_iff]
  refine ⟨L, hL, fun σ hσ => hKN ?_⟩
  have hb (i : Fin (Module.finrank ℚ K)) : σ (b i : Ω) = b i :=
    (L.mem_fixingSubgroup_iff σ).1 hσ _ (IntermediateField.subset_adjoin F _ ⟨i, rfl⟩)
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have hsum := congrArg (fun y : K => (y : Ω)) (b.sum_repr ⟨x, hx⟩)
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hsum
  rw [AlgEquiv.restrictScalarsHom_apply, AlgEquiv.restrictScalars_apply]
  calc σ x = σ (∑ i, (b.repr ⟨x, hx⟩ i) • (b i : Ω)) := by rw [hsum]
    _ = ∑ i, (b.repr ⟨x, hx⟩ i) • (b i : Ω) := by simp only [map_sum, map_rat_smul, hb]
    _ = x := hsum

variable [IsAlgClosed Ω]

/-- Restriction `Gal(Ω/F) →* Gal(ℚ̄/ℚ)`, where `ℚ̄ = algebraicClosure ℚ Ω` is the algebraic closure
of `ℚ` in `Ω`: forget `F`-linearity, then restrict to the normal subextension `ℚ̄`. -/
def galRestrictQbar : (Ω ≃ₐ[F] Ω) →* Gal(algebraicClosure ℚ Ω/ℚ) :=
  haveI := IsAlgClosure.normal ℚ (algebraicClosure ℚ Ω)
  (AlgEquiv.restrictNormalHom (algebraicClosure ℚ Ω)).comp (AlgEquiv.restrictScalarsHom ℚ)

/-- Restriction to `ℚ̄` agrees with `σ` on `ℚ̄`. -/
theorem coe_galRestrictQbar_apply (σ : Ω ≃ₐ[F] Ω) (z : algebraicClosure ℚ Ω) :
    ((galRestrictQbar F Ω σ z : algebraicClosure ℚ Ω) : Ω) = σ z := by
  have := IsAlgClosure.normal ℚ (algebraicClosure ℚ Ω)
  exact AlgEquiv.restrictNormal_commutes (σ.restrictScalars ℚ) (algebraicClosure ℚ Ω) z

/-- **Continuity of restriction.** `galRestrictQbar` is continuous for the Krull topologies. -/
theorem continuous_galRestrictQbar : Continuous (galRestrictQbar F Ω) := by
  have := IsAlgClosure.normal ℚ (algebraicClosure ℚ Ω)
  exact (InfiniteGalois.restrictNormalHom_continuous (algebraicClosure ℚ Ω)).comp
    (ell_continuous_restrictScalarsHom F Ω)

variable [DecidableEq Ω]

/-- The action of `Gal(Ω/F)` on `T₂E`, with `ℚ̄ = algebraicClosure ℚ Ω`, through restriction. -/
def ellTateRepRestrict :
    (Ω ≃ₐ[F] Ω) →* (ellTate E (algebraicClosure ℚ Ω) ≃ₗ[ℤ_[2]] ellTate E (algebraicClosure ℚ Ω)) :=
  (ellTateRep E (algebraicClosure ℚ Ω)).comp (galRestrictQbar F Ω)

theorem ellTateRepRestrict_apply (σ : Ω ≃ₐ[F] Ω) (t : ellTate E (algebraicClosure ℚ Ω)) :
    ellTateRepRestrict E F Ω σ t = ellTateRep E (algebraicClosure ℚ Ω) (galRestrictQbar F Ω σ) t :=
  rfl

/-- **Continuity.** `Gal(Ω/F)` acts jointly continuously on `T₂E`. -/
theorem continuous_ellTateRepRestrict :
    Continuous fun q : (Ω ≃ₐ[F] Ω) × ellTate E (algebraicClosure ℚ Ω) =>
      ellTateRepRestrict E F Ω q.1 q.2 :=
  ((continuous_ellTateRep E (algebraicClosure ℚ Ω)).comp
    ((continuous_galRestrictQbar F Ω).prodMap continuous_id)).congr fun q =>
      (ellTateRepRestrict_apply E F Ω q.1 q.2).symm

/-- The level-`n` action of `σ ∈ Gal(Ω/F)` on `T₂E` is the action of its restriction on
`E[2^n]`. -/
theorem ellTateProj_ellTateRepRestrict (σ : Ω ≃ₐ[F] Ω) (t : ellTate E (algebraicClosure ℚ Ω))
    (n : ℕ) :
    ellTateProj E (algebraicClosure ℚ Ω) n (ellTateRepRestrict E F Ω σ t) =
      galRestrictQbar F Ω σ • ellTateProj E (algebraicClosure ℚ Ω) n t := by
  rw [ellTateRepRestrict_apply]
  exact ellTateProj_ellTateRep E (algebraicClosure ℚ Ω) (galRestrictQbar F Ω σ) t n

/-- `Gal(Ω/F)` acts on `E[2^n]` through restriction with locally constant orbit maps. -/
theorem isLocallyConstant_galRestrictQbar_smul_ellTorsion (n : ℕ)
    (P : ellTorsion E (algebraicClosure ℚ Ω) n) :
    IsLocallyConstant fun σ : Ω ≃ₐ[F] Ω => galRestrictQbar F Ω σ • P :=
  (isLocallyConstant_smul_ellTorsion E (algebraicClosure ℚ Ω) n P).comp_continuous
    (continuous_galRestrictQbar F Ω)

/-- **`2`-adic openness, pulled back along restriction.** -/
theorem ellTateRepRestrict_twoAdicOpen (n : ℕ) (x : ellTate E (algebraicClosure ℚ Ω)) :
    IsOpen {σ : Ω ≃ₐ[F] Ω | ellTateRep E (algebraicClosure ℚ Ω) (galRestrictQbar F Ω σ) x - x ∈
      (nsmulAddMonoidHom (α := ellTate E (algebraicClosure ℚ Ω)) (2 ^ n)).range} :=
  (ellTateRep_twoAdicOpen E (algebraicClosure ℚ Ω) n x).preimage (continuous_galRestrictQbar F Ω)

end Restriction

end

end ZInQ.Manuscript.RC.Even
