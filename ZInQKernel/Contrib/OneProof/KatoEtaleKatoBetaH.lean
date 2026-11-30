import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarV2Native
import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlCoeffLocal
import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarKummerCompletion
import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarSquareClass
import ZInQKernel.Contrib.OneProof.Tate22H1
import ZInQKernel.Contrib.PAdicHodge.ContH1

/-! # The local limit at `2` as continuous `H¹` of the Tate module

For an elliptic curve `E / ℚ`, the limit `lim_n H¹(G₂, E[2ⁿ](ℚ̄₂))` of the local system `sysΩ2 E` is identified with
the continuous `H¹` of `T₂(E) = T2E E` over `G_{ℚ₂} = GK 2 ⊥`:

* `katoBHπ E n : T₂(E) → E[2ⁿ](ℚ̄₂)`, the reduction `ellTateProj` followed by the base change of points along
  `ℚ̄ = algebraicClosure ℚ ℚ̄₂ ⊆ ℚ̄₂`; it is `G₂`-equivariant, compatible with multiplication by `2`, surjective
  (the base change is injective on `2ⁿ`-torsion and both sides have `4ⁿ` points), with kernel `2ⁿ T₂(E)`;
* Tate (2.2) (`tate22H1Free`) for these levels, the explicit `H¹` of `sysΩ2H1`, and the passage from `G₂` to
  `GK 2 ⊥` on cocycles give **`katoBetaH E hfin : (sysΩ2 E hfin).L ≃ₗ[ℤ₂] H1Z (T2E E)`**;
* `katoBetaH_natural`: for a continuous equivariant `ψ : T₂(E) → T₂(E')` and maps `fₙ : E[2ⁿ] → E'[2ⁿ]` of discrete
  modules with `πₙ' ∘ ψ = fₙ ∘ πₙ`, the comparison carries the map of limits induced by the `fₙ` to `H1Z.map ψ`.

The module topology of `T₂(E)` is a hypothesis (`[IsModuleTopology ℤ_[2] (T2Carrier E)]`). -/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open CategoryTheory Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre ZInQ.Contrib.TopDegreeDescent
  ZInQ.Contrib.GaloisPT ZInQ.Contrib.PAdicHodge ZInQ.Contrib.G9.PkgI4 ZInQ.Contrib.Tate22 TauCeti.ContCohomology
  IsLocalRing

attribute [local instance] hasExt_gp2 decEqQ2bar FinSys.md

section Levels

variable (E : WeierstrassCurve ℚ)

/-- `G₂` acting on `T₂(E)` through restriction to `ℚ̄` (a definition, used locally). -/
abbrev katoBHAction : DistribMulAction (Gp 2) (T2Carrier E) where
  smul σ t := ellTateRepRestrict E ℚ_[2] (PadicAlgCl 2) σ t
  one_smul t := by
    change ellTateRepRestrict E ℚ_[2] (PadicAlgCl 2) 1 t = t
    rw [map_one]
    rfl
  mul_smul σ τ t := by
    change ellTateRepRestrict E ℚ_[2] (PadicAlgCl 2) (σ * τ) t =
      ellTateRepRestrict E ℚ_[2] (PadicAlgCl 2) σ (ellTateRepRestrict E ℚ_[2] (PadicAlgCl 2) τ t)
    rw [map_mul]
    rfl
  smul_zero σ := map_zero (ellTateRepRestrict E ℚ_[2] (PadicAlgCl 2) σ)
  smul_add σ := map_add (ellTateRepRestrict E ℚ_[2] (PadicAlgCl 2) σ)

attribute [local instance] katoBHAction

theorem katoBH_smul (σ : Gp 2) (t : T2Carrier E) : σ • t = ellTateRepRestrict E ℚ_[2] (PadicAlgCl 2) σ t := rfl

theorem katoBH_continuousSMul : ContinuousSMul (Gp 2) (T2Carrier E) :=
  ⟨continuous_ellTateRepRestrict E ℚ_[2] (PadicAlgCl 2)⟩

attribute [local instance] katoBH_continuousSMul

/-- The inclusion `ℚ̄ = algebraicClosure ℚ ℚ̄₂ → ℚ̄₂`. -/
abbrev katoBHj : algebraicClosure ℚ (PadicAlgCl 2) →+* Ωp 2 := (algebraicClosure ℚ (PadicAlgCl 2)).val.toRingHom

/-- `T₂(E) → E[2ⁿ](ℚ̄₂)`: the reduction to level `n`, then base change to `ℚ̄₂`. -/
def katoBHπFun (n : ℕ) (t : T2Carrier E) : DiscMod.tauV (torsMod E (MonoidHom.id (Gp 2)) isOpenStab2 n) :=
  (⟨ptBaseChange E (katoBHj) (ellTateProj E (algebraicClosure ℚ (PadicAlgCl 2)) n t : ellPoints E _),
    ptBaseChange_mem_ellTorsion E (katoBHj) n (ellTateProj E (algebraicClosure ℚ (PadicAlgCl 2)) n t)⟩ :
      ellTorsion E (Ωp 2) n)

theorem katoBHπFun_coe (n : ℕ) (t : T2Carrier E) :
    ((show ellTorsion E (Ωp 2) n from katoBHπFun E n t) : ellPoints E (Ωp 2)) =
      ptBaseChange E (katoBHj) (ellTateProj E (algebraicClosure ℚ (PadicAlgCl 2)) n t : ellPoints E _) :=
  rfl

theorem katoBHj_galRestrict (σ : Gp 2) (x : algebraicClosure ℚ (PadicAlgCl 2)) :
    katoBHj (galRestrictQbar ℚ_[2] (PadicAlgCl 2) σ x) = σ.toRingEquiv.toRingHom.toRatAlgHom (katoBHj x) :=
  AlgEquiv.restrictNormalHom_apply _ _ x

/-- **`πₙ` is `G₂`-equivariant.** -/
theorem katoBHπFun_smul (n : ℕ) (σ : Gp 2) (t : T2Carrier E) :
    katoBHπFun E n (σ • t) = σ • katoBHπFun E n t := by
  apply Subtype.ext
  change ptBaseChange E (katoBHj)
      (ellTateProj E (algebraicClosure ℚ (PadicAlgCl 2)) n (ellTateRepRestrict E ℚ_[2] (PadicAlgCl 2) σ t) :
        ellPoints E _) =
    galPt E σ (ptBaseChange E (katoBHj) (ellTateProj E (algebraicClosure ℚ (PadicAlgCl 2)) n t : ellPoints E _))
  rw [ellTateProj_ellTateRepRestrict, coe_smul_ellTorsion]
  exact ptBaseChange_map E (katoBHj) (galRestrictQbar ℚ_[2] (PadicAlgCl 2) σ).toAlgHom
    σ.toRingEquiv.toRingHom.toRatAlgHom (katoBHj_galRestrict σ) _

/-- **`πₙ : T₂(E) → E[2ⁿ](ℚ̄₂)`** as a map of `G₂`-modules. -/
def katoBHπ (n : ℕ) : T2Carrier E →+[Gp 2] DiscMod.tauV (torsMod E (MonoidHom.id (Gp 2)) isOpenStab2 n) where
  toFun := katoBHπFun E n
  map_zero' := Subtype.ext (by
    change ptBaseChange E (katoBHj) (ellTateProj E (algebraicClosure ℚ (PadicAlgCl 2)) n 0 : ellPoints E _) = 0
    rw [map_zero, ZeroMemClass.coe_zero, map_zero])
  map_add' t t' := Subtype.ext (by
    change ptBaseChange E (katoBHj) (ellTateProj E (algebraicClosure ℚ (PadicAlgCl 2)) n (t + t') : ellPoints E _) =
      ptBaseChange E (katoBHj) (ellTateProj E (algebraicClosure ℚ (PadicAlgCl 2)) n t : ellPoints E _) +
        ptBaseChange E (katoBHj) (ellTateProj E (algebraicClosure ℚ (PadicAlgCl 2)) n t' : ellPoints E _)
    rw [map_add, AddMemClass.coe_add, map_add])
  map_smul' σ t := katoBHπFun_smul E n σ t

theorem katoBHπ_apply (n : ℕ) (t : T2Carrier E) : katoBHπ E n t = katoBHπFun E n t := rfl

/-- **Compatibility with multiplication by `2`.** -/
theorem katoBHπ_trans (n : ℕ) (t : T2Carrier E) :
    DiscMod.tauMap (torsU E (MonoidHom.id (Gp 2)) isOpenStab2 n) (katoBHπ E (n + 1) t) = katoBHπ E n t := by
  apply Subtype.ext
  change (2 : ℤ) • ptBaseChange E (katoBHj)
      (ellTateProj E (algebraicClosure ℚ (PadicAlgCl 2)) (n + 1) t : ellPoints E _) =
    ptBaseChange E (katoBHj) (ellTateProj E (algebraicClosure ℚ (PadicAlgCl 2)) n t : ellPoints E _)
  rw [coe_ellTateProj_eq_two_zsmul E _ n t, map_zsmul]

section Elliptic

variable [E.IsElliptic]

/-- Base change of `2ⁿ`-torsion points from `ℚ̄` to `ℚ̄₂`. -/
def katoBHbc (n : ℕ) (P : ellTorsion E (algebraicClosure ℚ (PadicAlgCl 2)) n) : ellTorsion E (Ωp 2) n :=
  ⟨ptBaseChange E (katoBHj) (P : ellPoints E _), ptBaseChange_mem_ellTorsion E (katoBHj) n P⟩

omit [E.IsElliptic] in
theorem katoBHbc_injective (n : ℕ) : Function.Injective (katoBHbc E n) := fun _ _ h =>
  Subtype.ext (ptBaseChange_injective E (katoBHj) (congrArg Subtype.val h))

/-- **`E[2ⁿ](ℚ̄) ≃ E[2ⁿ](ℚ̄₂)`**: the base change is injective and both sides have `4ⁿ` points. -/
theorem katoBHbc_bijective (n : ℕ) : Function.Bijective (katoBHbc E n) := by
  have : Finite (ellTorsion E (Ωp 2) n) :=
    Nat.finite_of_card_ne_zero (by rw [natCard_ellTorsion_of_isAlgClosed E n]; positivity)
  refine (katoBHbc_injective E n).bijective_of_nat_card_le ?_
  rw [natCard_ellTorsion_of_isAlgClosed E n, natCard_ellTorsion E _ n]

theorem katoBHπ_surjective (n : ℕ) : Function.Surjective (katoBHπ E n) := by
  intro y
  obtain ⟨P, hP⟩ := (katoBHbc_bijective E n).2 (show ellTorsion E (Ωp 2) n from y)
  obtain ⟨t, rfl⟩ := ellTateProj_surjective E (algebraicClosure ℚ (PadicAlgCl 2)) n P
  exact ⟨t, hP⟩

omit [E.IsElliptic] in
theorem katoBHπ_ker (n : ℕ) (t : T2Carrier E) :
    katoBHπ E n t = 0 ↔ t ∈ (maximalIdeal ℤ_[2] ^ n • ⊤ : Submodule ℤ_[2] (T2Carrier E)) := by
  rw [tate22_mem_smul_top_iff_two_pow]
  have h0 : katoBHπ E n t = 0 ↔ ellTateProj E (algebraicClosure ℚ (PadicAlgCl 2)) n t = 0 := by
    constructor
    · intro h
      apply katoBHbc_injective E n
      refine (congrArg (fun y => (show ellTorsion E (Ωp 2) n from y)) h).trans ?_
      exact Subtype.ext (map_zero (ptBaseChange E (katoBHj))).symm
    · intro h
      apply Subtype.ext
      change ptBaseChange E (katoBHj) (ellTateProj E (algebraicClosure ℚ (PadicAlgCl 2)) n t : ellPoints E _) = 0
      rw [h, ZeroMemClass.coe_zero, map_zero]
  rw [h0, ← AddMonoidHom.mem_ker, ker_ellTateProj_eq_two_pow_smul_top, Submodule.mem_toAddSubgroup,
    Submodule.mem_smul_pointwise_iff_exists]
  simp only [Submodule.mem_top, true_and]

theorem katoBHlevel_finite (n : ℕ) : Finite (DiscMod.tauV (torsMod E (MonoidHom.id (Gp 2)) isOpenStab2 n)) :=
  Nat.finite_of_card_ne_zero (show Nat.card (ellTorsion E (Ωp 2) n) ≠ 0 by
    rw [natCard_ellTorsion_of_isAlgClosed E n]; positivity)

end Elliptic

end Levels

section Transport

variable (E : WeierstrassCurve ℚ)

attribute [local instance] katoBHAction katoBH_continuousSMul

/-- `G₂ = Gal(ℚ̄₂/ℚ₂) → GK 2 ⊥`: every element fixes `ℚ₂`. -/
def katoBHtoGK : Gp 2 →* GK 2 ⊥ where
  toFun σ := ⟨σ, by
    rw [show GK 2 ⊥ = ⊤ from IntermediateField.fixingSubgroup_bot]
    exact Subgroup.mem_top _⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem katoBHtoGK_continuous : Continuous katoBHtoGK := continuous_id.subtype_mk _

/-- Explicit cocycles of `G₂` with values in `T₂(E)` as interface cocycles of `GK 2 ⊥`. -/
def katoBHZ1 : TauCeti.ContCohomology.Z1 (Gp 2) (T2Carrier E) ≃+ Z1R (T2E E) where
  toFun c := ⟨fun g => (c : Gp 2 → T2Carrier E) (g : GQp 2),
    (mem_Z1_iff.1 c.2).1.comp continuous_subtype_val, fun g h => by
      have h1 := (mem_Z1_iff.1 c.2).2 (g : GQp 2) (h : GQp 2)
      change (c : Gp 2 → T2Carrier E) ((g : GQp 2) * (h : GQp 2)) = _
      rw [h1, add_comm]
      rfl⟩
  invFun c := ⟨fun σ => show T2Carrier E from (c : GK 2 ⊥ → T2E E) (katoBHtoGK σ), mem_Z1_iff.2
    ⟨c.2.1.comp katoBHtoGK_continuous, fun σ τ => by
      have h1 := c.2.2 (katoBHtoGK σ) (katoBHtoGK τ)
      change (c : GK 2 ⊥ → T2E E) (katoBHtoGK σ * katoBHtoGK τ) = _
      rw [h1, add_comm]
      rfl⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem katoBHZ1_B1 :
    ((TauCeti.ContCohomology.B1 (Gp 2) (T2Carrier E)).addSubgroupOf
      (TauCeti.ContCohomology.Z1 (Gp 2) (T2Carrier E))).map (katoBHZ1 E).toAddMonoidHom =
      (B1R (T2E E)).toAddSubgroup := by
  ext c
  rw [AddSubgroup.mem_map, Submodule.mem_toAddSubgroup]
  constructor
  · rintro ⟨c', hc', rfl⟩
    rw [AddSubgroup.mem_addSubgroupOf] at hc'
    obtain ⟨m, hm⟩ := AddMonoidHom.mem_range.1 hc'
    exact ⟨m, fun g => (congrFun hm (g : GQp 2)).symm⟩
  · rintro ⟨v, hv⟩
    refine ⟨(katoBHZ1 E).symm c, ?_, (katoBHZ1 E).apply_symm_apply c⟩
    rw [AddSubgroup.mem_addSubgroupOf]
    exact AddMonoidHom.mem_range.2 ⟨show T2Carrier E from v, funext fun σ => (hv (katoBHtoGK σ)).symm⟩

/-- **The explicit `H¹(G₂, T₂(E))` is the interface's `H1Z (T2E E)`.** -/
def katoBHTransport : TauCeti.ContCohomology.H1 (Gp 2) (T2Carrier E) ≃+ H1Z (T2E E) :=
  QuotientAddGroup.congr _ (B1R (T2E E)).toAddSubgroup (katoBHZ1 E) (katoBHZ1_B1 E)

theorem katoBHTransport_symm_mk (c : Z1R (T2E E)) :
    (katoBHTransport E).symm (Submodule.Quotient.mk c : H1Z (T2E E)) =
      (((katoBHZ1 E).symm c : TauCeti.ContCohomology.Z1 (Gp 2) (T2Carrier E)) :
        TauCeti.ContCohomology.H1 (Gp 2) (T2Carrier E)) :=
  rfl

end Transport

section Beta

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] [IsModuleTopology ℤ_[2] (T2Carrier E)]
  (hfin : ∀ n, Finite (Ext.{0} (trivialZDisc (Gp 2)) (torsMod E (MonoidHom.id (Gp 2)) isOpenStab2 n) 1))

attribute [local instance] katoBHAction katoBH_continuousSMul

omit [IsModuleTopology ℤ_[2] (T2Carrier E)] in
theorem katoBH_free : Module.Free ℤ_[2] (T2Carrier E) := free_ellTate E _

omit [IsModuleTopology ℤ_[2] (T2Carrier E)] in
theorem katoBH_finite : Module.Finite ℤ_[2] (T2Carrier E) := finite_ellTate E _

attribute [local instance] katoBH_free katoBH_finite

/-- Tate (2.2) for the levels `πₙ`, with its own target. -/
def katoBHTate0 :=
  tate22H1Free (t := fun n => DiscMod.tauMap (torsU E (MonoidHom.id (Gp 2)) isOpenStab2 n)) (π := katoBHπ E)
    (katoBHπ_trans E) (katoBHπ_surjective E) (katoBHπ_ker E) (katoBHlevel_finite E)

omit [E.IsElliptic] [IsModuleTopology ℤ_[2] (T2Carrier E)] in
/-- The limit in Tate (2.2) is the limit of `sysΩ2H1` (same levels, same transitions). -/
def katoBHCast : invLim (fun k => TauCeti.ContCohomology.H1 (Gp 2)
      (DiscMod.tauV (torsMod E (MonoidHom.id (Gp 2)) isOpenStab2 k)))
      (tate22Trans (fun k => DiscMod.tauV (torsMod E (MonoidHom.id (Gp 2)) isOpenStab2 k)) fun n =>
        DiscMod.tauMap (torsU E (MonoidHom.id (Gp 2)) isOpenStab2 n)) ≃+ (sysΩ2H1 E hfin).L where
  toFun x := ⟨x.1, fun n => x.2 n⟩
  invFun y := ⟨y.1, fun n => y.2 n⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- **Tate (2.2)**: `H¹(G₂, T₂(E)) ≃+ lim_n H¹(G₂, E[2ⁿ](ℚ̄₂))`, the limit of `sysΩ2H1`. -/
def katoBHTate : TauCeti.ContCohomology.H1 (Gp 2) (T2Carrier E) ≃+ (sysΩ2H1 E hfin).L :=
  (katoBHTate0 E).trans (katoBHCast E hfin)

theorem katoBHTate_apply (c : TauCeti.ContCohomology.H1 (Gp 2) (T2Carrier E)) (n : ℕ) :
    (katoBHTate E hfin c).1 n =
      explicitCoeff1 (Gp 2) (T2Carrier E) (katoBHπ E n) (tate22_continuous_of_free (katoBHπ_ker E) n) c :=
  rfl

/-- The comparison as an additive equivalence. -/
def katoBetaHAdd : (sysΩ2 E hfin).L ≃+ H1Z (T2E E) :=
  (sysΩ2H1Equiv E hfin).trans ((katoBHTate E hfin).symm.trans (katoBHTransport E))

/-- The `n`-th component of a class of `H1Z (T2E E)` in `H¹(G₂, E[2ⁿ](ℚ̄₂))`. -/
def katoBHred (n : ℕ) : H1Z (T2E E) →+ (sysΩ2H1 E hfin).X n where
  toFun z := (katoBHTate E hfin ((katoBHTransport E).symm z)).1 n
  map_zero' := by rw [map_zero, map_zero]; rfl
  map_add' z z' := by rw [map_add, map_add]; rfl

theorem katoBHred_injective {z z' : H1Z (T2E E)} (h : ∀ n, katoBHred E hfin n z = katoBHred E hfin n z') :
    z = z' :=
  (katoBHTransport E).symm.injective ((katoBHTate E hfin).injective (Subtype.ext (funext h)))

theorem katoBHred_beta (y : (sysΩ2 E hfin).L) (n : ℕ) :
    katoBHred E hfin n (katoBetaHAdd E hfin y) = (sysΩ2H1Equiv E hfin y).1 n := by
  change (katoBHTate E hfin ((katoBHTransport E).symm ((katoBHTransport E)
    ((katoBHTate E hfin).symm (sysΩ2H1Equiv E hfin y))))).1 n = _
  rw [AddEquiv.symm_apply_apply, AddEquiv.apply_symm_apply]

omit [E.IsElliptic] [IsModuleTopology ℤ_[2] (T2Carrier E)] in
theorem katoBHπ_smul (n : ℕ) (a : ℤ_[2]) (t : T2Carrier E) :
    katoBHπ E n (a • t) = (PadicInt.toZModPow (p := 2) n a).val • katoBHπ E n t := by
  rw [← map_nsmul, ← sub_eq_zero, ← map_sub, katoBHπ_ker, ← Nat.cast_smul_eq_nsmul ℤ_[2], ← sub_smul,
    tate22_mem_smul_top_iff_two_pow]
  have hmem : a - ((PadicInt.toZModPow (p := 2) n a).val : ℤ_[2]) ∈ RingHom.ker (PadicInt.toZModPow (p := 2) n) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hmem
  obtain ⟨d, hd⟩ := hmem
  exact ⟨d • t, by rw [smul_smul, hd, Nat.cast_ofNat]⟩

theorem katoBHred_smul (n : ℕ) (a : ℤ_[2]) (z : H1Z (T2E E)) :
    katoBHred E hfin n (a • z) = a • katoBHred E hfin n z := by
  rw [smul_eq_nsmul_toZModPow ((sysΩ2H1 E hfin).hk n _) a]
  induction z using Submodule.Quotient.induction_on with
  | H c =>
    rw [← Submodule.Quotient.mk_smul]
    change explicitCoeff1 (Gp 2) (T2Carrier E) (katoBHπ E n) (tate22_continuous_of_free (katoBHπ_ker E) n)
        ((katoBHTransport E).symm (Submodule.Quotient.mk (a • c))) =
      (PadicInt.toZModPow (p := 2) n a).val • explicitCoeff1 (Gp 2) (T2Carrier E) (katoBHπ E n)
        (tate22_continuous_of_free (katoBHπ_ker E) n) ((katoBHTransport E).symm (Submodule.Quotient.mk c))
    rw [katoBHTransport_symm_mk, katoBHTransport_symm_mk, explicitCoeff1_mk, explicitCoeff1_mk,
      ← QuotientAddGroup.mk_nsmul]
    congr 1
    refine Subtype.ext (funext fun σ => ?_)
    exact katoBHπ_smul E n a _

/-- **The comparison `β : lim_n H¹(G₂, E[2ⁿ](ℚ̄₂)) ≃ₗ[ℤ₂] H¹_cont(G_{ℚ₂}, T₂(E))`.** -/
def katoBetaH : (sysΩ2 E hfin).L ≃ₗ[ℤ_[2]] H1Z (T2E E) :=
  (katoBetaHAdd E hfin).toLinearEquiv fun a y => katoBHred_injective E hfin fun n => by
    rw [katoBHred_smul, katoBHred_beta, katoBHred_beta]
    exact map_smul_of_two_pow (show (sysΩ2 E hfin).X n →+ (sysΩ2H1 E hfin).X n from
      (ext1Equiv (Gp 2) (torsMod E (MonoidHom.id (Gp 2)) isOpenStab2 n)).toAddMonoidHom)
      ((sysΩ2 E hfin).hk n (y.1 n)) a

theorem katoBetaH_apply (y : (sysΩ2 E hfin).L) : katoBetaH E hfin y = katoBetaHAdd E hfin y := rfl

end Beta

section Natural

variable {E E' : WeierstrassCurve ℚ} [E.IsElliptic] [E'.IsElliptic] [IsModuleTopology ℤ_[2] (T2Carrier E)]
  [IsModuleTopology ℤ_[2] (T2Carrier E')]
  (hfin : ∀ n, Finite (Ext.{0} (trivialZDisc (Gp 2)) (torsMod E (MonoidHom.id (Gp 2)) isOpenStab2 n) 1))
  (hfin' : ∀ n, Finite (Ext.{0} (trivialZDisc (Gp 2)) (torsMod E' (MonoidHom.id (Gp 2)) isOpenStab2 n) 1))
  (f : ∀ n, torsMod E (MonoidHom.id (Gp 2)) isOpenStab2 n ⟶ torsMod E' (MonoidHom.id (Gp 2)) isOpenStab2 n)
  (ψ : T2Carrier E →ₗ[ℤ_[2]] T2Carrier E')
  (hψe : ∀ g t, ψ ((T2E E).ρ g t) = (T2E E').ρ g (ψ t)) (hψc : Continuous ψ)
  (hπ : ∀ n t, katoBHπ E' n (ψ t) = DiscMod.tauMap (f n) (katoBHπ E n t))

attribute [local instance] katoBHAction katoBH_continuousSMul katoBH_free katoBH_finite

include hπ in
theorem katoBHred_map (z : H1Z (T2E E)) (n : ℕ) :
    katoBHred E' hfin' n (H1Z.map (T := T2E E) (T' := T2E E') ψ hψe hψc z) =
      DiscMod.H1Map (f n) (katoBHred E hfin n z) := by
  induction z using Submodule.Quotient.induction_on with
  | H c =>
    change explicitCoeff1 (Gp 2) (T2Carrier E') (katoBHπ E' n) (tate22_continuous_of_free (katoBHπ_ker E') n)
        ((katoBHTransport E').symm (Submodule.Quotient.mk _)) =
      explicitCoeff1 (Gp 2) _ (DiscMod.tauMap (f n)) continuous_of_discreteTopology
        (explicitCoeff1 (Gp 2) (T2Carrier E) (katoBHπ E n) (tate22_continuous_of_free (katoBHπ_ker E) n)
          ((katoBHTransport E).symm (Submodule.Quotient.mk c)))
    rw [katoBHTransport_symm_mk, katoBHTransport_symm_mk, explicitCoeff1_mk, explicitCoeff1_mk, explicitCoeff1_mk]
    congr 1
    exact Subtype.ext (funext fun σ => hπ n _)

include hπ in
/-- **Naturality of `β`**: for maps `fₙ : E[2ⁿ] → E'[2ⁿ]` of discrete modules inducing `φ` on the limits, and a
continuous equivariant `ψ : T₂(E) → T₂(E')` with `πₙ' ∘ ψ = fₙ ∘ πₙ`, `β' ∘ φ = H1Z.map ψ ∘ β`. -/
theorem katoBetaH_natural (φ : FinSys.Hom (sysΩ2 E hfin) (sysΩ2 E' hfin'))
    (hφ : ∀ n x, φ.f n x = extMap (trivialZDisc (Gp 2)) 1 (f n) x) (y : (sysΩ2 E hfin).L) :
    katoBetaH E' hfin' (φ.lim y) =
      H1Z.map (T := T2E E) (T' := T2E E') ψ hψe hψc (katoBetaH E hfin y) :=
  katoBHred_injective E' hfin' fun n => by
    rw [katoBetaH_apply, katoBetaH_apply, katoBHred_map hfin hfin' f ψ hψe hψc hπ, katoBHred_beta,
      katoBHred_beta]
    change ext1Equiv (Gp 2) _ (φ.f n (y.1 n)) = DiscMod.H1Map (f n) (ext1Equiv (Gp 2) _ (y.1 n))
    exact (congrArg (ext1Equiv (Gp 2) _) (hφ n (y.1 n))).trans (ext1Equiv_extMap (f n) (y.1 n))

end Natural

end ZInQ.Manuscript.RC.Even.ExpStar
