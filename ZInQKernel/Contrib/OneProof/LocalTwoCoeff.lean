import ZInQKernel.Contrib.OneProof.RC.Even.EllipticTateLevels
import ZInQKernel.Contrib.OneProof.RC.Even.CycCharacter
import ZInQKernel.Contrib.OneProof.TopDegreeDescentFinite

/-! # The coefficient tower `A_n = T/2ⁿ(χ)` over `ℚ₂`

Setting: `Ω₂ = AlgebraicClosure ℚ_[2]`, `G₂ = Gal(Ω₂/ℚ₂)` (Krull topology), `Qb₂` the algebraic
closure of `ℚ` in `Ω₂`, and `res₂ : G₂ →* Gal(Qb₂/ℚ)` the restriction (`galRestrictQbar`).
For `E : WeierstrassCurve ℚ` and a character `χ : Gal(Qb₂/ℚ) →* ℤˣ` with open kernel:

* `ellGalTors E n σ`: the action of `σ ∈ Gal(Qb₂/ℚ)` on `E[2ⁿ](Qb₂)`, as an additive map;
* `twistAct E χ n`: the `χ`-twisted action of `G₂`, `σ • P = χ(res σ) · (res σ)(P)`;
* **`coeffA E χ hχ n : DiscMod G₂`**: `E[2ⁿ]` with the twisted action, i.e. `T₂E(χ)/2ⁿ`
  restricted to `G₂` (`T/2ⁿ ≅ E[2ⁿ]` is `ellTateLevelEquiv`); `coeffA_isFinTwo`;
* `coeffU E n := coeffA E 1 _ n`: the untwisted `E[2ⁿ]`;
* `coeffTrans E χ hχ n : coeffA (n+1) ⟶ coeffA n`, multiplication by `2`.
-/

open CategoryTheory WeierstrassCurve ZInQ.Manuscript.RC.Even ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.HochschildSerre ZInQ.Contrib.TopDegreeDescent

noncomputable section

namespace ZInQ.Contrib.LocalTwoDescent

/-- `Ω₂ = ℚ̄₂`. -/
abbrev Ω₂ : Type := AlgebraicClosure ℚ_[2]

/-- `G₂ = Gal(ℚ̄₂/ℚ₂)`. -/
abbrev G₂ : Type := Ω₂ ≃ₐ[ℚ_[2]] Ω₂

/-- The algebraic closure of `ℚ` in `Ω₂`. -/
abbrev Qb₂ : Type := algebraicClosure ℚ Ω₂

/-- Decidable equality on `Qb₂` (classical, named). -/
instance qb2DecEq : DecidableEq Qb₂ := Classical.decEq _

/-- Restriction `G₂ →* Gal(Qb₂/ℚ)`. -/
abbrev res₂ : G₂ →* Gal(Qb₂/ℚ) := galRestrictQbar ℚ_[2] Ω₂

lemma continuous_res₂ : Continuous res₂ := continuous_galRestrictQbar ℚ_[2] Ω₂

variable (E : WeierstrassCurve ℚ)

lemma ellPointMap_mem_torsion (n : ℕ) (σ : Gal(Qb₂/ℚ)) (P : ellTorsion E Qb₂ n) :
    ellPointMap E Qb₂ σ (P : ellPoints E Qb₂) ∈ ellTorsion E Qb₂ n := by
  rw [Submodule.mem_torsionBy_iff, ← map_zsmul, (Submodule.mem_torsionBy_iff _ _).mp P.2,
    map_zero]

/-- The Galois action on `E[2ⁿ](Qb₂)` as an additive map. -/
def ellGalTors (n : ℕ) (σ : Gal(Qb₂/ℚ)) : ellTorsion E Qb₂ n →+ ellTorsion E Qb₂ n where
  toFun P := ⟨ellPointMap E Qb₂ σ (P : ellPoints E Qb₂), ellPointMap_mem_torsion E n σ P⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' P Q := Subtype.ext (map_add (ellPointMap E Qb₂ σ) (P : ellPoints E Qb₂) Q)

lemma coe_ellGalTors (n : ℕ) (σ : Gal(Qb₂/ℚ)) (P : ellTorsion E Qb₂ n) :
    (ellGalTors E n σ P : ellPoints E Qb₂) = σ • (P : ellPoints E Qb₂) := rfl

lemma ellGalTors_one (n : ℕ) (P : ellTorsion E Qb₂ n) : ellGalTors E n 1 P = P :=
  Subtype.ext (by
    change (1 : Gal(Qb₂/ℚ)) • (P : ellPoints E Qb₂) = _
    exact one_smul _ _)

lemma ellGalTors_mul (n : ℕ) (σ τ : Gal(Qb₂/ℚ)) (P : ellTorsion E Qb₂ n) :
    ellGalTors E n (σ * τ) P = ellGalTors E n σ (ellGalTors E n τ P) :=
  Subtype.ext (by
    change (σ * τ) • (P : ellPoints E Qb₂) = σ • (τ • (P : ellPoints E Qb₂))
    exact mul_smul σ τ (P : ellPoints E Qb₂))

variable (χ : Gal(Qb₂/ℚ) →* ℤˣ)

/-- The `χ`-twisted action of `σ ∈ G₂` on `E[2ⁿ]`: `P ↦ χ(res σ) · (res σ)(P)`. -/
def twistAct (n : ℕ) (σ : G₂) : ellTorsion E Qb₂ n →+ ellTorsion E Qb₂ n :=
  ((χ (res₂ σ) : ℤˣ) : ℤ) • ellGalTors E n (res₂ σ)

lemma twistAct_apply (n : ℕ) (σ : G₂) (P : ellTorsion E Qb₂ n) :
    twistAct E χ n σ P = ((χ (res₂ σ) : ℤˣ) : ℤ) • ellGalTors E n (res₂ σ) P := rfl

lemma twistAct_one (n : ℕ) (P : ellTorsion E Qb₂ n) : twistAct E χ n 1 P = P := by
  rw [twistAct_apply, map_one, map_one, Units.val_one, one_smul, ellGalTors_one]

lemma twistAct_mul (n : ℕ) (σ τ : G₂) (P : ellTorsion E Qb₂ n) :
    twistAct E χ n (σ * τ) P = twistAct E χ n σ (twistAct E χ n τ P) := by
  simp only [twistAct_apply, map_mul, Units.val_mul, map_zsmul, ellGalTors_mul, mul_smul]
  exact smul_comm _ _ _

lemma twistAct_one' (n : ℕ) : twistAct E χ n 1 = AddMonoidHom.id _ :=
  AddMonoidHom.ext (twistAct_one E χ n)

lemma twistAct_mul' (n : ℕ) (σ τ : G₂) :
    twistAct E χ n (σ * τ) = (twistAct E χ n σ).comp (twistAct E χ n τ) :=
  AddMonoidHom.ext (twistAct_mul E χ n σ τ)

/-- The twisted `G₂`-module structure on `E[2ⁿ]`. -/
def twistAction (n : ℕ) : Action AddCommGrpCat.{0} G₂ where
  V := AddCommGrpCat.of (ellTorsion E Qb₂ n)
  ρ :=
    { toFun := fun σ => End.of (AddCommGrpCat.ofHom (twistAct E χ n σ))
      map_one' := by
        rw [twistAct_one']
        rfl
      map_mul' := fun σ τ => by
        rw [twistAct_mul']
        rfl }

lemma twistAction_ρ_apply (n : ℕ) (σ : G₂) (P : ellTorsion E Qb₂ n) :
    ((twistAction E χ n).ρ σ).asHom.hom P = twistAct E χ n σ P := rfl

variable (hχ : IsOpen (χ.ker : Set Gal(Qb₂/ℚ)))

include hχ in
lemma twistAction_isDiscrete (n : ℕ) : IsDiscreteAction G₂ (twistAction E χ n) := by
  intro (P : ellTorsion E Qb₂ n)
  refine ZInQ.Contrib.DiscreteTensor.isOpen_stab_of_exists (M := twistAction E χ n) P
    ⟨((MulAction.stabilizer Gal(Qb₂/ℚ) (P : ellPoints E Qb₂)) ⊓ χ.ker).comap res₂, ?_, ?_⟩
  · exact ((isOpen_stabilizer_ellPoints E Qb₂ (P : ellPoints E Qb₂)).inter hχ).preimage
      continuous_res₂
  · intro σ hσ
    obtain ⟨h1, h2⟩ := Subgroup.mem_inf.mp (Subgroup.mem_comap.mp hσ)
    rw [twistAction_ρ_apply, twistAct_apply, (MonoidHom.mem_ker).mp h2, Units.val_one, one_smul]
    exact Subtype.ext (MulAction.mem_stabilizer_iff.mp h1)

/-- **`A_n = E[2ⁿ]` with the `χ`-twisted action of `G₂`** (i.e. `T₂E(χ)/2ⁿ`). -/
def coeffA (n : ℕ) : DiscMod G₂ := DiscMod.mk (twistAction E χ n) (twistAction_isDiscrete E χ hχ n)

lemma coeffA_ρ_apply (n : ℕ) (σ : G₂) (P : ellTorsion E Qb₂ n) :
    ((coeffA E χ hχ n).obj.ρ σ).asHom.hom P = twistAct E χ n σ P := rfl

lemma coeffA_isFinTwo [E.IsElliptic] (n : ℕ) : IsFinTwo (coeffA E χ hχ n) := by
  refine ⟨inferInstanceAs (Finite (ellTorsion E Qb₂ n)), n, fun (P : ellTorsion E Qb₂ n) => ?_⟩
  apply Subtype.ext
  change (2 ^ n : ℕ) • (P : ellPoints E Qb₂) = 0
  rw [← natCast_zsmul]
  exact (Submodule.mem_torsionBy_iff _ _).mp P.2

/-- Multiplication by `2`, `A_{n+1} ⟶ A_n`. -/
def coeffTrans (n : ℕ) : coeffA E χ hχ (n + 1) ⟶ coeffA E χ hχ n :=
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom (ellTorsionTransition E Qb₂ n)
      comm := fun σ => by
        ext (P : ellTorsion E Qb₂ (n + 1)) : 2
        apply Subtype.ext
        change (2 : ℤ) • (((χ (res₂ σ) : ℤˣ) : ℤ) • ellGalTors E (n + 1) (res₂ σ) P :
            ellPoints E Qb₂) = ((χ (res₂ σ) : ℤˣ) : ℤ) • (ellGalTors E n (res₂ σ)
            (ellTorsionTransition E Qb₂ n P) : ellPoints E Qb₂)
        rw [coe_ellGalTors, coe_ellGalTors, coe_ellTorsionTransition, smul_comm]
        congr 1
        exact (smul_comm (res₂ σ) (2 : ℤ) (P : ellPoints E Qb₂)).symm }

lemma coeffTrans_apply (n : ℕ) (P : ellTorsion E Qb₂ (n + 1)) :
    ((show ellTorsion E Qb₂ n from (coeffTrans E χ hχ n).hom.hom.hom P) : ellPoints E Qb₂) =
      (2 : ℤ) • (P : ellPoints E Qb₂) :=
  rfl

end ZInQ.Contrib.LocalTwoDescent

namespace ZInQ.Contrib.LocalTwoDescent

open WeierstrassCurve.Affine

variable (E : WeierstrassCurve ℚ)

/-- The inclusion `Qb₂ → Ω₂`. -/
abbrev ιQ : Qb₂ →ₐ[ℚ] Ω₂ := (algebraicClosure ℚ Ω₂).val

lemma ιQ_res (σ : G₂) (z : Qb₂) : ιQ (res₂ σ z) = σ (ιQ z) := coe_galRestrictQbar_apply ℚ_[2] Ω₂ σ z

/-- **Coordinates of fixed points.** For `E` with `a₁ = a₃ = 0` and a character `χ` with
`τ s = χ(τ) s`, if `P = (x, y) ∈ E[2ⁿ]` is fixed by the `χ`-twisted action of `G₂`, then every
`σ ∈ G₂` fixes `x` and `s y` (in `Ω₂`). -/
theorem fixed_coords (ha₁ : E.a₁ = 0) (ha₃ : E.a₃ = 0) (χ : Gal(Qb₂/ℚ) →* ℤˣ) (s : Qb₂)
    (hs : ∀ τ : Gal(Qb₂/ℚ), τ s = ((χ τ : ℤˣ) : ℤ) • s) (n : ℕ) {x y : Qb₂}
    (hxy : (E.baseChange Qb₂).toAffine.Nonsingular x y)
    (hP : (Point.some x y hxy : ellPoints E Qb₂) ∈ ellTorsion E Qb₂ n)
    (hfix : ∀ σ : G₂, twistAct E χ n σ ⟨_, hP⟩ = ⟨_, hP⟩) (σ : G₂) :
    σ (ιQ x) = ιQ x ∧ σ (ιQ s * ιQ y) = ιQ s * ιQ y := by
  have hσ := congrArg Subtype.val (hfix σ)
  rw [twistAct_apply] at hσ
  change ((χ (res₂ σ) : ℤˣ) : ℤ) • ((res₂ σ) • (Point.some x y hxy : ellPoints E Qb₂)) =
    Point.some x y hxy at hσ
  obtain ⟨h', hsome⟩ := ell_smul_some E Qb₂ (res₂ σ) hxy
  rw [hsome] at hσ
  have key : (res₂ σ) x = x ∧ (res₂ σ) y = ((χ (res₂ σ) : ℤˣ) : ℤ) • y := by
    rcases Int.units_eq_one_or (χ (res₂ σ)) with h1 | h1
    · rw [h1, Units.val_one, one_smul, Point.some.injEq] at hσ
      rw [h1, Units.val_one, one_smul]
      exact hσ
    · rw [h1, Units.val_neg, Units.val_one, neg_one_zsmul, Point.neg_some, Point.some.injEq] at hσ
      have hnegY : (E.baseChange Qb₂).toAffine.negY ((res₂ σ) x) ((res₂ σ) y) = -((res₂ σ) y) := by
        simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.baseChange, WeierstrassCurve.map,
          ha₁, ha₃, map_zero, zero_mul, sub_zero]
      rw [hnegY] at hσ
      rw [h1, Units.val_neg, Units.val_one, neg_one_zsmul]
      exact ⟨hσ.1, neg_eq_iff_eq_neg.mp hσ.2⟩
  have hsq : ((χ (res₂ σ) : ℤˣ) : ℤ) * ((χ (res₂ σ) : ℤˣ) : ℤ) = 1 := by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  refine ⟨by rw [← ιQ_res, key.1], ?_⟩
  rw [← map_mul, ← ιQ_res, map_mul, key.2, hs, smul_mul_smul_comm, hsq, one_smul]

/-- Elements of `Ω₂` fixed by `G₂` come from `ℚ_[2]`. -/
theorem exists_of_fixed {w : Ω₂} (hw : ∀ σ : G₂, σ w = w) : ∃ c : ℚ_[2], algebraMap ℚ_[2] Ω₂ c = w :=
  (InfiniteGalois.mem_range_algebraMap_iff_fixed w).mpr hw

end ZInQ.Contrib.LocalTwoDescent

namespace ZInQ.Contrib.LocalTwoDescent

/-- The Galois action on the roots of unity of `Ω₂` (multiplicatively). -/
def muMul (σ : G₂) : CommGroup.torsion Ω₂ˣ →* CommGroup.torsion Ω₂ˣ where
  toFun ζ := ⟨Units.map σ.toRingEquiv.toMonoidHom ζ.1, by
    have hζ := (CommGroup.mem_torsion _).mp ζ.2
    obtain ⟨m, hm, hζm⟩ := (isOfFinOrder_iff_pow_eq_one).mp hζ
    refine (CommGroup.mem_torsion _).mpr ((isOfFinOrder_iff_pow_eq_one).mpr ⟨m, hm, ?_⟩)
    rw [← map_pow, hζm, map_one]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a.1 b.1)

lemma coe_muMul (σ : G₂) (ζ : CommGroup.torsion Ω₂ˣ) :
    (((muMul σ ζ : CommGroup.torsion Ω₂ˣ) : Ω₂ˣ) : Ω₂) = σ ((ζ : Ω₂ˣ) : Ω₂) := rfl

lemma muMul_ext {a b : CommGroup.torsion Ω₂ˣ} (h : ((a : Ω₂ˣ) : Ω₂) = ((b : Ω₂ˣ) : Ω₂)) :
    a = b := Subtype.ext (Units.ext h)

/-- The Galois action on the roots of unity of `Ω₂`, additively. -/
def muMap (σ : G₂) : Additive (CommGroup.torsion Ω₂ˣ) →+ Additive (CommGroup.torsion Ω₂ˣ) :=
  MonoidHom.toAdditive (muMul σ)

/-- The roots of unity of `Ω₂` as a `G₂`-module (written additively). -/
def muAction : Action AddCommGrpCat.{0} G₂ where
  V := AddCommGrpCat.of (Additive (CommGroup.torsion Ω₂ˣ))
  ρ :=
    { toFun := fun σ => End.of (AddCommGrpCat.ofHom (muMap σ))
      map_one' := by
        have : muMap 1 = AddMonoidHom.id _ := AddMonoidHom.ext fun ζ =>
          Additive.toMul.injective (muMul_ext (coe_muMul 1 (Additive.toMul ζ)))
        rw [this]
        rfl
      map_mul' := fun σ τ => by
        have : muMap (σ * τ) = (muMap σ).comp (muMap τ) := AddMonoidHom.ext fun ζ =>
          Additive.toMul.injective (muMul_ext (coe_muMul (σ * τ) (Additive.toMul ζ)))
        rw [this]
        rfl }

lemma muAction_isDiscrete : IsDiscreteAction G₂ muAction := by
  intro (ζ : Additive (CommGroup.torsion Ω₂ˣ))
  have h := stabilizer_isOpen_of_isIntegral (K := ℚ_[2]) (L := Ω₂)
    (((Additive.toMul ζ : CommGroup.torsion Ω₂ˣ) : Ω₂ˣ) : Ω₂)
  convert h using 1
  ext σ
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, MulAction.mem_stabilizer_iff]
  constructor
  · intro hσ
    have := congrArg (fun ξ : Additive (CommGroup.torsion Ω₂ˣ) =>
      (((Additive.toMul ξ : CommGroup.torsion Ω₂ˣ) : Ω₂ˣ) : Ω₂)) hσ
    exact this
  · intro hσ
    exact Additive.toMul.injective (muMul_ext hσ)

/-- **`μ = μ_∞(Ω₂)` as a discrete `G₂`-module** (the coefficient of local duality). -/
def muDisc : DiscMod G₂ := DiscMod.mk muAction muAction_isDiscrete

end ZInQ.Contrib.LocalTwoDescent

namespace ZInQ.Contrib.LocalTwoDescent

variable (E : WeierstrassCurve ℚ)

lemma isOpen_ker_one : IsOpen (((1 : Gal(Qb₂/ℚ) →* ℤˣ).ker : Subgroup Gal(Qb₂/ℚ)) : Set Gal(Qb₂/ℚ)) := by
  rw [MonoidHom.ker_one]
  exact isOpen_univ

/-- The untwisted `E[2ⁿ]` as a discrete `G₂`-module. -/
abbrev coeffU (n : ℕ) : DiscMod G₂ := coeffA E 1 isOpen_ker_one n

/-- **The Weil pairing passes to the twist**: a Weil pairing on the untwisted `E[2ⁿ]` gives one
on `E[2ⁿ](χ)` (alternation is not used). -/
theorem weilPairing_coeffA (χ : Gal(Qb₂/ℚ) →* ℤˣ) (hχ : IsOpen (χ.ker : Set Gal(Qb₂/ℚ)))
    {μ : DiscMod G₂} (n : ℕ) (hW : WeilPairing (coeffU E n) μ) :
    WeilPairing (coeffA E χ hχ n) μ :=
  weilPairing_of_twist (A := coeffA E χ hχ n) (E := coeffU E n) (AddEquiv.refl _)
    (fun g => χ (res₂ g)) (fun g (x : ellTorsion E Qb₂ n) => by
      change twistAct E χ n g x = ((χ (res₂ g) : ℤˣ) : ℤ) • twistAct E 1 n g x
      rw [twistAct_apply, twistAct_apply, MonoidHom.one_apply, Units.val_one, one_smul]) hW

end ZInQ.Contrib.LocalTwoDescent
