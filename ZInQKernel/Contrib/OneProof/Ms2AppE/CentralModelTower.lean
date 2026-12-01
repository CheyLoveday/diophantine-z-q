import ZInQKernel.Contrib.OneProof.Ms2AppE.WedgeGenuine
import ZInQKernel.Contrib.OneProof.MsAppEPerfect.FamilyPerfect
import ZInQKernel.Contrib.OneProof.Ms2AppE.CentralModelLimit

/-!
# The central positive tower over `ℤ/2^{n+1}` and its perfection

Manuscript App. E, proof of Proposition `ex:app-even-scalar` (tex 7386–7426), at the central level
`n = 2` of the constituent tower (tex 7614–7658: `C_h⁺`, the positive complex of
`T = T₂(E) ⊗ χ_h`, is the `k = 0` part of `primTower`). Since `Γ_2` is trivial
(`AppEK1/CentralIdentification.lean`), the coefficients `ℤ[Γ_2](χ_x κ⁻¹) ⊗ E[2^i]` collapse to
`E(ℚ_S)[2^i] ≅ (ℤ/2^i)²` (`centralCollapse`, `tphi`), and the group-ring models over
`(ℤ/2^i)[Γ_2]` are models over `ℤ/2^i`. This file builds the tower of the perfection theorem
directly over the local rings `ℤ/2^{n+1}`:

* `centralModule n` — the `ℤ/2^{n+1}`-module structure on `M_{0,n+1}` (killed by `2^{n+1}`);
* `centralLinEquiv n : M_{0,n+1} ≃ₗ (ℤ/2^{n+1})²` (collapse, then `E[2^{n+1}] ≅ (ℤ/2^{n+1})²`),
  so the terms are free, hence flat, and finite;
* `centralPosTower` — **the central `PosTower`**: rings `ℤ/2^{n+1}`, modules `M_{0,n+1}`,
  transitions the precision maps (surjective, kernel `2^{n+1} M_{0,n+2}`);
* `centralPosTower_perfect` — **its perfection** (`posTower_perfect`, from the printed leaf
  `MilneADT_I_4_10_rat`): compatible minimal finite free models over the `ℤ/2^{n+1}`, ranks in
  `[0, 3]`, exactly compatible comparison quasi-isomorphisms.

This settles items (1) and (2) of the gap `CentralPosModelExists` at the centre (the constituent
tower at level `k = 0`, collapsed to scalar coefficients). The hypothesis `HasFullTwoTorsion` is
the tree's class `E[2^∞] ⊆ E(ℚ_S)` used for the family tower (`famTower_towerHyp`).

Kinds: definitions and PROVED (from the printed leaf and the class `HasFullTwoTorsion`).
-/

noncomputable section

namespace ZInQ.Manuscript.Ms2AppE.CentralModel

open NumberField IsDedekindDomain ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
  ZInQ.Manuscript.RC.AppEK1 ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.Even
  ZInQ.Manuscript.AppEK1 ZInQ.Contrib.MsAppEPerfect

variable (E : WeierstrassCurve ℚ) {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)
  (x : Fin fam.b → ZMod 2)

/-- The central coefficients `M_{0,i} = ℤ[Γ_2](χ_x κ⁻¹) ⊗ E[2^i]`. -/
abbrev CM (i : ℕ) : Type := (primTower E fam hN x).M 0 i

theorem two_pow_nsmul_CM (i : ℕ) (m : CM E fam hN x i) : (2 ^ i : ℕ) • m = 0 := by
  have := ZInQ.Manuscript.MsAppELengths.two_pow_smul_CM E fam hN x i m
  rw [← natCast_zsmul]
  exact_mod_cast this

/-- The `ℤ/2^{n+1}`-module structure of `M_{0,n+1}`. -/
abbrev centralModule (n : ℕ) : Module (ZMod (2 ^ (n + 1))) (CM E fam hN x (n + 1)) :=
  AddCommGroup.zmodModule (two_pow_nsmul_CM E fam hN x (n + 1))

attribute [local instance] centralModule

theorem intCast_smul_CM (n : ℕ) (k : ℤ) (m : CM E fam hN x (n + 1)) :
    ((k : ZMod (2 ^ (n + 1))) • m) = k • m :=
  Int.cast_smul_eq_zsmul _ k m

theorem smulComm_CM (n : ℕ) :
    SMulCommClass (GKS ℚ (familyPlaces fam)) (ZMod (2 ^ (n + 1))) (CM E fam hN x (n + 1)) :=
  ⟨fun g c m => by
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective c
    rw [intCast_smul_CM, intCast_smul_CM, smul_comm]⟩

attribute [local instance] smulComm_CM

/-- The collapse `M_{0,i} ≅ E(ℚ_S)[2^i]` (`centralCollapse`). -/
abbrev coll (i : ℕ) : CM E fam hN x i ≃+ Lev ℚ (familyPlaces fam) E i :=
  centralCollapse E fam hN x i

variable [HasFullTwoTorsion ℚ (familyPlaces fam) E]

/-- `E[2^i] ≅ (ℤ/2^i)²` (the tree's `tphi`). -/
def levEquiv (i : ℕ) : Lev ℚ (familyPlaces fam) E i ≃+ (Fin 2 → ZMod (2 ^ i)) :=
  (AddEquiv.ofBijective (tphi i) (tphi_bijective i)).symm

/-- `M_{0,i} ≅ (ℤ/2^i)²` additively: the collapse of `Γ_2`, then `E[2^i] ≅ (ℤ/2^i)²`. -/
def centralAddEquiv (i : ℕ) : CM E fam hN x i ≃+ (Fin 2 → ZMod (2 ^ i)) :=
  (coll E fam hN x i).trans (levEquiv E fam i)

/-- **`M_{0,n+1} ≃ (ℤ/2^{n+1})²` over `ℤ/2^{n+1}`.** -/
def centralLinEquiv (n : ℕ) : CM E fam hN x (n + 1) ≃ₗ[ZMod (2 ^ (n + 1))] (Fin 2 → ZMod (2 ^ (n + 1))) :=
  LinearEquiv.ofBijective
    ((centralAddEquiv E fam hN x (n + 1)).toAddMonoidHom.toZModLinearMap (2 ^ (n + 1)))
    (centralAddEquiv E fam hN x (n + 1)).bijective

theorem flat_CM (n : ℕ) : Module.Flat (ZMod (2 ^ (n + 1))) (CM E fam hN x (n + 1)) :=
  Module.Flat.of_linearEquiv (centralLinEquiv E fam hN x n)

theorem finite_CM (i : ℕ) : Finite (CM E fam hN x i) :=
  Finite.of_equiv _ (centralAddEquiv E fam hN x i).symm.toEquiv

attribute [local instance] flat_CM finite_CM

omit [HasFullTwoTorsion ℚ (familyPlaces fam) E] in
theorem nil_zmod (n : ℕ) : IsNilpotent (IsLocalRing.maximalIdeal (ZMod (2 ^ (n + 1)))) := by
  rw [← IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
  exact IsArtinianRing.isNilpotent_jacobson_bot

omit [HasFullTwoTorsion ℚ (familyPlaces fam) E] in
theorem two_pow_zmod (n : ℕ) : (2 : ZMod (2 ^ (n + 1))) ^ (n + 1) = 0 := by
  have : ((2 ^ (n + 1) : ℕ) : ZMod (2 ^ (n + 1))) = 0 := ZMod.natCast_self _
  exact_mod_cast this

/-- The precision map `M_{0,n+2} → M_{0,n+1}`, semilinear along `ℤ/2^{n+2} → ℤ/2^{n+1}`. -/
def centralPrec (n : ℕ) : CM E fam hN x (n + 1 + 1) →ₛₗ[tr n] CM E fam hN x (n + 1) where
  toFun := (primTower E fam hN x).prec 0 (n + 1)
  map_add' := map_add _
  map_smul' c m := by
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective c
    rw [map_intCast]
    change (primTower E fam hN x).prec 0 (n + 1) (((k : ZMod (2 ^ (n + 1 + 1)))) • m) =
      ((k : ZMod (2 ^ (n + 1)))) • (primTower E fam hN x).prec 0 (n + 1) m
    rw [intCast_smul_CM, Int.cast_smul_eq_zsmul, map_zsmul]

omit [HasFullTwoTorsion ℚ (familyPlaces fam) E] in
theorem centralCollapse_prec (i : ℕ) (m : CM E fam hN x (i + 1)) :
    coll E fam hN x i ((primTower E fam hN x).prec 0 i m) =
      transLev ℚ (familyPlaces fam) E i (coll E fam hN x (i + 1) m) :=
  centralCollapse_precMap E fam hN x i m

theorem centralPrec_surjective (n : ℕ) : Function.Surjective (centralPrec E fam hN x n) := by
  intro m
  obtain ⟨P, hP⟩ := transLev_surjective (S := familyPlaces fam) (E := E) (n + 1)
    (coll E fam hN x (n + 1) m)
  refine ⟨(coll E fam hN x (n + 1 + 1)).symm P, ?_⟩
  apply (coll E fam hN x (n + 1)).injective
  change coll E fam hN x (n + 1) ((primTower E fam hN x).prec 0 (n + 1) _) = _
  rw [centralCollapse_prec, AddEquiv.apply_symm_apply, hP]

omit [HasFullTwoTorsion ℚ (familyPlaces fam) E] in
theorem two_pow_mem_ker_tr (n : ℕ) : ((2 ^ (n + 1) : ℕ) : ZMod (2 ^ (n + 1 + 1))) ∈ RingHom.ker (tr n) := by
  rw [RingHom.mem_ker, map_natCast]
  exact ZMod.natCast_self _

theorem centralPrec_ker (n : ℕ) (m : CM E fam hN x (n + 1 + 1)) (hm : centralPrec E fam hN x n m = 0) :
    m ∈ (RingHom.ker (tr n)) • (⊤ : Submodule (ZMod (2 ^ (n + 1 + 1))) (CM E fam hN x (n + 1 + 1))) := by
  obtain ⟨c, hc⟩ := (tphi_bijective (S := familyPlaces fam) (E := E) (n + 1 + 1)).2
    (coll E fam hN x (n + 1 + 1) m)
  have h0 : tphi (S := familyPlaces fam) (E := E) (n + 1)
      (fun j => ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (n + 1))) (ZMod (2 ^ (n + 1))) (c j)) = 0 := by
    rw [← transLev_tphi, hc, ← centralCollapse_prec]
    change coll E fam hN x (n + 1) (centralPrec E fam hN x n m) = 0
    rw [hm, map_zero]
  have h1 : (fun j => ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (n + 1))) (ZMod (2 ^ (n + 1))) (c j)) = 0 :=
    (tphi_bijective (S := familyPlaces fam) (E := E) (n + 1)).1 (h0.trans (map_zero _).symm)
  have h2 : ∀ j, ∃ t : ℕ, (c j).val = 2 ^ (n + 1) * t := fun j => by
    have hj := congrFun h1 j
    rw [Pi.zero_apply, ZMod.castHom_apply, ZMod.cast_eq_val,
      ZMod.natCast_eq_zero_iff] at hj
    obtain ⟨t, ht⟩ := hj
    exact ⟨t, ht⟩
  choose t ht using h2
  let d : Fin 2 → ZMod (2 ^ (n + 1 + 1)) := fun j => (t j : ZMod (2 ^ (n + 1 + 1)))
  have hcd : c = (2 ^ (n + 1) : ℕ) • d := funext fun j => by
    rw [Pi.smul_apply, nsmul_eq_mul, ← ZMod.natCast_zmod_val (c j), ht j]
    push_cast
    rfl
  let m' := (coll E fam hN x (n + 1 + 1)).symm (tphi (n + 1 + 1) d)
  have hm' : m = (2 ^ (n + 1) : ℕ) • m' := by
    apply (coll E fam hN x (n + 1 + 1)).injective
    rw [← hc, hcd, map_nsmul, map_nsmul, AddEquiv.apply_symm_apply]
  rw [hm', ← Nat.cast_smul_eq_nsmul (ZMod (2 ^ (n + 1 + 1)))]
  exact Submodule.smul_mem_smul (two_pow_mem_ker_tr n) Submodule.mem_top

/-- **The central positive tower** over the local rings `ℤ/2^{n+1}`: the constituent
coefficients at level `k = 0`, precision `n + 1`, with the precision maps as transitions. -/
def centralPosTower : PosTower (familyPlaces fam) where
  A n := ZMod (2 ^ (n + 1))
  nil := nil_zmod
  two n := ⟨n + 1, two_pow_zmod n⟩
  ρ := tr
  ρ_surj := tr_surjective
  M n := CM E fam hN x (n + 1)
  mod n := centralModule E fam hN x n
  comm n := smulComm_CM E fam hN x n
  flat n := flat_CM E fam hN x n
  fin n := finite_CM E fam hN x (n + 1)
  π := centralPrec E fam hN x
  π_smul n g m := (primTower E fam hN x).prec_smul 0 (n + 1) g m
  π_surj := centralPrec_surjective E fam hN x
  π_ker := centralPrec_ker E fam hN x

/-- **Perfection of the central positive complex over the `ℤ/2^{n+1}`** (tex 7386–7426), from
the printed leaf `MilneADT_I_4_10_rat` (Tate's theorems for `G_{ℚ,S}`). PROVED. -/
theorem centralPosTower_perfect [E.IsElliptic] (hT : MilneADT_I_4_10_rat) :
    PosTowerPerfect (centralPosTower E fam hN x) :=
  posTower_perfect hT (familyPlaces_finite fam) (two_mem_familyPlaces fam hN) _

end ZInQ.Manuscript.Ms2AppE.CentralModel
