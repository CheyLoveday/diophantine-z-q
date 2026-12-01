import ZInQKernel.Contrib.OneProof.RC.CoefModules.Kummer
import ZInQKernel.Contrib.OneProof.RC.Limits.FlatFree
import ZInQKernel.Contrib.OneProof.RC.KummerMaps.Iota
import ZInQKernel.Contrib.RC53Assist.InnerLimitArith.StageFlat

/-!
# The degree-one Kummer term is free over the coefficient ring

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-local-kummer` (tex 3413–3468; the coefficient
extension at tex 3430–3438) and Lemma `ex:limits-inner-limit` (tex 4391–4451; "A flat `A`-module
is free, including in infinite rank", tex 4409–4414).

The extended Kummer condition `kummerConditionIn k ι hι` has `C⁰_cont(G_F, M)` in degree zero and
the submodule `kummerZ' k ι ⊔ B¹` of `C¹_cont(G_F, M)` in degree one. This file proves that the
degree-one term is free, for any coefficient map of the form `t ↦ 1 ⊗ t`, and hence that every
term of the condition is free.

* `Yq H m` (definition): `{R : m R ∈ H} / H`; **`flat_Yq`**, **`free_Yq`** (PROVED): for a divisible
  ambient group `Y` is flat over `ℤ/m` (ideal criterion), free when `ℤ/m` is local.
* `phi ι` (definition): `R ↦ (σ ↦ ι(σ R − R))` on the division points of `B(F)` in `B(F̄)`;
  **`free_kumTerm`** (PROVED): the classes of a `ℤ/m`-basis of `Y`, mapped by `phi`, are a
  `k`-basis of `kummerZ' k ι ⊔ B¹`, under a spanning and a separation hypothesis on `ι`;
  **`free_kummerConditionIn_X`** (PROVED): all terms of the condition are free.
* `coef_span`, `coef_sep` (PROVED): the spanning and separation hypotheses for `ι = 1 ⊗ −` into
  `A ⊗ T`, `k ≃ A`.

Kinds: definitions and PROVED.
-/

noncomputable section


namespace ZInQ.Contrib.OneProof.CommonCoordinateLeaf.KummerFree

section DivisionQuotient

open Module

variable {P : Type} [AddCommGroup P] (H : AddSubgroup P) (m : ℕ)

/-- The division points of a subgroup `H`: `{R : m R ∈ H}` (tex 4410–4412, applied to
`H = B(F)` inside `B(F̄)`). Kind: definition. -/
def divSubgroup : AddSubgroup P := H.comap (nsmulAddMonoidHom m)

/-- Membership in the division points. Kind: PROVED. -/
theorem mem_divSubgroup {R : P} : R ∈ divSubgroup H m ↔ m • R ∈ H := Iff.rfl

/-- `H` consists of division points. Kind: PROVED. -/
theorem le_divSubgroup : H ≤ divSubgroup H m := fun R hR => by
  rw [mem_divSubgroup]
  exact H.nsmul_mem hR m

/-- **The group `Y = {R : m R ∈ H} / H`** (for `H = B(F)`: the division points modulo the
rational points). Kind: definition. -/
abbrev Yq : Type := divSubgroup H m ⧸ H.addSubgroupOf (divSubgroup H m)

/-- `Y` is killed by `m`. Kind: PROVED. -/
theorem nsmul_Yq_eq_zero (y : Yq H m) : m • y = 0 := by
  obtain ⟨R, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
  exact R.2

/-- The `ℤ/m`-module structure of `Y`. Kind: definition. -/
instance Yq.module : Module (ZMod m) (Yq H m) := AddCommGroup.zmodModule (nsmul_Yq_eq_zero H m)

/-- A class of `Y` vanishes iff its representative lies in `H`. Kind: PROVED. -/
theorem mk_eq_zero_iff (R : divSubgroup H m) :
    (QuotientAddGroup.mk R : Yq H m) = 0 ↔ (R : P) ∈ H := by
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]

/-- Scalars of `ℤ/m` act on `Y` through their representatives in `ℕ`. Kind: PROVED. -/
theorem zmod_smul_eq [NeZero m] (r : ZMod m) (y : Yq H m) : r • y = r.val • y := by
  conv_lhs => rw [← ZMod.natCast_zmod_val r]
  exact Nat.cast_smul_eq_nsmul (ZMod m) r.val y

variable {H m}

/-- **The division property of `Y`**: if the ambient group is divisible, `g y = 0` gives
`y = h z` with `g h = 0` (`h = m / gcd(g, m)`). Kind: PROVED. -/
theorem Yq_div [NeZero m] (hdiv : ∀ n : ℕ, n ≠ 0 → ∀ x : P, ∃ y : P, n • y = x)
    (g : ZMod m) (y : Yq H m) (hy : g • y = 0) :
    ∃ (h : ZMod m) (z : Yq H m), g * h = 0 ∧ y = h • z := by
  obtain ⟨R, rfl⟩ := QuotientAddGroup.mk_surjective y
  set a := g.val with ha
  rw [zmod_smul_eq, ← QuotientAddGroup.mk_nsmul, mk_eq_zero_iff] at hy
  set d := Nat.gcd a m with hd
  have hm0 : m ≠ 0 := NeZero.ne m
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hm0)
  have hdm : d ∣ m := Nat.gcd_dvd_right a m
  have hda : d ∣ a := Nat.gcd_dvd_left a m
  obtain ⟨e, he⟩ := hdm
  have he0 : e ≠ 0 := by
    rintro rfl
    exact hm0 (by rw [he, mul_zero])
  -- `d R ∈ H`
  have hdR : d • (R : P) ∈ H := by
    have hb : (d : ℤ) = a * Nat.gcdA a m + m * Nat.gcdB a m := Nat.gcd_eq_gcd_ab a m
    have : d • (R : P) = Nat.gcdA a m • (a • (R : P)) + Nat.gcdB a m • (m • (R : P)) := by
      rw [← natCast_zsmul, hb, add_zsmul, mul_comm (a : ℤ), mul_comm (m : ℤ), mul_zsmul,
        mul_zsmul, natCast_zsmul, natCast_zsmul]
    rw [this]
    exact H.add_mem (H.zsmul_mem hy _) (H.zsmul_mem R.2 _)
  obtain ⟨R', hR'⟩ := hdiv e he0 (R : P)
  have hR'm : R' ∈ divSubgroup H m := by
    rw [mem_divSubgroup, he, mul_comm, mul_nsmul, hR']
    exact hdR
  refine ⟨(e : ZMod m), QuotientAddGroup.mk ⟨R', hR'm⟩, ?_, ?_⟩
  · obtain ⟨c, hc⟩ := hda
    have : (a : ZMod m) = g := by rw [ha, ZMod.natCast_zmod_val]
    rw [← this, ← Nat.cast_mul, hc, mul_assoc, mul_comm c, ← mul_assoc, ← he,
      Nat.cast_mul, ZMod.natCast_self, zero_mul]
  · rw [Nat.cast_smul_eq_nsmul, ← QuotientAddGroup.mk_nsmul]
    congr 1
    exact Subtype.ext hR'.symm

variable (H m) in
/-- Every ideal of `ℤ/m` is principal (the image of an ideal of `ℤ`). Kind: PROVED. -/
theorem zmod_ideal_principal (I : Ideal (ZMod m)) : ∃ g : ZMod m, I = Ideal.span {g} := by
  obtain ⟨d, hd⟩ := (Submodule.IsPrincipal.principal (I.comap (Int.castRingHom (ZMod m))))
  refine ⟨(d : ZMod m), ?_⟩
  rw [← Ideal.map_comap_of_surjective (Int.castRingHom (ZMod m)) (ZMod.ringHom_surjective _) I]
  rw [show I.comap (Int.castRingHom (ZMod m)) = Ideal.span {d} from hd, Ideal.map_span,
    Set.image_singleton]
  rfl

/-- **`Y` is flat over `ℤ/m`** when the ambient group is divisible (tex 4410–4412; the ideal
criterion: every element of `(g) ⊗ Y` is `g ⊗ y`, and `g y = 0` gives `y = h z`, `g h = 0`).
Kind: PROVED. -/
theorem flat_Yq [NeZero m] (hdiv : ∀ n : ℕ, n ≠ 0 → ∀ x : P, ∃ y : P, n • y = x) :
    Module.Flat (ZMod m) (Yq H m) := by
  rw [Module.Flat.iff_rTensor_injective']
  intro I
  obtain ⟨g, hg⟩ := zmod_ideal_principal m I
  have hgI : g ∈ I := hg ▸ Ideal.mem_span_singleton_self g
  set g' : I := ⟨g, hgI⟩
  -- every element of `I ⊗ Y` is `g ⊗ y`
  have hform : ∀ x : TensorProduct (ZMod m) I (Yq H m), ∃ y, x = g' ⊗ₜ y := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul i y =>
      have hi : (i : ZMod m) ∈ Ideal.span {g} := hg ▸ i.2
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 hi
      refine ⟨r • y, ?_⟩
      have : i = r • g' := Subtype.ext (by rw [Submodule.coe_smul, smul_eq_mul, hr])
      rw [this, TensorProduct.smul_tmul]
    | add x x' hx hx' =>
      obtain ⟨y, rfl⟩ := hx
      obtain ⟨y', rfl⟩ := hx'
      exact ⟨y + y', (TensorProduct.tmul_add _ _ _).symm⟩
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker] at hx
  obtain ⟨y, rfl⟩ := hform x
  rw [LinearMap.rTensor_tmul, Submodule.subtype_apply] at hx
  have hx' := congrArg (TensorProduct.lid (ZMod m) (Yq H m)) hx
  rw [TensorProduct.lid_tmul, map_zero] at hx'
  replace hx := hx'
  obtain ⟨h, z, hgh, rfl⟩ := Yq_div hdiv g y hx
  rw [Submodule.mem_bot, ← TensorProduct.smul_tmul]
  have : h • g' = 0 := Subtype.ext (by rw [Submodule.coe_smul, smul_eq_mul, mul_comm, hgh]; rfl)
  rw [this, TensorProduct.zero_tmul]

/-- **`Y` is free over `ℤ/m`** when `ℤ/m` is local (e.g. `m = 2^n`): flat over an Artinian
local ring is free (tex 4409–4412, `flat_module_free`). Kind: PROVED. -/
theorem free_Yq [NeZero m] [IsLocalRing (ZMod m)]
    (hdiv : ∀ n : ℕ, n ≠ 0 → ∀ x : P, ∃ y : P, n • y = x) :
    Module.Free (ZMod m) (Yq H m) := by
  have := flat_Yq (H := H) (m := m) hdiv
  have hnil : IsNilpotent (IsLocalRing.maximalIdeal (ZMod m)) := by
    have h := IsArtinianRing.isNilpotent_jacobson_bot (R := ZMod m)
    rwa [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] at h
  exact ZInQ.Manuscript.RC.Limits.flat_module_free hnil

end DivisionQuotient

section KummerTerm

open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.SelmerComplex WeierstrassCurve

variable {F : Type} [Field F] [CharZero F] [DecidableEq F] {B : WeierstrassCurve F} [B.IsElliptic]
  {m : ℕ} [NeZero m]
  {k : Type} [CommRing k] {M : Type} [AddCommGroup M] [Module k M]
  [DistribMulAction (Field.absoluteGaloisGroup F) M]
  [SMulCommClass (Field.absoluteGaloisGroup F) k M] [TopologicalSpace M] [DiscreteTopology M]
  [ContinuousSMul (Field.absoluteGaloisGroup F) M]

variable (F B m) in
/-- **The division points `{R ∈ B(F̄) : m R ∈ B(F)}`** (tex 3413–3418). Kind: definition. -/
abbrev divSub : AddSubgroup (PtAlg F B) := divSubgroup (basePt F B).range m

omit [CharZero F] [B.IsElliptic] [NeZero m] in
/-- Membership in the division points of `B(F)`. Kind: PROVED. -/
theorem mem_divSub' {R : PtAlg F B} : R ∈ divSub F B m ↔ ∃ P, basePt F B P = m • R := Iff.rfl

/-- **The Kummer difference** `σ R − R ∈ B(F̄)[m]` of a division point (tex 3417–3418).
Kind: definition. -/
def delta (σ : Field.absoluteGaloisGroup F) (R : divSub F B m) : TorsAlg F B m :=
  ⟨σ • (R : PtAlg F B) - R, by
    obtain ⟨P, hP⟩ := R.2
    have hP' : basePt F B P = m • (R : PtAlg F B) := hP
    rw [AddSubgroup.torsionBy.nsmul_iff, nsmul_sub, smul_comm, ← hP', smul_basePt, sub_self]⟩

omit [CharZero F] [B.IsElliptic] [NeZero m] in
/-- The value of the Kummer difference. Kind: PROVED. -/
@[simp] theorem coe_delta (σ : Field.absoluteGaloisGroup F) (R : divSub F B m) :
    (delta σ R : PtAlg F B) = σ • (R : PtAlg F B) - R := rfl

omit [CharZero F] [B.IsElliptic] [NeZero m] in
/-- The Kummer difference is additive. Kind: PROVED. -/
theorem delta_add (σ : Field.absoluteGaloisGroup F) (R R' : divSub F B m) :
    delta σ (R + R') = delta σ R + delta σ R' := by
  apply Subtype.ext
  simp only [coe_delta, AddSubgroup.coe_add, smul_add]
  abel

omit [CharZero F] [B.IsElliptic] [NeZero m] in
/-- The Kummer difference is continuous in `σ`. Kind: PROVED. -/
theorem continuous_delta (R : divSub F B m) :
    Continuous fun σ : Field.absoluteGaloisGroup F => delta σ R :=
  Continuous.subtype_mk ((continuous_id.smul continuous_const).sub continuous_const) _

/-- **The cochain `σ ↦ ι(σ R − R)`** in `C¹_cont(G_F, M)` (tex 3430–3438). Kind: definition. -/
def phiFun (ι : TorsAlg F B m →+ M) (R : divSub F B m) :
    contCochain k (Field.absoluteGaloisGroup F) M 1 :=
  ⟨(fun g => ι (delta (g 0) R) : (Fin 1 → Field.absoluteGaloisGroup F) → M),
    (continuous_of_discreteTopology (f := fun t : TorsAlg F B m => ι t)).comp
      ((continuous_delta R).comp (continuous_apply 0))⟩

omit [ContinuousSMul (Field.absoluteGaloisGroup F) M] [CharZero F] [B.IsElliptic] [NeZero m] in
/-- The value of `phiFun`. Kind: PROVED. -/
theorem phiFun_apply (ι : TorsAlg F B m →+ M) (R : divSub F B m)
    (g : Fin 1 → Field.absoluteGaloisGroup F) :
    cfun (phiFun (k := k) ι R) g = ι (delta (g 0) R) := rfl

/-- **The map `Φ : R ↦ (σ ↦ ι(σ R − R))`**, additive. Kind: definition. -/
def phi (ι : TorsAlg F B m →+ M) :
    divSub F B m →+ contCochain k (Field.absoluteGaloisGroup F) M 1 where
  toFun := phiFun ι
  map_zero' := by
    apply Subtype.ext
    funext g
    change ι (delta (g 0) 0) = 0
    rw [show delta (g 0) (0 : divSub F B m) = 0 from Subtype.ext (by simp), map_zero]
  map_add' R R' := by
    apply Subtype.ext
    funext g
    change ι (delta (g 0) (R + R')) = ι (delta (g 0) R) + ι (delta (g 0) R')
    rw [delta_add, map_add]

omit [ContinuousSMul (Field.absoluteGaloisGroup F) M] [CharZero F] [B.IsElliptic] [NeZero m] in
/-- `Φ` is `phiFun`. Kind: PROVED. -/
theorem phi_apply (ι : TorsAlg F B m →+ M) (R : divSub F B m) :
    phi (k := k) ι R = phiFun ι R := rfl

variable (k M) in
/-- **The degree-one term `kummerZ' k ι ⊔ B¹`** of the extended Kummer condition (tex 3430–3438).
Kind: definition. -/
abbrev kumTerm (ι : TorsAlg F B m →+ M) :
    Submodule k (contCochain k (Field.absoluteGaloisGroup F) M 1) :=
  kummerZ' k ι ⊔ contB1 k (Field.absoluteGaloisGroup F) M

omit [ContinuousSMul (Field.absoluteGaloisGroup F) M] [CharZero F] [B.IsElliptic] [NeZero m] in
/-- `Φ` vanishes on the rational points. Kind: PROVED. -/
theorem phi_eq_zero_of_mem (ι : TorsAlg F B m →+ M) (R : divSub F B m)
    (hR : (R : PtAlg F B) ∈ (basePt F B).range) : phi (k := k) ι R = 0 := by
  obtain ⟨P, hP⟩ := hR
  apply Subtype.ext
  funext g
  change ι (delta (g 0) R) = 0
  rw [show delta (g 0) R = 0 from Subtype.ext (by simp [← hP, smul_basePt]), map_zero]

/-- **`Φ` on `Y`**. Kind: definition. -/
def phibar (ι : TorsAlg F B m →+ M) :
    Yq (basePt F B).range m →+ contCochain k (Field.absoluteGaloisGroup F) M 1 :=
  QuotientAddGroup.lift _ (phi ι)
    (fun R hR => phi_eq_zero_of_mem ι R ((AddSubgroup.mem_addSubgroupOf).1 hR))

omit [ContinuousSMul (Field.absoluteGaloisGroup F) M] [CharZero F] [B.IsElliptic] [NeZero m] in
/-- The value of `Φ` on `Y`. Kind: PROVED. -/
theorem phibar_mk (ι : TorsAlg F B m →+ M) (R : divSub F B m) :
    phibar (k := k) ι (QuotientAddGroup.mk R) = phi ι R := rfl

/-- The chosen division point `divPt P` as an element of the division points. Kind: definition. -/
def divPtD (P : B.toAffine.Point) : divSub F B m :=
  ⟨divPt F B m P, ⟨P, (nsmul_divPt F B m P).symm⟩⟩

/-- An `m`-torsion point as an element of the division points. Kind: definition. -/
def torsD (t : TorsAlg F B m) : divSub F B m :=
  ⟨(t : PtAlg F B), ⟨0, by
    change basePt F B 0 = m • (t : PtAlg F B)
    rw [map_zero, AddSubgroup.torsionBy.nsmul_iff.1 t.2]⟩⟩

omit [ContinuousSMul (Field.absoluteGaloisGroup F) M] in
/-- **The extended Kummer cocycle is `Φ` of the division point**: `κ_P ⊗ 1 = Φ(divPt P)`.
Kind: PROVED. -/
theorem kummerCocycleIn_one_eq (ι : TorsAlg F B m →+ M) (P : B.toAffine.Point) :
    kummerCocycleIn ι (1 : k) P = phi ι (divPtD P) := by
  apply Subtype.ext
  funext g
  change (1 : k) • ι (kummerFun F B m P (g 0)) = ι (delta (g 0) (divPtD P))
  rw [one_smul]
  rfl

omit [CharZero F] [B.IsElliptic] [NeZero m] in
/-- **Coboundaries of `ι(t)` are `Φ(t)`**: `d⁰(ι t) = Φ(t)` for `t ∈ B(F̄)[m]`. Kind: PROVED. -/
theorem contD_const_eq (ι : TorsAlg F B m →+ M)
    (hι : ∀ (σ : Field.absoluteGaloisGroup F) (t : TorsAlg F B m), ι (σ • t) = σ • ι t)
    (t : TorsAlg F B m) :
    contD k (Field.absoluteGaloisGroup F) M 0 (constCochain (ι t)) = phi ι (torsD t) := by
  apply Subtype.ext
  funext g
  refine (cfun_contD_constCochain (k := k) (G := Field.absoluteGaloisGroup F) (M := M)
    (ι t) g).trans ?_
  change g 0 • ι t - ι t = ι (delta (g 0) (torsD t))
  rw [← hι, ← map_sub]
  rfl

omit [CharZero F] [DecidableEq F] [ContinuousSMul (Field.absoluteGaloisGroup F) M] in
/-- The constant cochain is additive (zero). Kind: PROVED. -/
theorem constCochain_zero :
    (constCochain (0 : M) : contCochain k (Field.absoluteGaloisGroup F) M 0) = 0 := by
  apply Subtype.ext
  funext g
  rfl

omit [CharZero F] [DecidableEq F] [ContinuousSMul (Field.absoluteGaloisGroup F) M] in
/-- The constant cochain is additive. Kind: PROVED. -/
theorem constCochain_add (x y : M) :
    (constCochain (x + y) : contCochain k (Field.absoluteGaloisGroup F) M 0) =
      constCochain x + constCochain y := by
  apply Subtype.ext
  funext g
  rfl

omit [CharZero F] [DecidableEq F] [ContinuousSMul (Field.absoluteGaloisGroup F) M] in
/-- The constant cochain is `k`-linear. Kind: PROVED. -/
theorem constCochain_smul (a : k) (x : M) :
    (constCochain (a • x) : contCochain k (Field.absoluteGaloisGroup F) M 0) =
      a • constCochain x := by
  apply Subtype.ext
  funext g
  rfl

/-- **`Φ` lands in the Kummer term**: `Φ(R) = κ_P ⊗ 1 + d⁰(ι(R − divPt P))` for
`m R = P`. Kind: PROVED. -/
theorem phi_mem (ι : TorsAlg F B m →+ M)
    (hι : ∀ (σ : Field.absoluteGaloisGroup F) (t : TorsAlg F B m), ι (σ • t) = σ • ι t)
    (R : divSub F B m) : phi (k := k) ι R ∈ kumTerm k M ι := by
  obtain ⟨P, hP⟩ := R.2
  have hP' : basePt F B P = m • (R : PtAlg F B) := hP
  have ht : (R : PtAlg F B) - divPt F B m P ∈ AddSubgroup.torsionBy (PtAlg F B) (m : ℤ) := by
    rw [AddSubgroup.torsionBy.nsmul_iff, nsmul_sub, nsmul_divPt, hP', sub_self]
  have hR : R = divPtD P + torsD ⟨_, ht⟩ := Subtype.ext (by
    change (R : PtAlg F B) = divPt F B m P + ((R : PtAlg F B) - divPt F B m P)
    abel)
  rw [hR, map_add, ← kummerCocycleIn_one_eq, ← contD_const_eq ι hι]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (kummerCocycleIn_mem ι 1 P))
    (Submodule.mem_sup_right (LinearMap.mem_range_self _ _))

variable (k M) in
/-- Evaluation of a `1`-cochain at `σ`, `k`-linear. Kind: definition. -/
def evalAt (σ : Field.absoluteGaloisGroup F) :
    contCochain k (Field.absoluteGaloisGroup F) M 1 →ₗ[k] M where
  toFun x := cfun x (fun _ => σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The Kummer term is free** (tex 3413–3438, 4409–4414). Let `ℤ/m` be local (`m = 2^n`),
`ι : B(F̄)[m] → M` equivariant with `k`-span `M` (`hspan`), and let additive maps
`Λ_j : M → B(F̄)[m]` and `f_j : k → ℤ/m` satisfy `Λ_j(a • ι t) = f_j(a) t` with the `f_j`
separating the points of `k` (`hΛ`, `hsep`; for `M = (A ⊗ B[m])`, `ι = 1 ⊗ −` and a `ℤ/m`-basis of
`A`, the coordinates). Then `kummerZ' k ι ⊔ B¹` is a free `k`-module: for a `ℤ/m`-basis `y_b` of
`Y = {R : m R ∈ B(F)} / B(F)` (free by `free_Yq`, `B(F̄)` being divisible) with representatives
`R_b`, the cocycles `Φ(R_b) = (σ ↦ ι(σ R_b − R_b))` are a `k`-basis. They span: `κ_P ⊗ a` is
`a • Φ(divPt P)`, `d⁰(ι t) = Φ(t)`, and `Φ` factors through `Y`. They are independent: applying
`Λ_j` to a relation at `σ` gives `σ X = X` for `X = Σ f_j(a_b) R_b`, so `X ∈ B(F)` (Galois
descent, `exists_basePt_of_fixed`), so `Σ f_j(a_b) y_b = 0` and all `f_j(a_b) = 0`.
Kind: PROVED. -/
theorem free_kumTerm [IsLocalRing (ZMod m)] (ι : TorsAlg F B m →+ M)
    (hι : ∀ (σ : Field.absoluteGaloisGroup F) (t : TorsAlg F B m), ι (σ • t) = σ • ι t)
    (hspan : Submodule.span k (Set.range ι) = ⊤)
    {J : Type} (f : J → (k →+ ZMod m)) (Λ : J → (M →+ TorsAlg F B m))
    (hΛ : ∀ j (a : k) (t : TorsAlg F B m), Λ j (a • ι t) = (f j a).val • t)
    (hsep : ∀ a : k, (∀ j, f j a = 0) → a = 0) :
    Module.Free k (kumTerm k M ι) := by
  classical
  have hdiv : ∀ n : ℕ, n ≠ 0 → ∀ x : PtAlg F B, ∃ y : PtAlg F B, n • y = x := fun n hn x =>
    have : NeZero n := ⟨hn⟩
    exists_nsmul_eq n x
  have := free_Yq (H := (basePt F B).range) (m := m) hdiv
  let bY := Module.Free.chooseBasis (ZMod m) (Yq (basePt F B).range m)
  choose Rb hRb using fun b => QuotientAddGroup.mk_surjective (bY b)
  let c := fun b => phi (k := k) ι (Rb b)
  have hYspan : ∀ y, phibar (k := k) ι y ∈ Submodule.span k (Set.range c) := by
    intro y
    have hy : y ∈ Submodule.span (ZMod m) (Set.range bY) := by rw [bY.span_eq]; trivial
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      rw [← hRb b]
      exact Submodule.subset_span ⟨b, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul r x _ hx =>
      rw [zmod_smul_eq, map_nsmul]
      exact nsmul_mem hx _
  have hphi : ∀ R, phi (k := k) ι R ∈ Submodule.span k (Set.range c) :=
    fun R => hYspan (QuotientAddGroup.mk R)
  have hle1 : Submodule.span k (Set.range c) ≤ kumTerm k M ι :=
    Submodule.span_le.2 (by rintro _ ⟨b, rfl⟩; exact phi_mem ι hι (Rb b))
  have hle2 : kumTerm k M ι ≤ Submodule.span k (Set.range c) := by
    refine sup_le ?_ ?_
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨⟨a, P⟩, rfl⟩
      change kummerCocycleIn ι a P ∈ _
      rw [kummerCocycleIn_eq_smul, kummerCocycleIn_one_eq]
      exact Submodule.smul_mem _ a (hphi _)
    · intro x hx
      obtain ⟨c0, rfl⟩ := (mem_contB1_iff x).1 hx
      clear hx
      obtain ⟨y, rfl⟩ : ∃ y, c0 = constCochain y := ⟨_, eq_constCochain c0⟩
      have hf : y ∈ Submodule.span k (Set.range ι) := by rw [hspan]; trivial
      induction hf using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨t, rfl⟩ := hx
        rw [contD_const_eq ι hι]
        exact hphi _
      | zero => rw [constCochain_zero, map_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [constCochain_add, map_add]; exact add_mem hx hy
      | smul a x _ hx => rw [constCochain_smul, map_smul]; exact Submodule.smul_mem _ a hx
  have hli : LinearIndependent k c := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    apply hsep
    intro j
    let X : divSub F B m := ∑ b ∈ s, (f j (g b)).val • Rb b
    have hX : (X : PtAlg F B) = ∑ b ∈ s, (f j (g b)).val • (Rb b : PtAlg F B) := by
      simp only [X, AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_nsmul]
    have hfix : ∀ σ : Field.absoluteGaloisGroup F, σ • (X : PtAlg F B) = X := by
      intro σ
      have h1 : ∑ b ∈ s, g b • ι (delta σ (Rb b)) = 0 := by
        have := congrArg (evalAt k M σ) hg
        rw [map_sum, map_zero] at this
        refine Eq.trans ?_ this
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [map_smul]
        rfl
      have h2 : ∑ b ∈ s, (f j (g b)).val • delta σ (Rb b) = 0 := by
        have := congrArg (Λ j) h1
        rw [map_sum, map_zero] at this
        refine Eq.trans ?_ this
        exact Finset.sum_congr rfl fun b _ => (hΛ j _ _).symm
      have h3 : ∑ b ∈ s, (f j (g b)).val • (σ • (Rb b : PtAlg F B) - Rb b) = 0 := by
        have := congrArg Subtype.val h2
        simpa only [AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_nsmul, coe_delta,
          ZeroMemClass.coe_zero] using this
      rw [← sub_eq_zero, hX, Finset.smul_sum, ← Finset.sum_sub_distrib, ← h3]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [smul_comm, nsmul_sub]
    obtain ⟨P, hP⟩ := exists_basePt_of_fixed hfix
    have hrel : ∑ b ∈ s, (f j (g b)) • bY b = 0 := by
      have h0 : (QuotientAddGroup.mk X : Yq (basePt F B).range m) = 0 :=
        (mk_eq_zero_iff _ _ X).2 ⟨P, hP⟩
      rw [← h0]
      simp only [X, QuotientAddGroup.mk_sum, QuotientAddGroup.mk_nsmul, hRb, zmod_smul_eq]
    exact linearIndependent_iff'.1 bY.linearIndependent s (fun b => f j (g b)) hrel i hi
  have heq : Submodule.span k (Set.range c) = kumTerm k M ι := le_antisymm hle1 hle2
  have : Module.Free k (Submodule.span k (Set.range c)) :=
    Module.Free.of_basis (Module.Basis.span hli)
  exact Module.Free.of_equiv (LinearEquiv.ofEq _ _ heq)

/-! ### The terms of the Kummer condition -/

/-- **Every term of the extended Kummer condition is free** (tex 3413–3438, 4409–4414):
`C⁰_cont(G_F, M)` in degree zero (free cochains of a flat discrete module over a local ring with
nilpotent maximal ideal), the Kummer term in degree one, `0` elsewhere. Kind: PROVED. -/
theorem free_kummerConditionIn_X [IsLocalRing k]
    (hnil : IsNilpotent (IsLocalRing.maximalIdeal k)) [Module.Flat k M]
    [CompactSpace (Field.absoluteGaloisGroup F)] (ι : TorsAlg F B m →+ M)
    (hι : ∀ (σ : Field.absoluteGaloisGroup F) (t : TorsAlg F B m), ι (σ • t) = σ • ι t)
    (hfree : Module.Free k (kumTerm k M ι)) (n : ℤ) :
    Module.Free k ((kummerConditionIn k ι hι).X n) := by
  refine ZInQ.Contrib.RC53Assist.InnerLimitArith.free_natX _ (fun j => ?_) n
  match j with
  | 0 =>
    have := ZInQ.Contrib.RC53Assist.InnerLimitArith.free_contCochains (R := k)
      (G := Field.absoluteGaloisGroup F) (M := M) hnil 0
    have : Module.Free k ↥(contCochain k (Field.absoluteGaloisGroup F) M 0) := this
    change Module.Free k ↥(⊤ : Submodule k (contCochain k (Field.absoluteGaloisGroup F) M 0))
    exact Module.Free.of_equiv (Submodule.topEquiv.symm)
  | 1 => exact hfree
  | j + 2 =>
    change Module.Free k
      ↥(⊥ : Submodule k (contCochain k (Field.absoluteGaloisGroup F) M (j + 2)))
    infer_instance

end KummerTerm

/-! ### Coefficient extension `t ↦ 1 ⊗ t` -/

section Coefficients

open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.KummerMaps TensorProduct

variable {A : Type} [CommRing A] {G : Type} [Group G] (α : G →* Aˣ) {T : Type} [AddCommGroup T]

/-- The pairing `A ⊗ T → T`, `a ⊗ t ↦ φ(a) t`, for `T` killed by `m` and `φ : A → ℤ/m`.
Kind: definition. -/
def coefPair {m : ℕ} (hT : ∀ t : T, m • t = 0) (φ : A →+ ZMod m) :
    TensorProduct ℤ A T →+ T :=
  letI : Module (ZMod m) T := AddCommGroup.zmodModule hT
  (TensorProduct.lift (LinearMap.mk₂ ℤ (fun a t => φ a • t)
    (fun a b t => by rw [map_add, add_smul])
    (fun c a t => by rw [map_zsmul, smul_assoc])
    (fun a t t' => smul_add _ _ _)
    (fun c a t => smul_comm _ _ _))).toAddMonoidHom

/-- The value of the pairing. Kind: PROVED. -/
theorem coefPair_tmul {m : ℕ} [NeZero m] (hT : ∀ t : T, m • t = 0) (φ : A →+ ZMod m) (a : A)
    (t : T) : coefPair hT φ (a ⊗ₜ t) = (φ a).val • t := by
  let _ : Module (ZMod m) T := AddCommGroup.zmodModule hT
  change φ a • t = _
  conv_lhs => rw [← ZMod.natCast_zmod_val (φ a)]
  exact Nat.cast_smul_eq_nsmul (ZMod m) _ t

variable {k U M : Type} [CommRing k] [AddCommGroup U] [AddCommGroup M] [Module k M]

/-- **`1 ⊗ T` spans `A ⊗ T` over `k ≃ A`** (tex 2724–2727, 3430–3438): for `ι = Θ ∘ (1 ⊗ −) ∘ ψ`,
`ψ` an isomorphism and `Θ` additive bijective and `e`-semilinear. Kind: PROVED. -/
theorem coef_span (e : k ≃+* A) (Θ : CoefMod A α T ≃+ M)
    (hΘ : ∀ (c : k) x, Θ (e c • x) = c • Θ x) (ψ : U ≃+ T) (ι : U →+ M)
    (hιeq : ∀ u, ι u = Θ (oneTmul A α T (ψ u))) :
    Submodule.span k (Set.range ι) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨z, rfl⟩ := ((CoefMod.equiv A α T).toAddEquiv.trans Θ).surjective x
  induction z using TensorProduct.inductionOn with
  | tmul a t =>
    have h : ((CoefMod.equiv A α T).toAddEquiv.trans Θ) (a ⊗ₜ t) =
        e.symm a • ι (ψ.symm t) := by
      rw [hιeq, AddEquiv.apply_symm_apply, ← hΘ, RingEquiv.apply_symm_apply, oneTmul_apply,
        ← LinearEquiv.map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rfl
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

/-- **The coordinate maps of `A ⊗ T`** (tex 2724–2727): for `φ : A → ℤ/m` additive there is
`Λ : M → U` with `Λ(a • ι u) = φ(e a) u`. Kind: PROVED. -/
theorem coef_sep {m : ℕ} [NeZero m] (hT : ∀ t : T, m • t = 0) (e : k ≃+* A)
    (Θ : CoefMod A α T ≃+ M) (hΘ : ∀ (c : k) x, Θ (e c • x) = c • Θ x) (ψ : U ≃+ T)
    (ι : U →+ M) (hιeq : ∀ u, ι u = Θ (oneTmul A α T (ψ u))) (φ : A →+ ZMod m) :
    ∃ Λ : M →+ U, ∀ (a : k) (u : U), Λ (a • ι u) = (φ (e a)).val • u := by
  refine ⟨ψ.symm.toAddMonoidHom.comp ((coefPair hT φ).comp
    ((CoefMod.equiv A α T).toAddEquiv.trans Θ).symm.toAddMonoidHom), fun a u => ?_⟩
  have h1 : ((CoefMod.equiv A α T).toAddEquiv.trans Θ).symm (a • ι u) = e a ⊗ₜ ψ u := by
    rw [hιeq, ← hΘ, oneTmul_apply, ← LinearEquiv.map_smul, TensorProduct.smul_tmul', smul_eq_mul,
      mul_one]
    change (CoefMod.equiv A α T).symm (Θ.symm (Θ _)) = _
    rw [AddEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  change ψ.symm (coefPair hT φ (((CoefMod.equiv A α T).toAddEquiv.trans Θ).symm (a • ι u))) = _
  rw [h1, coefPair_tmul, map_nsmul, AddEquiv.symm_apply_apply]

end Coefficients

end ZInQ.Contrib.OneProof.CommonCoordinateLeaf.KummerFree
