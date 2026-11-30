import ZInQKernel.Contrib.OneProof.K16KatoLocRes

/-!
# The native local object `H¹(ℚ(ζ_D) ⊗ ℚ₂, L(1))` and the localization of `Z.z D`

Notation as in `K16KatoLocRes`.

* `katoLocPi q A hA = ∏_m H^q(Spec ℚ₂, (Res_ι A_m)~)` with the `ℤ₂`-module structure in which
  `a ∈ ℤ₂` acts on the `m`-th factor (killed by `2^m`) through `ℤ₂ → ℤ/2^m`; `katoLocLim q A t hA`
  the submodule of compatible families, `lim_m H^q(Spec ℚ₂, (Res_ι A_m)~)`.
* `katoLocDesc_tm`: the descended local classes are compatible in `m`.
* `katoLocOfTower`: the compatible family of descended local classes of an element of the natural
  global module, through C2's localisation `katoR1LocGen` (an additive map into `katoLocLim`).
* For `Z : KatoZetaData W M` and `D : ℕ+`: `katoH1locNat Z D = ℚ₂ ⊗_{ℤ₂} lim_m H¹(Spec ℚ₂,
  (Res_ι (L(1) ⊗ ℤ₂[(ℤ/D)ˣ] / 2^m))~)` (Shapiro: `H¹(ℚ(ζ_D) ⊗ ℚ₂, V(f)(1))`), a `ℚ₂`-vector space;
  `katoLocNat Z D : katoZSHgen … D →+ katoH1locNat Z D` and **`katoZlocNat Z D := katoLocNat Z D
  (Z.z D)`**, the localization at `2` of `Z`'s level-`D` zeta element, with
  `katoZlocNat_layer` (its `m`-th layer is `katoZlocLevel Z D m`, which is `loc₂` of the descended
  global class by `katoZlocLevel_eq`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

open scoped TensorProduct

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

attribute [local instance] katoLCAlgebraQbar katoLCScalarTowerQbar katoLCOmega2Separable

section Tors

/-- On a group killed by `2^m`, `k • x` only depends on `k mod 2^m`. -/
theorem katoNsmul_congr {G : Type*} [AddCommGroup G] {m : ℕ} {x : G} (hx : (2 ^ m : ℕ) • x = 0)
    {k k' : ℕ} (h : (k : ZMod (2 ^ m)) = k') : k • x = k' • x := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  have e : ∀ j : ℕ, j • x = (j % 2 ^ m) • x := fun j => by
    conv_lhs => rw [← Nat.mod_add_div j (2 ^ m)]
    rw [add_nsmul, mul_nsmul, hx, nsmul_zero, add_zero]
  rw [e k, e k', h]

/-- `a mod 2^m`, as a natural number. -/
abbrev katoV (m : ℕ) (a : ℤ_[2]) : ℕ := (PadicInt.toZModPow m a).val

theorem katoV_cast (m : ℕ) (a : ℤ_[2]) : ((katoV m a : ℕ) : ZMod (2 ^ m)) = PadicInt.toZModPow m a :=
  ZMod.natCast_zmod_val _

theorem katoV_succ_cast (m : ℕ) (a : ℤ_[2]) :
    ((katoV (m + 1) a : ℕ) : ZMod (2 ^ m)) = PadicInt.toZModPow m a := by
  rw [ZMod.natCast_val, PadicInt.cast_toZModPow m (m + 1) (Nat.le_succ m)]

end Tors

section Lim

variable (q : ℕ) (A : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega))
  (t : ∀ m, A (m + 1) ⟶ A m) (hA : ∀ m (x : (A m).obj.V), (2 ^ m : ℕ) • x = 0)

/-- The `m`-th layer `H^q(Spec ℚ₂, (Res_ι A_m)~)`. -/
abbrev katoLocLayer (m : ℕ) : AddCommGrpCat.{0} := (katoKLHq q).obj (katoLCResDecomp.obj (A m))

/-- The transition `H^q(Spec ℚ₂, (Res_ι A_{m+1})~) → H^q(Spec ℚ₂, (Res_ι A_m)~)`. -/
def katoLocLayerT (m : ℕ) : katoLocLayer q A (m + 1) →+ katoLocLayer q A m :=
  ((katoKLHq q).map (katoLCResDecomp.map (t m))).hom

include hA in
/-- The `m`-th layer is killed by `2^m`. -/
theorem katoLocLayer_tors (m : ℕ) (y : katoLocLayer q A m) : (2 ^ m : ℕ) • y = 0 := by
  have katoKLHqAdd : (katoKLHq q).Additive := katoKLHq_additive q
  have katoKLHqZero : (katoKLHq q).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_additive _
  have h0 : (2 ^ m : ℕ) • 𝟙 (katoLCResDecomp.obj (A m)) = 0 := by
    ext x
    exact hA m x
  have h1 : (katoKLHq q).map ((2 ^ m : ℕ) • 𝟙 (katoLCResDecomp.obj (A m))) = 0 := by
    rw [h0, Functor.map_zero]
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id] at h1
  have h2 := congrArg (fun f => f.hom y) h1
  simpa using h2

/-- `∏_m H^q(Spec ℚ₂, (Res_ι A_m)~)` (a type synonym carrying the `ℤ₂`-structure). -/
def katoLocPi (_hA : ∀ m (x : (A m).obj.V), (2 ^ m : ℕ) • x = 0) : Type :=
  ∀ m, katoLocLayer q A m

instance katoLocPiAddCommGroup : AddCommGroup (katoLocPi q A hA) :=
  inferInstanceAs (AddCommGroup (∀ m, katoLocLayer q A m))

/-- `a ∈ ℤ₂` acts on the `m`-th factor by `a mod 2^m`. -/
instance katoLocPiModule : Module ℤ_[2] (katoLocPi q A hA) where
  smul a x := fun m => katoV m a • (x m : katoLocLayer q A m)
  one_smul x := funext fun m => by
    change katoV m 1 • (x m : katoLocLayer q A m) = x m
    rw [katoNsmul_congr (katoLocLayer_tors q A hA m (x m)) (k' := 1)
      (by rw [katoV_cast, map_one, Nat.cast_one]), one_nsmul]
  mul_smul a b x := funext fun m => by
    change katoV m (a * b) • (x m : katoLocLayer q A m) = katoV m a • katoV m b • x m
    rw [← mul_nsmul', katoNsmul_congr (katoLocLayer_tors q A hA m (x m)) (k' := katoV m a * katoV m b)
      (by rw [katoV_cast, map_mul, Nat.cast_mul, katoV_cast, katoV_cast])]
  smul_zero a := funext fun m => nsmul_zero _
  smul_add a x y := funext fun m => nsmul_add _ _ _
  add_smul a b x := funext fun m => by
    change katoV m (a + b) • (x m : katoLocLayer q A m) = katoV m a • x m + katoV m b • x m
    rw [← add_nsmul, katoNsmul_congr (katoLocLayer_tors q A hA m (x m)) (k' := katoV m a + katoV m b)
      (by rw [katoV_cast, map_add, Nat.cast_add, katoV_cast, katoV_cast])]
  zero_smul x := funext fun m => by
    change katoV m 0 • (x m : katoLocLayer q A m) = 0
    rw [katoNsmul_congr (katoLocLayer_tors q A hA m (x m)) (k' := 0)
      (by rw [katoV_cast, map_zero, Nat.cast_zero]), zero_nsmul]

theorem katoLocPi_smul_apply (a : ℤ_[2]) (x : katoLocPi q A hA) (m : ℕ) :
    (a • x) m = katoV m a • (x m : katoLocLayer q A m) :=
  rfl

/-- **`lim_m H^q(Spec ℚ₂, (Res_ι A_m)~)`**, the compatible families, a `ℤ₂`-module. -/
def katoLocLim : Submodule ℤ_[2] (katoLocPi q A hA) where
  carrier := {x | ∀ m, katoLocLayerT q A t m (x (m + 1)) = x m}
  add_mem' {x y} hx hy m := by
    change katoLocLayerT q A t m (x (m + 1) + y (m + 1)) = x m + y m
    rw [map_add, hx m, hy m]
  zero_mem' m := map_zero (katoLocLayerT q A t m)
  smul_mem' a x hx m := by
    change katoLocLayerT q A t m (katoV (m + 1) a • (x (m + 1) : katoLocLayer q A (m + 1))) =
      katoV m a • (x m : katoLocLayer q A m)
    rw [map_nsmul, hx m]
    exact katoNsmul_congr (katoLocLayer_tors q A hA m (x m))
      (by rw [katoV_succ_cast, katoV_cast])

variable {A t}

/-- **The descended local classes are compatible in `m`.** -/
theorem katoLocDesc_tm (m : ℕ) (y : katoKLLevel q (katoR1B A) 0 (m + 1)) :
    katoLocLayerT q A t m (katoLocDesc q A (m + 1) y) =
      katoLocDesc q A m (katoKLTm q (katoR1B A) (katoR1u A t) 0 m y) := by
  have h1 := congrArg (fun φ => φ.hom y) (katoKLPsiIso_naturality q 0 (katoR1u A t m))
  have h2 := (galCoindSum (katoLCQ2 0) (katoLCQ2_continuous 0)).naturality (katoR1u A t m)
  simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply] at h1
  simp only [katoLocDesc, katoLocLayerT, katoKLTm, AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp,
    Function.comp_apply]
  rw [h1]
  have h3 := congrArg (fun φ => ((katoKLHq q).map φ).hom
    ((katoKLPsiIso q 0 (katoR1B A (m + 1))).hom y)) h2
  simp only [Functor.map_comp, AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp,
    Function.comp_apply] at h3
  exact h3.symm

variable (M : ℕ) [NeZero M]

/-- **The compatible family of descended local classes** of an element of the natural global module
(through C2's localisation `katoR1LocGen`). -/
def katoLocOfTower : katoNAHMod M q t hA →+ katoLocLim q A t hA where
  toFun x := ⟨fun m => katoLocDesc q A m
      (((katoR1LocGen M q t hA x : katoKLHMod q (katoR1u A t) (katoR1B_tors hA)) :
        katoKLH q (katoR1B A) (katoR1u A t)).1 0 m), fun m => by
    rw [katoLocDesc_tm]
    exact congrArg (katoLocDesc q A m)
      ((((katoR1LocGen M q t hA x : katoKLHMod q (katoR1u A t) (katoR1B_tors hA)) :
        katoKLH q (katoR1B A) (katoR1u A t)).2 0 m).2)⟩
  map_zero' := by
    refine Subtype.ext (funext fun m => ?_)
    change katoLocDesc q A m (((katoR1LocGen M q t hA 0 : katoKLHMod q (katoR1u A t)
      (katoR1B_tors hA)) : katoKLH q (katoR1B A) (katoR1u A t)).1 0 m) = 0
    rw [map_zero]
    exact map_zero _
  map_add' x y := by
    refine Subtype.ext (funext fun m => ?_)
    change katoLocDesc q A m (((katoR1LocGen M q t hA (x + y) : katoKLHMod q (katoR1u A t)
      (katoR1B_tors hA)) : katoKLH q (katoR1B A) (katoR1u A t)).1 0 m) =
        katoLocDesc q A m (((katoR1LocGen M q t hA x : katoKLHMod q (katoR1u A t)
          (katoR1B_tors hA)) : katoKLH q (katoR1B A) (katoR1u A t)).1 0 m) +
        katoLocDesc q A m (((katoR1LocGen M q t hA y : katoKLHMod q (katoR1u A t)
          (katoR1B_tors hA)) : katoKLH q (katoR1B A) (katoR1u A t)).1 0 m)
    rw [map_add]
    exact map_add _ _ _

theorem katoLocOfTower_apply (x : katoNAHMod M q t hA) (m : ℕ) :
    ((katoLocOfTower q hA M x : katoLocLim q A t hA) : katoLocPi q A hA) m =
      (katoLocRes2 M q (A m)).hom (katoGlobDesc M q m ((x : katoKOH M q A t).1 0 m)) :=
  katoLocDesc_locGen M q hA x m

end Lim

section Data

open ZInQ.Contrib.K16KatoModular

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M]
  (Z : KatoZetaData W M)

/-- The torsion of `Z`'s level-`D` coefficient tower. -/
abbrev katoZA_tors (D : ℕ+) :=
  katoNATA_tors (katoShapT Z.L.L D) (katoShapRho Z.L.L (katoL1Rep W Z.L) D)
    (katoShapCont D (katoL1Cont Z.L))

/-- The transitions of `Z`'s level-`D` coefficient tower. -/
abbrev katoZt (D : ℕ+) :=
  katoNATτ (katoShapT Z.L.L D) (katoShapRho Z.L.L (katoL1Rep W Z.L) D)
    (katoShapCont D (katoL1Cont Z.L))

/-- **`H¹(ℚ(ζ_D) ⊗ ℚ₂, V(f)(1))`, natively**:
`ℚ₂ ⊗_{ℤ₂} lim_m H¹(Spec ℚ₂, (Res_ι (L(1) ⊗ ℤ₂[(ℤ/D)ˣ] / 2^m))~)`. -/
abbrev katoH1locNat (D : ℕ+) : Type :=
  ℚ_[2] ⊗[ℤ_[2]] katoLocLim 1 (katoZA Z D) (katoZt Z D) (katoZA_tors Z D)

/-- **The localization at `2`** on `Z`'s level-`D` Shapiro module. -/
def katoLocNat (D : ℕ+) :
    katoZSHgen Z.L.L (katoL1Rep W Z.L) (katoL1Cont Z.L) M D →+ katoH1locNat Z D :=
  (TensorProduct.mk ℤ_[2] ℚ_[2] (katoLocLim 1 (katoZA Z D) (katoZt Z D) (katoZA_tors Z D))
    1).toAddMonoidHom.comp (katoLocOfTower 1 (katoZA_tors Z D) M)

/-- **`zloc` natively**: the localization at `2` of `Z`'s level-`D` zeta element. -/
def katoZlocNat (D : ℕ+) : katoH1locNat Z D := katoLocNat Z D (Z.z D)

/-- The integral family underlying `katoZlocNat`; its layers are `katoZlocLevel`. -/
theorem katoZlocNat_eq (D : ℕ+) :
    katoZlocNat Z D = (1 : ℚ_[2]) ⊗ₜ[ℤ_[2]] katoLocOfTower 1 (katoZA_tors Z D) M (Z.z D) :=
  rfl

theorem katoZlocNat_layer (D : ℕ+) (m : ℕ) :
    ((katoLocOfTower 1 (katoZA_tors Z D) M (Z.z D) : katoLocLim 1 (katoZA Z D) (katoZt Z D)
      (katoZA_tors Z D)) : katoLocPi 1 (katoZA Z D) (katoZA_tors Z D)) m = katoZlocLevel Z D m :=
  rfl

end Data

end ZInQ.Manuscript.RC.KatoSupport
