import ZInQKernel.Contrib.OneProof.K16KatoSpTheta
import ZInQKernel.Contrib.OneProof.K16KatoChiFac

/-!
# The Galois action on the native local `H¹` and `KatoExpStarEquivariant`

* `katoCrtUnit D hodd n : FullGroup n →* (ZMod (D · 2^{n+2}))ˣ`, `γ ↦` the unit `≡ γ mod 2^{n+2}`,
  `≡ 1 mod D` (CRT); `katoUnitsCast m : (ZMod m)ˣ ≃* (ZMod (Nat.toPNat' m))ˣ`.
* `katoShapMulG T D g = id ⊗ [g]` on `T ⊗ ℤ₂[(ℤ/D)ˣ]`, equivariant for `katoShapRho`
  (`katoShapMulG_equivariant`).
* `katoLocLimMap`: a map of coefficient towers induces a `ℤ₂`-linear map of the local limits.
* **`katoLocAct L D g : katoH1locNatL L D →ₗ[ℚ_[2]] katoH1locNatL L D`**: the action of
  `g ∈ (ℤ/D)ˣ` on the native local `H¹`, by functoriality in the coefficient `[g]` (a definition).
* `katoCycSigma m g` (`σ_g(ζ_m) = ζ_m^g`, spelled as `cycSigma`) and
  `katoCycAct Sf m g = id ⊗ id ⊗ σ_g` on `ℚ_[2] ⊗ (Sf ⊗ ℚ(ζ_m))`.
* **`KatoExpStarEquivariant Z`** (the one Prop of the native specialization): for every `m ≠ 0`,
  `g ∈ (ℤ/m)ˣ` and `x`, `Z.expStarF m (katoLocAct Z.L _ (katoUnitsCast m g) x) = katoCycAct Z.Sf m g
  (Z.expStarF m x)`. Convention: the coefficient multiplication by `[g]` on
  `L(1) ⊗ ℤ₂[(ℤ/m)ˣ]` (with `katoShapRho`'s `σ ⊗ [κ_m σ]⁻¹`, Kato p. 228) corresponds to `σ_g` on
  `ℚ(ζ_m)`. It is Kato's transport of structure (§9.3), equivalently the equivariance of `exp*`
  under `Gal(ℚ(ζ_m)/ℚ)`; it is not printed.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

attribute [local instance] katoLCAlgebraQbar katoLCScalarTowerQbar katoLCOmega2Separable

section Crt

variable (D : ℕ+) (hodd : Odd (D : ℕ)) (n : ℕ)

include hodd in
theorem katoSpCop : Nat.Coprime (D : ℕ) (2 ^ (n + 2)) :=
  Nat.Coprime.pow_right _ (Nat.coprime_two_left.mpr hodd).symm

/-- **The CRT unit** `γ ↦ (1 mod D, γ mod 2^{n+2})`. -/
def katoCrtUnit : FullGroup n →* (ZMod ((D : ℕ) * 2 ^ (n + 2)))ˣ :=
  (Units.map (ZMod.chineseRemainder (katoSpCop D hodd n)).symm.toRingHom.toMonoidHom).comp
    (MulEquiv.prodUnits.symm.toMonoidHom.comp (MonoidHom.inr _ _))

theorem katoCrtUnit_coe (γ : FullGroup n) :
    ((katoCrtUnit D hodd n γ : (ZMod ((D : ℕ) * 2 ^ (n + 2)))ˣ) : ZMod ((D : ℕ) * 2 ^ (n + 2))) =
      (ZMod.chineseRemainder (katoSpCop D hodd n)).symm (1, (γ : ZMod (2 ^ (n + 2)))) :=
  rfl

theorem katoCrtUnit_two (γ : FullGroup n) :
    ZMod.unitsMap (Dvd.intro_left _ rfl : 2 ^ (n + 2) ∣ (D : ℕ) * 2 ^ (n + 2))
      (katoCrtUnit D hodd n γ) = γ := by
  apply Units.ext
  change ZMod.castHom (Dvd.intro_left _ rfl : 2 ^ (n + 2) ∣ (D : ℕ) * 2 ^ (n + 2)) (ZMod (2 ^ (n + 2))) ((katoCrtUnit D hodd n γ : (ZMod ((D : ℕ) * 2 ^ (n + 2)))ˣ) : ZMod ((D : ℕ) * 2 ^ (n + 2))) = _
  rw [katoCrtUnit_coe, show ZMod.castHom (Dvd.intro_left _ rfl : 2 ^ (n + 2) ∣ (D : ℕ) * 2 ^ (n + 2))
      (ZMod (2 ^ (n + 2))) = (RingHom.snd _ _).comp
        (ZMod.chineseRemainder (katoSpCop D hodd n)).toRingHom from RingHom.ext_zmod _ _]
  simp

theorem katoCrtUnit_odd (γ : FullGroup n) :
    ZMod.unitsMap (Dvd.intro _ rfl : (D : ℕ) ∣ (D : ℕ) * 2 ^ (n + 2)) (katoCrtUnit D hodd n γ) = 1 := by
  apply Units.ext
  change ZMod.castHom (Dvd.intro _ rfl : (D : ℕ) ∣ (D : ℕ) * 2 ^ (n + 2)) (ZMod (D : ℕ)) ((katoCrtUnit D hodd n γ : (ZMod ((D : ℕ) * 2 ^ (n + 2)))ˣ) : ZMod ((D : ℕ) * 2 ^ (n + 2))) = _
  rw [katoCrtUnit_coe, show ZMod.castHom (Dvd.intro _ rfl : (D : ℕ) ∣ (D : ℕ) * 2 ^ (n + 2))
      (ZMod (D : ℕ)) = (RingHom.fst _ _).comp
        (ZMod.chineseRemainder (katoSpCop D hodd n)).toRingHom from RingHom.ext_zmod _ _]
  simp

end Crt

section Cast

theorem katoToPNat_eq (m : ℕ) [NeZero m] : ((Nat.toPNat' m : ℕ+) : ℕ) = m := by
  rw [Nat.toPNat'_coe, ite_eq_left_iff.mpr fun h => absurd (Nat.pos_of_ne_zero (NeZero.ne m)) h]

/-- `(ZMod m)ˣ ≃* (ZMod (Nat.toPNat' m))ˣ`. -/
def katoUnitsCast (m : ℕ) [NeZero m] : (ZMod m)ˣ ≃* (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ :=
  Units.mapEquiv (ZMod.ringEquivCongr (katoToPNat_eq m).symm).toMulEquiv

theorem katoUnitsCast_unitsMap (m : ℕ) [NeZero m] {d : ℕ} (h : d ∣ m) (h' : d ∣ ((Nat.toPNat' m : ℕ+) : ℕ))
    (g : (ZMod m)ˣ) : ZMod.unitsMap h' (katoUnitsCast m g) = ZMod.unitsMap h g := by
  apply Units.ext
  change ZMod.castHom h' (ZMod d) (ZMod.ringEquivCongr (katoToPNat_eq m).symm (g : ZMod m)) =
    ZMod.castHom h (ZMod d) (g : ZMod m)
  rw [← RingEquiv.coe_toRingHom, ← RingHom.comp_apply]
  exact RingHom.congr_fun (RingHom.ext_zmod _ _) _

end Cast

section Act

variable (T : Type) [AddCommGroup T] [Module ℤ_[2] T]
  (ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T))

/-- `id ⊗ [g]` on `T ⊗ ℤ₂[(ℤ/D)ˣ]`. -/
def katoShapMulG (D : ℕ) (g : (ZMod D)ˣ) : katoShapT T D →ₗ[ℤ_[2]] katoShapT T D :=
  TensorProduct.map LinearMap.id (katoShapGRMul D g)

theorem katoShapMulG_tmul (D : ℕ) (g : (ZMod D)ˣ) (v : T) (y : katoShapGR D) :
    katoShapMulG T D g (v ⊗ₜ y) = v ⊗ₜ katoShapGRMul D g y :=
  rfl

/-- `id ⊗ [g]` is equivariant (the group is abelian). -/
theorem katoShapMulG_equivariant (D : ℕ) [NeZero D] (g : (ZMod D)ˣ) :
    KatoEquivariant (katoShapMulG T D g) (katoShapRho T ρ D) (katoShapRho T ρ D) :=
  ⟨fun σ t => by
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
    | tmul v y =>
      rw [katoShapRho_tmul, katoShapMulG_tmul, katoShapMulG_tmul, katoShapRho_tmul,
        katoShapGRMul_apply, katoShapGRMul_apply, katoShapGRMul_apply, katoShapGRMul_apply,
        mul_left_comm]⟩

end Act

section LimMap

variable {q : ℕ} {A A' : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)}
  {t : ∀ m, A (m + 1) ⟶ A m} {t' : ∀ m, A' (m + 1) ⟶ A' m}
  {hA : ∀ m (x : (A m).obj.V), (2 ^ m : ℕ) • x = 0} {hA' : ∀ m (x : (A' m).obj.V), (2 ^ m : ℕ) • x = 0}

/-- **A map of coefficient towers induces a map of the local limits.** -/
def katoLocLimMap (f : ∀ m, A m ⟶ A' m) (hf : ∀ m, f (m + 1) ≫ t' m = t m ≫ f m) :
    katoLocLim q A t hA →ₗ[ℤ_[2]] katoLocLim q A' t' hA' where
  toFun x := ⟨fun m => ((katoKLHq q).map (katoLCResDecomp.map (f m))).hom
      ((x : katoLocPi q A hA) m), fun m => by
    have h := congrArg (fun F => ((katoKLHq q).map (katoLCResDecomp.map F)).hom
      ((x : katoLocPi q A hA) (m + 1))) (hf m)
    simp only [Functor.map_comp, AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp,
      Function.comp_apply] at h
    change ((katoKLHq q).map (katoLCResDecomp.map (t' m))).hom
      (((katoKLHq q).map (katoLCResDecomp.map (f (m + 1)))).hom ((x : katoLocPi q A hA) (m + 1))) = _
    rw [h]
    exact congrArg _ (x.2 m)⟩
  map_add' x y := Subtype.ext (funext fun m => map_add _ _ _)
  map_smul' a x := Subtype.ext (funext fun m => map_nsmul _ _ _)

theorem katoLocLimMap_apply (f : ∀ m, A m ⟶ A' m) (hf : ∀ m, f (m + 1) ≫ t' m = t m ≫ f m)
    (x : katoLocLim q A t hA) (m : ℕ) :
    ((katoLocLimMap (hA := hA) (hA' := hA') f hf x : katoLocLim q A' t' hA') : katoLocPi q A' hA') m =
      ((katoKLHq q).map (katoLCResDecomp.map (f m))).hom ((x : katoLocPi q A hA) m) :=
  rfl

end LimMap

section Loc

open ZInQ.Contrib.K16KatoModular

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'}

/-- `[g]` on the coefficient tower `L(1) ⊗ ℤ₂[(ℤ/D)ˣ] / 2^k`. -/
abbrev katoLAMul (L : KatoLattice W) (D : ℕ+) (g : (ZMod D)ˣ) (k : ℕ) : katoLA L D k ⟶ katoLA L D k :=
  katoNATAHom (katoShapCont D (katoL1Cont L)) (katoShapCont D (katoL1Cont L))
    (katoShapMulG_equivariant L.L (katoL1Rep W L) D g) k

/-- **The action of `g ∈ (ℤ/D)ˣ` on the native local `H¹`** (functoriality in `[g]`). -/
def katoLocAct (L : KatoLattice W) (D : ℕ+) (g : (ZMod D)ˣ) :
    katoH1locNatL L D →ₗ[ℚ_[2]] katoH1locNatL L D :=
  LinearMap.baseChange ℚ_[2] (katoLocLimMap (katoLAMul L D g) fun k =>
    katoNATAHom_comm (katoShapCont D (katoL1Cont L)) (katoShapCont D (katoL1Cont L))
      (katoShapMulG_equivariant L.L (katoL1Rep W L) D g) k)

end Loc

section Cyc

/-- `σ_g ∈ Gal(ℚ(ζ_m)/ℚ)`, `σ_g(ζ_m) = ζ_m^g` (spelled as `cycSigma`). -/
def katoCycSigma (m : ℕ) [NeZero m] (g : (ZMod m)ˣ) : CyclotomicField m ℚ ≃ₐ[ℚ] CyclotomicField m ℚ :=
  letI : NeZero ((m : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne m)⟩
  letI : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) := CyclotomicField.isCyclotomicExtension m ℚ
  (IsCyclotomicExtension.autEquivPow (CyclotomicField m ℚ)
    (Polynomial.cyclotomic.irreducible_rat (Nat.pos_of_ne_zero (NeZero.ne m)))).symm g

/-- `id ⊗ id ⊗ σ_g` on `ℚ_[2] ⊗ (Sf ⊗ ℚ(ζ_m))`. -/
def katoCycAct (Sf : Type) [AddCommGroup Sf] [Module ℚ Sf] (m : ℕ) [NeZero m] (g : (ZMod m)ˣ) :
    TensorProduct ℚ ℚ_[2] (TensorProduct ℚ Sf (CyclotomicField m ℚ)) →ₗ[ℚ]
      TensorProduct ℚ ℚ_[2] (TensorProduct ℚ Sf (CyclotomicField m ℚ)) :=
  LinearMap.lTensor ℚ_[2] (LinearMap.lTensor Sf (katoCycSigma m g).toLinearMap)

end Cyc

section Equiv

open ZInQ.Contrib.K16KatoModular

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M] {Pd : KatoPeriodDatum W}

/-- **`exp*` is `Gal(ℚ(ζ_m)/ℚ)`-equivariant on the native local `H¹`** (the one Prop of the native
specialization; module docstring for the convention). -/
def KatoExpStarEquivariant (Z : KatoZetaDataLoc W M Pd) : Prop :=
  ∀ (m : ℕ) [NeZero m] (g : (ZMod m)ˣ) (x : katoH1locNatL Z.L (Nat.toPNat' m)),
    Z.expStarF m (katoLocAct Z.L (Nat.toPNat' m) (katoUnitsCast m g) x) =
      katoCycAct Z.Sf m g (Z.expStarF m x)

end Equiv

end ZInQ.Manuscript.RC.KatoSupport
