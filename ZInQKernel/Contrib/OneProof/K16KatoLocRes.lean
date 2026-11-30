import ZInQKernel.Contrib.OneProof.KatoEtaleKatoR1Loc
import ZInQKernel.Contrib.OneProof.K16KatoZetaData

/-!
# Local restriction at `2` on the Shapiro tower, and its level-0 descent

Notation as in `KatoEtaleKatoR1Loc`: `A_m` is a tower of discrete `Gal(ℚ̄/ℚ)`-modules killed by `2^m`,
`B_m = Res_ι A_m` (restriction to the decomposition group at `2`), `G_0 = (ℤ/4)ˣ`.

* `katoLocRes2 M q N : H^q(Y, j_* Ñ) ⟶ H^q(Spec ℚ₂, (Res_ι N)~)`: `H^q` of the local restriction
  `katoGPLocRes` (restriction of derived sections along `Spec ℚ₂ ⟶ Y = Spec ℤ[1/2]`, followed by the
  generic-point comparison `katoGPSheafIso`).
* `katoGlobDesc M q m`: the level-`0` global class pushed down along the augmentation
  `A_m ⊗ ℤ[G_0] ⟶ A_m` (Shapiro form of the corestriction from `ℚ(ζ₄)`; `katoKOC 0 = 1`, so the
  level-`0` Shapiro isomorphism carries no re-normalisation).
* `katoLocDesc q m`: the level-`0` local class pushed down along the augmentation
  `B_m ⊗ ℤ[G_0] ⟶ B_m`.
* **`katoLocDesc_locGen`** (PROVED): for every `x` in the natural global module,
  `katoLocDesc (katoR1LocGen x)_{0,m} = katoLocRes2 (katoGlobDesc x_{0,m})`, i.e. the descended
  local class of C2's localisation is the restriction to `ℚ₂` of the descended global class. The
  levelwise translation ambiguity of `katoR1LocGen` against Kato's geometric localisation does not
  enter: the statement involves `katoGPLocRes` itself, and the augmentation (`katoGPLocResT_sum`).
* `katoGlobDesc_map`, `katoLocRes2_naturality`: naturality in coefficient maps (for the
  `ψ`-component and the Shapiro coefficient maps).
* For `Z : KatoZetaData W M`: `katoLocTowerZ Z D`, the local restriction on `Z`'s level-`D` Shapiro
  tower; `katoZlocLevel Z D m` (descended local class of `Z.z D` at the `m`-th layer) and
  `katoZlocLevel_eq`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

attribute [local instance] katoLCAlgebraQbar katoLCScalarTowerQbar katoLCOmega2Separable

section Gen

variable (M : ℕ) [NeZero M] (q : ℕ)

/-- **`loc₂` on `H^q(Y, j_* Ñ)`**: `H^q` of the local restriction at `2` (`katoGPLocRes`). -/
def katoLocRes2 (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (katoK16HqY ℚ M q).obj ((katoKOSheaf M).obj N) ⟶ (katoKLHq q).obj (katoLCResDecomp.obj N) :=
  (DerivedCategory.homologyFunctor AddCommGrpCat.{0} (q : ℤ)).map
    (DerivedCategory.Plus.ι.map (katoGPLocRes M N))

/-- `loc₂` is natural in the coefficient module. -/
theorem katoLocRes2_naturality {N N' : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)}
    (a : N ⟶ N') :
    (katoK16HqY ℚ M q).map ((katoKOSheaf M).map a) ≫ katoLocRes2 M q N' =
      katoLocRes2 M q N ≫ (katoKLHq q).map (katoLCResDecomp.map a) :=
  (katoR1LocT_of_derived M q a (katoLCResDecomp.map a) (katoGPLocRes M N) (katoGPLocRes M N')
    (katoGPLocRes_naturality M a)).symm

variable {A : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)}

/-- **The descended global class at the `m`-th layer**: the level-`0` Shapiro isomorphism followed
by `H^q` of the augmentation `A_m ⊗ ℤ[G_0] ⟶ A_m`. -/
def katoGlobDesc (m : ℕ) :
    katoKOLevel M q A 0 m →+ (katoK16HqY ℚ M q).obj ((katoKOSheaf M).obj (A m)) :=
  ((katoKOPsiIso M q 0 (A m)).hom ≫ (katoK16HqY ℚ M q).map ((katoKOSheaf M).map
    ((galCoindSum (katoGBQ 0) (katoGBQ_continuous 0)).app (A m)))).hom

variable (A) in
/-- **The descended local class at the `m`-th layer**: the level-`0` local Shapiro isomorphism
followed by `H^q` of the augmentation `B_m ⊗ ℤ[G_0] ⟶ B_m`. -/
def katoLocDesc (m : ℕ) :
    katoKLLevel q (katoR1B A) 0 m →+ (katoKLHq q).obj (katoLCResDecomp.obj (A m)) :=
  ((katoKLPsiIso q 0 (katoR1B A m)).hom ≫ (katoKLHq q).map
    ((galCoindSum (katoLCQ2 0) (katoLCQ2_continuous 0)).app (katoR1B A m))).hom

/-- **Descent commutes with the local restriction** on a level-`0` class. -/
theorem katoLocDesc_level (m : ℕ) (y : katoKOLevel M q A 0 m) :
    katoLocDesc q A m (katoR1Level M q A 0 m y) = (katoLocRes2 M q (A m)).hom (katoGlobDesc M q m y) := by
  have h := katoR1LocT_of_derived M q ((galCoindSum (katoGBQ 0) (katoGBQ_continuous 0)).app (A m))
    ((galCoindSum (katoLCQ2 0) (katoLCQ2_continuous 0)).app (katoLCResDecomp.obj (A m)))
    (katoGPLocResT M 0 (A m)) (katoGPLocRes M (A m)) (katoGPLocResT_sum M 0 (A m))
  have h' := congrArg (fun φ => φ.hom ((katoKOPsiIso M q 0 (A m)).hom y)) h
  simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp] at h'
  rw [katoR1Level_apply]
  simp only [katoLocDesc, katoGlobDesc, AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp,
    Function.comp_apply, Iso.inv_hom_id_apply]
  exact h'

variable {t : ∀ m, A (m + 1) ⟶ A m} (hA : ∀ m (x : (A m).obj.V), (2 ^ m : ℕ) • x = 0)

/-- **The descended local class of C2's localisation is `loc₂` of the descended global class.** -/
theorem katoLocDesc_locGen (x : katoNAHMod M q t hA) (m : ℕ) :
    katoLocDesc q A m (((katoR1LocGen M q t hA x : katoKLHMod q (katoR1u A t) (katoR1B_tors hA)) :
        katoKLH q (katoR1B A) (katoR1u A t)).1 0 m) =
      (katoLocRes2 M q (A m)).hom (katoGlobDesc M q m ((x : katoKOH M q A t).1 0 m)) := by
  rw [katoR1LocGen_apply]
  exact katoLocDesc_level M q m _

variable {A' : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)}

/-- **The descended global class is natural in coefficient maps.** -/
theorem katoGlobDesc_map (m : ℕ) (f' : A m ⟶ A' m) (y : katoKOLevel M q A 0 m) :
    katoGlobDesc M q m ((katoKOKatoMap M q 0 ((katoKOSheaf M).map f')).hom y) =
      ((katoK16HqY ℚ M q).map ((katoKOSheaf M).map f')).hom (katoGlobDesc M q m y) := by
  have h1 := congrArg (fun φ => φ.hom y) (katoKOPsiIso_naturality M q 0 f')
  have h2 := (galCoindSum (katoGBQ 0) (katoGBQ_continuous 0)).naturality f'
  simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply] at h1
  simp only [katoGlobDesc, AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply]
  rw [h1]
  have h3 := congrArg (fun φ => ((katoK16HqY ℚ M q).map ((katoKOSheaf M).map φ)).hom
    ((katoKOPsiIso M q 0 (A m)).hom y)) h2
  simp only [Functor.map_comp, AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp,
    Function.comp_apply] at h3
  exact h3

end Gen

section Data

open ZInQ.Contrib.K16KatoModular

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M]
  (Z : KatoZetaData W M)

/-- The coefficient tower of `Z`'s level-`D` Shapiro module `L(1) ⊗ ℤ₂[(ℤ/D)ˣ]`. -/
abbrev katoZA (D : ℕ+) : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega) :=
  katoNATA (katoShapT Z.L.L D) (katoShapRho Z.L.L (katoL1Rep W Z.L) D) (katoShapCont D (katoL1Cont Z.L))

/-- **The local restriction at `2` on `Z`'s level-`D` Shapiro tower** (C2's `katoR1LocGen`). -/
abbrev katoLocTowerZ (D : ℕ+) :=
  katoR1LocGen M 1 (katoNATτ (katoShapT Z.L.L D) (katoShapRho Z.L.L (katoL1Rep W Z.L) D)
    (katoShapCont D (katoL1Cont Z.L)))
    (katoNATA_tors (katoShapT Z.L.L D) (katoShapRho Z.L.L (katoL1Rep W Z.L) D)
      (katoShapCont D (katoL1Cont Z.L)))

/-- **The descended local class of `Z.z D` at the `m`-th layer**, in
`H¹(Spec ℚ₂, (Res_ι (L(1) ⊗ ℤ₂[(ℤ/D)ˣ] / 2^m))~)`. -/
def katoZlocLevel (D : ℕ+) (m : ℕ) : (katoKLHq 1).obj (katoLCResDecomp.obj (katoZA Z D m)) :=
  katoLocDesc 1 (katoZA Z D) m ((katoLocTowerZ Z D (Z.z D) :
    katoKLH 1 (katoR1B (katoZA Z D)) (katoR1u (katoZA Z D) _)).1 0 m)

/-- **The descended local class of `Z.z D` is `loc₂` of the descended global class.** -/
theorem katoZlocLevel_eq (D : ℕ+) (m : ℕ) :
    katoZlocLevel Z D m = (katoLocRes2 M 1 (katoZA Z D m)).hom
      (katoGlobDesc M 1 m ((Z.z D : katoKOH M 1 (katoZA Z D) _).1 0 m)) :=
  katoLocDesc_locGen M 1 _ (Z.z D) m

end Data

end ZInQ.Manuscript.RC.KatoSupport
