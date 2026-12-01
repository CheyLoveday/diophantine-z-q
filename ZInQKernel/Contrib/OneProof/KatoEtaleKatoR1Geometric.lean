import ZInQKernel.Contrib.OneProof.KatoEtaleKatoR1GeoUncond
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoR1LocTate

/-! # Kato's pure geometric localisation, beside `katoR1LocTate`

Notation as in `KatoEtaleKatoR1Geo`, `KatoEtaleKatoR1GeoUncond` and `KatoEtaleKatoR1LocTate`.

**Caveat.** `katoR1LocTate` (and `katoR1LocGen`, `katoR1KatoLoc`) agrees with Kato's geometric
localisation (restriction along `g'_n : Spec L'_n ⟶ Y_n`, `katoR1GeoLevelHom`) only up to the
levelwise natural action of the twist `τ'_n = (katoKOC n)⁻¹ · katoR1Tau n` (`katoR1GTau n`).
Since every `τ'_n` acts bijectively, the two have the same kernel; consumers should use the kernel
(`katoR1G_ker_eq`) rather than the map itself.

* `katoR1GTau n = τ'_n`; `katoR1GLevel M q A n m`: Kato's geometric restriction on his levels, as an
  additive map.
* `katoR1G_coeff`: the geometric level maps commute with the coefficient maps.
* `katoR1G_cor`: with the defect `katoR1GDefect n = (res τ'_{n+1})⁻¹ · τ'_n`, the geometric level maps
  commute with the corestrictions up to the natural action of the defect;
  `katoR1G_cor_of_compat`: strictly, when the family `τ'` is compatible (`katoR1GCompat`).
* `katoR1GLocGen`, `katoR1GLoc`: under `katoR1GCompat`, the `Λ`-linear limit maps
  `katoNAHMod ⟶ katoKLHMod` and `𝐇²(T(χ)) ⟶ 𝐇²_loc,Kato` induced by Kato's geometric restriction.
* `katoR1G_ker_iff`: `katoR1LocGen x = 0` iff Kato's geometric restriction of `x` vanishes on every
  level; `katoR1G_ker_eq`: `ker katoR1LocTate` is the set of classes whose geometric restrictions
  vanish on every level; `katoR1G_ker_eq_loc`: under `katoR1GCompat`, `ker katoR1LocTate = ker
  katoR1GLoc`.
* `katoR1GDefect_spec`: the defect compares the two embeddings `K_n ⟶ Ω₂`, through `K_{n+1}` and
  `L'_{n+1}` and through `L'_n`; `katoR1GCompat_iff_emb`, `katoR1GCompat_iff_zeta`: the family `τ'` is
  compatible iff the chosen embeddings `K_n ⟶ L'_n` are compatible with the tower embeddings, iff
  the chosen primitive roots `ζ_n ∈ L'_n` satisfy `ζ_{n+1}² = ζ_n` in `Ω₂`. Those roots are
  independent choices, so `katoR1GCompat` is not proved here. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb
  katoLCPadicAlgebraR katoLCAlgebraQbar katoLCScalarTowerQbar katoLCOmega2Separable
  katoLCLnFinite katoLCLnNormal katoLCLnSeparable katoLCOmega2SeparableLn katoLCPadicFiniteIndex
  katoLCLnEtale katoKLSpecMapEtale

section Actions

variable (q n : ℕ)

/-- **The twist** `τ'_n = (katoKOC n)⁻¹ · katoR1Tau n` between `katoR1LocGen` and Kato's
geometric restriction. -/
def katoR1GTau (n : ℕ) : katoTowG n := (katoKOC n)⁻¹ * katoR1Tau n

/-- Composition of natural actions on Kato's local level. -/
theorem katoR1G_actK_comp (σ σ' : katoTowG n)
    (B : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) :
    katoKLActK q n σ ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj B) ≫
        katoKLActK q n σ' ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj B) =
      katoKLActK q n (σ' * σ) ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj B) := by
  rw [← cancel_mono (katoKLPsiIso q n B).hom, Category.assoc, katoKLPsiIso_action,
    ← Category.assoc, katoKLPsiIso_action, Category.assoc, ← Functor.map_comp,
    ← NatTrans.comp_app, ← galCoindTensorTranslate_mul, katoKLPsiIso_action, mul_inv_rev]

/-- Natural actions on Kato's local level commute. -/
theorem katoR1G_actK_comm (σ σ' : katoTowG n)
    (B : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) :
    katoKLActK q n σ ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj B) ≫
        katoKLActK q n σ' ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj B) =
      katoKLActK q n σ' ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj B) ≫
        katoKLActK q n σ ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj B) := by
  rw [katoR1G_actK_comp, katoR1G_actK_comp, katoKOB_galois_comm]

/-- The natural action commutes with the coefficient maps. -/
theorem katoR1G_actK_map (σ : katoTowG n)
    {B B' : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)} (a : B ⟶ B') :
    katoKLActK q n σ ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj B) ≫
        katoKLKatoMap q n ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map a) =
      katoKLKatoMap q n ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map a) ≫
        katoKLActK q n σ ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj B') := by
  rw [← cancel_mono (katoKLPsiIso q n B').hom, Category.assoc, katoKLPsiIso_naturality,
    ← Category.assoc, katoKLPsiIso_action, Category.assoc, ← Functor.map_comp, Category.assoc,
    katoKLPsiIso_action, ← Category.assoc, katoKLPsiIso_naturality, Category.assoc,
    ← Functor.map_comp, NatTrans.naturality]

/-- The natural action of `σ ∈ G_{n+1}` followed by corestriction is corestriction followed by the
natural action of `res σ`. -/
theorem katoR1G_actK_cor (σ : katoTowG (n + 1))
    (B : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) :
    katoKLActK q (n + 1) σ ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj B) ≫
        katoKLCor q n ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj B) =
      katoKLCor q n ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj B) ≫
        katoKLActK q n (katoTowRes n σ) ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj B) := by
  rw [← cancel_mono (katoKLPsiIso q n B).hom, Category.assoc, katoKLPsiIso_cor,
    ← Category.assoc, katoKLPsiIso_action, Category.assoc, ← Functor.map_comp,
    katoKL_translate_proj, Category.assoc, katoKLPsiIso_action, ← Category.assoc,
    katoKLPsiIso_cor, Category.assoc, ← Functor.map_comp, map_inv]

/-- The natural action is injective. -/
theorem katoR1G_actK_injective (σ : katoTowG n)
    (B : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) :
    Function.Injective
      (katoKLActK q n σ ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj B)).hom := by
  intro x y hxy
  have h := katoR1GU_actK_inv q n σ⁻¹ B
  rw [inv_inv] at h
  have hx := congrArg (fun φ => φ.hom x) h
  have hy := congrArg (fun φ => φ.hom y) h
  simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply,
    AddCommGrpCat.hom_id, AddMonoidHom.id_apply] at hx hy
  rw [← hx, ← hy, hxy]

variable {q n}

/-- The natural action commutes with the `Λ`-action on Kato's local level. -/
theorem katoR1G_actK_psi {B : ℕ → DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)}
    (hB : ∀ m (x : (B m).obj.V), (2 ^ m : ℕ) • x = 0) (m : ℕ) (σ : katoTowG n)
    (l : fullIwasawaRing) (y : katoKLLevel q B n m) :
    (katoKLActK q n σ ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj (B m))).hom
        (katoKLKatoPsi q hB n m l y) =
      katoKLKatoPsi q hB n m l
        ((katoKLActK q n σ ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj (B m))).hom y) := by
  refine katoKOLevelAct_compat m (katoKLLevel_torsion q hB n m) (katoKLLevel_torsion q hB n m)
    (katoKLKatoG q B n m) (katoKLKatoG q B n m)
    (katoKLActK q n σ ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj (B m))).hom
    (MonoidHom.id _) dvd_rfl (RingHom.id _) (fun γ r => ?_) (fun γ z => ?_) _ y
  · change MonoidAlgebra.single γ r = MonoidAlgebra.single γ _
    congr 1
    exact congrArg (fun φ : ZMod (2 ^ m) →+* ZMod (2 ^ m) => φ r)
      (Subsingleton.elim (RingHom.id _) _)
  · rw [katoKLKatoG_apply, katoKLKatoG_apply]
    have h := congrArg (fun φ => φ.hom z) (katoR1G_actK_comm q n ((deltaCChi n).symm γ) σ (B m))
    simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply] at h
    exact h

end Actions

section Levels

variable (M : ℕ) [NeZero M] (q : ℕ) (A : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega))

/-- **Kato's geometric restriction on his levels**, as an additive map
`H^q(Y_n, j_{n*} π_n^{-1} Ã_m) →+ H^q(Spec L'_n, ε_n^{-1} B̃_m)`. -/
def katoR1GLevel (n m : ℕ) : katoKOLevel M q A n m →+ katoKLLevel q (katoR1B A) n m :=
  (katoR1GeoLevelHom M q A n m).hom

/-- Kato's geometric restriction is the level map followed by the natural action of `τ'_n⁻¹`. -/
theorem katoR1G_geo_eq (n m : ℕ) :
    katoR1GeoLevelHom M q A n m = katoR1LevelHom M q A n m ≫
      katoKLActK q n (katoR1GTau n)⁻¹
        ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj (katoR1B A m)) :=
  katoR1Geo_eq_tau M q A n m

/-- The level map is Kato's geometric restriction followed by the natural action of `τ'_n`. -/
theorem katoR1G_level_eq (n m : ℕ) :
    katoR1LevelHom M q A n m = katoR1GeoLevelHom M q A n m ≫
      katoKLActK q n (katoR1GTau n)
        ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj (katoR1B A m)) :=
  katoR1LevelHom_eq_tau M q A n m

variable {A} (t : ∀ m, A (m + 1) ⟶ A m)

/-- **The geometric level maps commute with the coefficient maps.** -/
theorem katoR1G_coeff (n m : ℕ) :
    katoR1GeoLevelHom M q A n (m + 1) ≫
        katoKLKatoMap q n ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map (katoR1u A t m)) =
      katoKOKatoMap M q n ((katoKOSheaf M).map (t m)) ≫ katoR1GeoLevelHom M q A n m := by
  rw [katoR1G_geo_eq, katoR1G_geo_eq, Category.assoc, katoR1G_actK_map, ← Category.assoc,
    katoR1LevelHom_coeff, Category.assoc]

/-- **The defect** `(res τ'_{n+1})⁻¹ · τ'_n ∈ G_n` of the twists. -/
def katoR1GDefect (n : ℕ) : katoTowG n := (katoTowRes n (katoR1GTau (n + 1)))⁻¹ * katoR1GTau n

variable (A) in
/-- **The geometric level maps commute with corestriction up to the defect**. -/
theorem katoR1G_cor (n m : ℕ) :
    katoR1GeoLevelHom M q A (n + 1) m ≫
        katoKLCor q n ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj (katoR1B A m)) =
      katoKOCor M q n ((katoKOSheaf M).obj (A m)) ≫ katoR1GeoLevelHom M q A n m ≫
        katoKLActK q n (katoR1GDefect n)
          ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj (katoR1B A m)) := by
  rw [katoR1G_geo_eq M q A (n + 1) m, Category.assoc, katoR1G_actK_cor, ← Category.assoc,
    katoR1LevelHom_cor, Category.assoc, katoR1G_level_eq, Category.assoc, katoR1G_actK_comp,
    map_inv, katoR1GDefect]

/-- **Compatibility of the twists**: `res τ'_{n+1} = τ'_n` for every `n`. -/
def katoR1GCompat : Prop := ∀ n, katoTowRes n (katoR1GTau (n + 1)) = katoR1GTau n

theorem katoR1GDefect_eq_one_iff (n : ℕ) :
    katoR1GDefect n = 1 ↔ katoTowRes n (katoR1GTau (n + 1)) = katoR1GTau n :=
  inv_mul_eq_one

variable (A) in
/-- **Under `katoR1GCompat`, the geometric level maps commute with corestriction.** -/
theorem katoR1G_cor_of_compat (h : katoR1GCompat) (n m : ℕ) :
    katoR1GeoLevelHom M q A (n + 1) m ≫
        katoKLCor q n ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj (katoR1B A m)) =
      katoKOCor M q n ((katoKOSheaf M).obj (A m)) ≫ katoR1GeoLevelHom M q A n m := by
  rw [katoR1G_cor, (katoR1GDefect_eq_one_iff n).mpr (h n), katoR1_actK_one, Category.comp_id]

variable (hA : ∀ m (x : (A m).obj.V), (2 ^ m : ℕ) • x = 0)

/-- **Under `katoR1GCompat`, the geometric level maps form a map of double systems.** -/
theorem katoR1GLevel_isHom (h : katoR1GCompat) :
    KatoKOIsHom (tn := katoKOTn M q A) (tm := katoKOTm M q A t) (ψ := katoNAKatoPsi M q hA)
      (tn' := katoKLTn q (katoR1B A)) (tm' := katoKLTm q (katoR1B A) (katoR1u A t))
      (ψ' := katoKLKatoPsi q (katoR1B_tors hA)) (katoR1GLevel M q A) where
  fst n m x := by
    have e := congrArg (fun φ => φ.hom x) (katoR1G_cor_of_compat M q A h n m)
    simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply] at e
    exact e
  snd n m x := by
    have e := congrArg (fun φ => φ.hom x) (katoR1G_coeff M q t n m)
    simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply] at e
    exact e
  act n m l x := by
    have e1 := (katoR1Level_isHom M q t hA).act n m l x
    have e2 : ∀ y, katoR1GLevel M q A n m y =
        (katoKLActK q n (katoR1GTau n)⁻¹
          ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj (katoR1B A m))).hom
          (katoR1Level M q A n m y) := fun y => by
      change (katoR1GeoLevelHom M q A n m).hom y = _
      rw [katoR1G_geo_eq]
      rfl
    rw [e2, e2, e1, katoR1G_actK_psi]

/-- **Kato's geometric localisation on the natural global module**, under `katoR1GCompat`: the
`Λ`-linear map of double limits induced by Kato's geometric restriction. -/
def katoR1GLocGen (h : katoR1GCompat) :
    katoNAHMod M q t hA →ₗ[fullIwasawaRing] katoKLHMod q (katoR1u A t) (katoR1B_tors hA) :=
  katoKODblLin (katoNAKato_compat M q t hA) (katoKLKato_compat q (katoR1u A t) (katoR1B_tors hA))
    (katoR1GLevel M q A) (katoR1GLevel_isHom M q t hA h)

theorem katoR1GLocGen_apply (h : katoR1GCompat) (x : katoNAHMod M q t hA) (n m : ℕ) :
    ((katoR1GLocGen M q t hA h x : katoKLHMod q (katoR1u A t) (katoR1B_tors hA)) :
        katoKLH q (katoR1B A) (katoR1u A t)).1 n m =
      katoR1GLevel M q A n m ((x : katoKOH M q A t).1 n m) :=
  rfl

/-- **`katoR1LocGen` vanishes exactly where Kato's geometric restriction vanishes on every
level.** -/
theorem katoR1G_ker_iff (x : katoNAHMod M q t hA) :
    katoR1LocGen M q t hA x = 0 ↔
      ∀ n m, katoR1GLevel M q A n m ((x : katoKOH M q A t).1 n m) = 0 := by
  constructor
  · intro hx n m
    have e := katoR1LocGen_geo_tau M q t hA x n m
    rw [hx] at e
    refine katoR1G_actK_injective q n ((katoKOC n)⁻¹ * katoR1Tau n) (katoR1B A m) ?_
    rw [map_zero]
    exact e.symm
  · intro hx
    refine Subtype.ext (funext fun n => funext fun m => ?_)
    have e := katoR1LocGen_geo_tau M q t hA x n m
    refine e.trans ?_
    change _ = (0 : katoKLLevel q (katoR1B A) n m)
    rw [show (katoR1GeoLevelHom M q A n m).hom ((x : katoKOH M q A t).1 n m) = 0 from hx n m,
      map_zero]

/-- Under `katoR1GCompat`, `katoR1LocGen` and Kato's geometric localisation have the same
kernel. -/
theorem katoR1G_ker_gen (h : katoR1GCompat) :
    LinearMap.ker (katoR1LocGen M q t hA) = LinearMap.ker (katoR1GLocGen M q t hA h) := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker, katoR1G_ker_iff]
  constructor
  · intro hx
    exact Subtype.ext (funext fun n => funext fun m => hx n m)
  · intro hx n m
    exact congrArg (fun y : katoKLHMod q (katoR1u A t) (katoR1B_tors hA) =>
      (y : katoKLH q (katoR1B A) (katoR1u A t)).1 n m) hx

end Levels

section Defect

/-- The defect in terms of `katoKOLATwist` and `katoR1Tau`. -/
theorem katoR1GDefect_group (n : ℕ) :
    katoKOLATwist n * (katoTowRes n (katoR1Tau (n + 1)))⁻¹ =
      (katoR1Tau n)⁻¹ * katoR1GDefect n := by
  apply (deltaCChi n).injective
  simp only [katoR1GDefect, katoR1GTau, map_mul, map_inv, katoKOC_res]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

/-- **The defect compares the two embeddings** `K_n ⟶ K_{n+1} ⟶ L'_{n+1} ⊆ Ω₂` and
`K_n ⟶ L'_n ⊆ Ω₂`. -/
theorem katoR1GDefect_spec (n : ℕ) (y : Kn n) :
    algebraMap (katoLCLn (n + 1)) katoLCOmega2 (katoLCKnHom (n + 1) (katoTowEmb n y)) =
      algebraMap (katoLCLn n) katoLCOmega2 (katoLCKnHom n (katoR1GDefect n y)) := by
  rw [← katoR1Tau_spec (n + 1), ← katoR1Tau_spec n, ← AlgEquiv.mul_apply, ← katoR1GDefect_group,
    ← map_inv, ← katoTowRes_commutes, AlgEquiv.mul_apply, map_inv]
  exact congrArg (algebraMap katoGTOmega katoLCOmega2) (katoKOLATwist_spec n _)

/-- The defect is trivial iff the two embeddings `K_n ⟶ Ω₂` agree. -/
theorem katoR1GDefect_eq_one_iff_emb (n : ℕ) :
    katoR1GDefect n = 1 ↔ ∀ y : Kn n,
      algebraMap (katoLCLn (n + 1)) katoLCOmega2 (katoLCKnHom (n + 1) (katoTowEmb n y)) =
        algebraMap (katoLCLn n) katoLCOmega2 (katoLCKnHom n y) := by
  constructor
  · intro h y
    rw [katoR1GDefect_spec, h, AlgEquiv.one_apply]
  · intro h
    refine AlgEquiv.ext fun y => ?_
    have e := (katoR1GDefect_spec n y).symm.trans (h y)
    exact (katoLCKnHom n).injective ((algebraMap (katoLCLn n) katoLCOmega2).injective e)

/-- The two embeddings `K_n ⟶ Ω₂` agree iff `ζ_{n+1}² = ζ_n` for the chosen primitive roots
`ζ_n = katoLCZetaL n` of `L'_n`. -/
theorem katoR1G_emb_iff_zeta (n : ℕ) : (∀ y : Kn n,
      algebraMap (katoLCLn (n + 1)) katoLCOmega2 (katoLCKnHom (n + 1) (katoTowEmb n y)) =
        algebraMap (katoLCLn n) katoLCOmega2 (katoLCKnHom n y)) ↔
    ((katoLCZetaL (n + 1) : katoLCOmega2)) ^ 2 = (katoLCZetaL n : katoLCOmega2) := by
  constructor
  · intro h
    have e := h (IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (Kn n))
    rw [katoTowEmb_zeta, map_pow, katoLCKnHom_zeta, katoLCKnHom_zeta, map_pow] at e
    exact e
  · intro h
    let f : Kn n →+* katoLCOmega2 := ((algebraMap (katoLCLn (n + 1)) katoLCOmega2).comp
      (katoLCKnHom (n + 1)).toRingHom).comp (katoTowEmb n).toRingHom
    let g : Kn n →+* katoLCOmega2 :=
      (algebraMap (katoLCLn n) katoLCOmega2).comp (katoLCKnHom n).toRingHom
    have hfg : f.toRatAlgHom = g.toRatAlgHom := by
      refine PowerBasis.algHom_ext
        ((IsCyclotomicExtension.zeta_spec (2 ^ (n + 2)) ℚ (Kn n)).powerBasis ℚ) ?_
      rw [IsPrimitiveRoot.powerBasis_gen]
      change algebraMap (katoLCLn (n + 1)) katoLCOmega2 (katoLCKnHom (n + 1)
          (katoTowEmb n (IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (Kn n)))) =
        algebraMap (katoLCLn n) katoLCOmega2
          (katoLCKnHom n (IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (Kn n)))
      rw [katoTowEmb_zeta, map_pow, katoLCKnHom_zeta, katoLCKnHom_zeta, map_pow]
      exact h
    intro y
    exact congrArg (fun φ : Kn n →ₐ[ℚ] katoLCOmega2 => φ y) hfg

/-- **`katoR1GCompat` is the compatibility of the embeddings `K_n ⟶ L'_n` with the tower.** -/
theorem katoR1GCompat_iff_emb : katoR1GCompat ↔ ∀ (n : ℕ) (y : Kn n),
    algebraMap (katoLCLn (n + 1)) katoLCOmega2 (katoLCKnHom (n + 1) (katoTowEmb n y)) =
      algebraMap (katoLCLn n) katoLCOmega2 (katoLCKnHom n y) := by
  refine forall_congr' fun n => ?_
  rw [← katoR1GDefect_eq_one_iff, katoR1GDefect_eq_one_iff_emb]

/-- **`katoR1GCompat` is the compatibility `ζ_{n+1}² = ζ_n` of the chosen primitive roots
`ζ_n ∈ L'_n`.** -/
theorem katoR1GCompat_iff_zeta : katoR1GCompat ↔
    ∀ n : ℕ, ((katoLCZetaL (n + 1) : katoLCOmega2)) ^ 2 = (katoLCZetaL n : katoLCOmega2) := by
  rw [katoR1GCompat_iff_emb]
  exact forall_congr' fun n => katoR1G_emb_iff_zeta n

end Defect

section Tate

open ZInQ.Contrib.HochschildSerre ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.K16CoeffSheaf
  ZInQ.Contrib.K16Finiteness ZInQ.Contrib.K16LocalCone ZInQ.Manuscript.RC.K16Shapiro

variable (M : ℕ) [NeZero M] (E : WeierstrassCurve ℚ) [E.IsElliptic] (χ : Gal(Qb/ℚ) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ)))

/-- **Kato's geometric localisation on `𝐇²(T(χ))`**, under `katoR1GCompat`: `katoR1GLocGen`
precomposed with the tower isomorphism `katoR1TateEquiv 2 hc`. -/
def katoR1GLoc (hc : KatoContinuous (ellTate E Qb) (katoRTTwistRep E χ)) (h : katoR1GCompat) :
    katoNATH M (ellTate E Qb) (katoRTTwistRep E χ) hc 2 →ₗ[fullIwasawaRing]
      katoKLHlocKato E χ hχ 2 :=
  katoR1GLocGen M 2 (concτA E χ hχ) (katoGL_concA_tors E χ hχ) h ∘ₗ
    (katoR1TateEquiv M E χ hχ 2 hc).toLinearMap

/-- **The kernel of `katoR1LocTate`**: the classes whose image in `𝐇²_nat` has vanishing Kato
geometric restriction on every level `(n, m)`. -/
theorem katoR1G_ker_eq (hc : KatoContinuous (ellTate E Qb) (katoRTTwistRep E χ)) :
    (LinearMap.ker (katoR1LocTate M E χ hχ hc) : Set _) =
      {x | ∀ n m, katoR1GLevel M 2 (concA E χ hχ) n m
        (((katoR1TateEquiv M E χ hχ 2 hc x : katoNAH M E χ hχ 2) :
          katoKOH M 2 (concA E χ hχ) (concτA E χ hχ)).1 n m) = 0} := by
  ext x
  change katoR1LocGen M 2 (concτA E χ hχ) (katoGL_concA_tors E χ hχ)
    (katoR1TateEquiv M E χ hχ 2 hc x) = 0 ↔ _
  exact katoR1G_ker_iff M 2 (concτA E χ hχ) (katoGL_concA_tors E χ hχ) _

/-- Under `katoR1GCompat`, `ker katoR1LocTate = ker katoR1GLoc`. -/
theorem katoR1G_ker_eq_loc (hc : KatoContinuous (ellTate E Qb) (katoRTTwistRep E χ))
    (h : katoR1GCompat) :
    LinearMap.ker (katoR1LocTate M E χ hχ hc) = LinearMap.ker (katoR1GLoc M E χ hχ hc h) := by
  rw [katoR1LocTate, katoR1GLoc, LinearMap.ker_comp, LinearMap.ker_comp]
  exact congrArg _ (katoR1G_ker_gen M 2 (concτA E χ hχ) (katoGL_concA_tors E χ hχ) h)

end Tate

end ZInQ.Manuscript.RC.KatoSupport
