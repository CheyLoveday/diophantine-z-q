import ZInQKernel.Contrib.OneProof.KatoEtaleKatoForm
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoNaturalT

/-! # Kato's literal §8.2 levels: push-forward from the generic point

Source: K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*, Astérisque 295
(2004). §12.2, p. 220, verbatim: "𝐇^q(T) = lim←_n H^q(ℤ[ζ_{p^n}, 1/p], T) where H^q is the étale
cohomology as in 8.2, and the inverse limit is taken with respect to trace maps". §8.2,
pp. 180–181 (paraphrase, not a quotation): for `R = O_K[a⁻¹]` with `p` invertible and
`j : Spec(K) → Spec(R)`, `H^q(R, 𝔄)` is `H^q_ét(Spec R, j_*(𝔄))`, and for a `ℤ_p`-module `T`,
`H^q(R, T)` is `lim_m H^q(R, T/p^m)`. The `Λ`-action is not specified in §12.2; the convention used
here is the one of the proof of 13.8, p. 228 (σ acts on `T ⊗ O_λ[G_n]` by `σ ⊗ σ_n⁻¹`), which is
the natural action `(Spec σ)^*` (see `katoNA_galSheafAct_degZero_tow_inv`).

Setting as in `KatoEtaleKatoObjects`: `U = Spec ℤ[1/(2M)]`, `U_n = Spec 𝓞_{K_n}[1/(2M)]`,
`Y_n = Spec 𝓞_{K_n}[1/2]`, `π_n : U_n ⟶ U`, `j_n : U_n ⟶ Y_n`, `η_{Y_n} : Spec K_n ⟶ Y_n` the
generic point (`katoKFEtaY`), a tower `A_m` of discrete `Gal(Ω/ℚ)`-modules killed by `2^m`.

**No unramifiedness hypothesis is needed.** Our levels use `H^q(Y_n, j_{n*} π_n^{-1} F̃_m)` with
`F̃_m = galoisSheaf A_m = η_* Ã_m` on `U`. Since `galoisSheaf` is already a direct image from the
generic point, `j_{n*} π_n^{-1} (η_* Ã_m) ≅ η_{Y_n *} (Res_{G_{K_n}} A_m)~` (`katoKFGenericIso`),
for every discrete module `A_m`, ramified or not. Applying `H^q(Y_n, -)` gives Kato's literal
level `H^q(Y_n, j'_*(𝔄))`, `j' = η_{Y_n}`.

* **(G1)** `katoNGHqYn`: `H^q(Y_n, -)`; `katoNGSheaf n : A ↦ η_{Y_n *} (Res A)~`;
  `katoNGLevel n m = H^q(Y_n, η_{Y_n *} (Res A_m)~)`; `katoNGLevelIsoN`, `katoNGLevelIso`:
  `H^q(Y_n, j_{n*} π_n^{-1} F̃) ≅ H^q(Y_n, η_{Y_n *} (Res N)~)`, `H^q(Y_n, -)` of
  `katoKFGenericIso`.
* **(G2)** `katoNGLevelIsoN_naturality`: the level isomorphisms are natural in the coefficient
  module; `katoNGTm` (Kato's coefficient maps, native: `H^q(Y_n, η_* (Res t_m)~)`) and
  `katoNGE_coeff`. The natural Galois action `katoNGG` and Kato's corestriction `katoNGTn` on
  `katoNGLevel` are DEFINED as the transport of ours (`katoNAKatoG`, `katoKOTn`) along the level
  isomorphisms: no native corestriction or Galois action on `η_{Y_n *}` is constructed here.
  `katoNGE_galois`, `katoNGE_cor`, `katoNGE_isHom`: the level isomorphisms intertwine all three.
* **(G3)** `katoNGHMod`: `lim_n lim_m katoNGLevel n m` with these transitions and the natural
  `Λ`-action; `katoNGHModIso`: `katoNAHMod ≅ katoNGHMod`. Built from `T`: `katoNGH M T ρ hc q`,
  `katoNGHEquiv : katoNGH ≃ₗ[fullIwasawaRing] katoNATH`, `katoNGHLamEquiv` (`KatoLam`-linear),
  and the transfers `katoNG_kato1221_iff`, `katoNG_kato1222_iff`, `katoNG_h2Torsion_iff`,
  `katoNG_prop1221_iff`, `katoNG_prop1222_iff`.

Global instance added: `katoNGHModuleLam` (the `KatoLam`-module structure on `katoNGH` through
`katoFullEquiv`). -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

universe u v

section Transport

variable {Γ : Type*} [Group Γ] {X Y X' Y' : Type u} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup X'] [AddCommGroup Y']

/-- Transport of a group action by additive maps along an additive equivalence. -/
def katoNGTransportG (e : X ≃+ Y) (g : Γ →* AddMonoid.End X) : Γ →* AddMonoid.End Y where
  toFun γ := e.toAddMonoidHom.comp ((g γ).comp e.symm.toAddMonoidHom)
  map_one' := by
    refine DFunLike.ext _ _ fun y => ?_
    change e (g 1 (e.symm y)) = y
    rw [map_one]
    exact e.apply_symm_apply y
  map_mul' a b := by
    refine DFunLike.ext _ _ fun y => ?_
    change e (g (a * b) (e.symm y)) = e (g a (e.symm (e (g b (e.symm y)))))
    rw [AddEquiv.symm_apply_apply, map_mul]
    rfl

theorem katoNGTransportG_apply (e : X ≃+ Y) (g : Γ →* AddMonoid.End X) (γ : Γ) (y : Y) :
    katoNGTransportG e g γ y = e (g γ (e.symm y)) :=
  rfl

/-- The transported action is intertwined by `e`. -/
theorem katoNGTransportG_e (e : X ≃+ Y) (g : Γ →* AddMonoid.End X) (γ : Γ) (x : X) :
    e (g γ x) = katoNGTransportG e g γ (e x) := by
  rw [katoNGTransportG_apply, AddEquiv.symm_apply_apply]

/-- Transport of an additive map along additive equivalences of source and target. -/
def katoNGTransportHom (e : X ≃+ Y) (e' : X' ≃+ Y') (f : X →+ X') : Y →+ Y' :=
  e'.toAddMonoidHom.comp (f.comp e.symm.toAddMonoidHom)

theorem katoNGTransportHom_e (e : X ≃+ Y) (e' : X' ≃+ Y') (f : X →+ X') (x : X) :
    katoNGTransportHom e e' f (e x) = e' (f x) := by
  change e' (f (e.symm (e x))) = e' (f x)
  rw [AddEquiv.symm_apply_apply]

/-- Being killed by `N` transports along additive equivalences. -/
theorem katoNGTorsion_transport (e : X ≃+ Y) {N : ℕ} (hX : ∀ x : X, N • x = 0) (y : Y) :
    N • y = 0 := by
  rw [← e.apply_symm_apply y, ← map_nsmul, hX, map_zero]

end Transport

section IsHomSymm

variable {H H' : ℕ → ℕ → Type u} [∀ n m, AddCommGroup (H n m)] [∀ n m, AddCommGroup (H' n m)]
  {tn : ∀ n m, H (n + 1) m →+ H n m} {tm : ∀ n m, H n (m + 1) →+ H n m}
  {tn' : ∀ n m, H' (n + 1) m →+ H' n m} {tm' : ∀ n m, H' n (m + 1) →+ H' n m}
  {Λ : Type v} [Ring Λ] {ψ : ∀ n m, Λ →+* AddMonoid.End (H n m)}
  {ψ' : ∀ n m, Λ →+* AddMonoid.End (H' n m)}

/-- The inverse of a levelwise isomorphism of systems is a map of systems. -/
theorem katoNGIsHom_symm (e : ∀ n m, H n m ≃+ H' n m)
    (he : KatoKOIsHom (tn := tn) (tm := tm) (ψ := ψ) (tn' := tn') (tm' := tm') (ψ' := ψ')
      fun n m => (e n m).toAddMonoidHom) :
    KatoKOIsHom (tn := tn') (tm := tm') (ψ := ψ') (tn' := tn) (tm' := tm) (ψ' := ψ)
      fun n m => (e n m).symm.toAddMonoidHom where
  fst n m x := (e n m).injective (by
    have h1 := he.fst n m ((e (n + 1) m).symm x)
    change tn' n m (e (n + 1) m ((e (n + 1) m).symm x)) =
      e n m (tn n m ((e (n + 1) m).symm x)) at h1
    rw [AddEquiv.apply_symm_apply] at h1
    change e n m (tn n m ((e (n + 1) m).symm x)) = e n m ((e n m).symm (tn' n m x))
    rw [AddEquiv.apply_symm_apply, ← h1])
  snd n m x := (e n m).injective (by
    have h1 := he.snd n m ((e n (m + 1)).symm x)
    change tm' n m (e n (m + 1) ((e n (m + 1)).symm x)) =
      e n m (tm n m ((e n (m + 1)).symm x)) at h1
    rw [AddEquiv.apply_symm_apply] at h1
    change e n m (tm n m ((e n (m + 1)).symm x)) = e n m ((e n m).symm (tm' n m x))
    rw [AddEquiv.apply_symm_apply, ← h1])
  act n m l x := (e n m).injective (by
    have h1 := he.act n m l ((e n m).symm x)
    change e n m (ψ n m l ((e n m).symm x)) = ψ' n m l (e n m ((e n m).symm x)) at h1
    rw [AddEquiv.apply_symm_apply] at h1
    change e n m ((e n m).symm (ψ' n m l x)) = e n m (ψ n m l ((e n m).symm x))
    rw [AddEquiv.apply_symm_apply, h1])

end IsHomSymm

variable (M : ℕ) [NeZero M] (q : ℕ)

section Levels

variable (n : ℕ)

/-- `H^q(Y_n, -)` on étale sheaves on `Y_n = Spec 𝓞_{K_n}[1/2]`. -/
def katoNGHqYn : EtaleAb (katoTowYn n) ⥤ AddCommGrpCat.{0} :=
  etaleK16DegreeZeroFunctor _ ⋙ DerivedCategory.Plus.Q ⋙
    (etaleGamma (katoTowYn n)).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι ⋙
    DerivedCategory.homologyFunctor AddCommGrpCat.{0} q

omit [NeZero M] in
/-- `H^q(Y_n, j_{n*} -)` is `H^q(Y_n, -)` after `j_{n*}`. -/
theorem katoNGHqY_eq :
    katoK16HqY (Kn n) M q = etaleDirectImage (katoFullOpen (Kn n) M) AddCommGrpCat.{0} ⋙
      katoNGHqYn q n :=
  rfl

/-- **Kato's coefficient sheaves** on `Y_n`: `A ↦ η_{Y_n *} (Res_{G_{K_n}} A)~`, the push-forward
from the generic point `η_{Y_n} : Spec K_n ⟶ Y_n`. -/
abbrev katoNGSheaf :
    DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega) ⥤ EtaleAb (katoTowYn n) :=
  katoGBRes n ⋙ galoisSheaf (katoKFEtaY n M) katoGTOmega

/-- **(G1) The level isomorphism**, for any discrete `Gal(Ω/ℚ)`-module `N`:
`H^q(Y_n, j_{n*} π_n^{-1} (galoisSheaf N)) ≅ H^q(Y_n, η_{Y_n *} (Res N)~)`, `H^q(Y_n, -)` of
`katoKFGenericIso`. -/
def katoNGLevelIsoN (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    katoKOKatoObj M q n ((katoKOSheaf M).obj N) ≅ (katoNGHqYn q n).obj ((katoNGSheaf M n).obj N) :=
  (katoNGHqYn q n).mapIso ((katoKFGenericIso n M).app N)

/-- **(G2) Naturality in the coefficient module.** -/
theorem katoNGLevelIsoN_naturality {N N' : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)}
    (a : N ⟶ N') :
    katoKOKatoMap M q n ((katoKOSheaf M).map a) ≫ (katoNGLevelIsoN M q n N').hom =
      (katoNGLevelIsoN M q n N).hom ≫ (katoNGHqYn q n).map ((katoNGSheaf M n).map a) := by
  change (katoNGHqYn q n).map ((galoisSheaf (katoGTEtaQ M) katoGTOmega ⋙
      etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0} ⋙
        etaleDirectImage (katoFullOpen (Kn n) M) AddCommGrpCat.{0}).map a) ≫
      (katoNGHqYn q n).map ((katoKFGenericIso n M).hom.app N') =
    (katoNGHqYn q n).map ((katoKFGenericIso n M).hom.app N) ≫
      (katoNGHqYn q n).map ((katoGBRes n ⋙ galoisSheaf (katoKFEtaY n M) katoGTOmega).map a)
  rw [← Functor.map_comp, ← Functor.map_comp, (katoKFGenericIso n M).hom.naturality a]

end Levels

section Objects

variable (A : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) (t : ∀ m, A (m + 1) ⟶ A m)

/-- **(G1) Kato's literal level** `(n, m)`: `H^q(Y_n, η_{Y_n *} (Res_{G_{K_n}} A_m)~)`. -/
abbrev katoNGLevel (n m : ℕ) : AddCommGrpCat.{0} :=
  (katoNGHqYn q n).obj ((katoNGSheaf M n).obj (A m))

/-- **(G1) The level isomorphism** `katoKOLevel n m ≅ katoNGLevel n m`. -/
def katoNGLevelIso (n m : ℕ) : katoKOLevel M q A n m ≅ katoNGLevel M q A n m :=
  katoNGLevelIsoN M q n (A m)

/-- The level isomorphisms as additive equivalences. -/
def katoNGE (n m : ℕ) : katoKOLevel M q A n m ≃+ katoNGLevel M q A n m :=
  (katoNGLevelIso M q A n m).addCommGroupIsoToAddEquiv

theorem katoNGE_apply (n m : ℕ) (x : katoKOLevel M q A n m) :
    katoNGE M q A n m x = (katoNGLevelIso M q A n m).hom x :=
  rfl

/-- **Kato's coefficient maps** on his literal levels (native):
`H^q(Y_n, η_{Y_n *} (Res t_m)~)`. -/
def katoNGTm (n m : ℕ) : katoNGLevel M q A n (m + 1) →+ katoNGLevel M q A n m :=
  ((katoNGHqYn q n).map ((katoNGSheaf M n).map (t m))).hom

/-- **Kato's corestriction** on his literal levels, DEFINED as the transport of `katoKOTn` along
the level isomorphisms (no native corestriction on `η_{Y_n *}` is constructed here). -/
def katoNGTn (n m : ℕ) : katoNGLevel M q A (n + 1) m →+ katoNGLevel M q A n m :=
  katoNGTransportHom (katoNGE M q A (n + 1) m) (katoNGE M q A n m) (katoKOTn M q A n m)

/-- **Kato's natural Galois action** on his literal levels, DEFINED as the transport of
`katoNAKatoG` along the level isomorphisms. -/
def katoNGG (n m : ℕ) : FullGroup n →* AddMonoid.End (katoNGLevel M q A n m) :=
  katoNGTransportG (katoNGE M q A n m) (katoNAKatoG M q A n m)

/-- **(G2) Coefficient maps.** -/
theorem katoNGE_coeff (n m : ℕ) (x : katoKOLevel M q A n (m + 1)) :
    katoNGE M q A n m (katoKOTm M q A t n m x) = katoNGTm M q A t n m (katoNGE M q A n (m + 1) x) := by
  have h := congrArg (fun f => f.hom x) (katoNGLevelIsoN_naturality M q n (t m))
  simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply] at h
  exact h

/-- **(G2) Corestriction** (by definition of `katoNGTn`). -/
theorem katoNGE_cor (n m : ℕ) (x : katoKOLevel M q A (n + 1) m) :
    katoNGE M q A n m (katoKOTn M q A n m x) = katoNGTn M q A n m (katoNGE M q A (n + 1) m x) :=
  (katoNGTransportHom_e _ _ _ x).symm

/-- **(G2) Natural Galois action** (by definition of `katoNGG`). -/
theorem katoNGE_galois (n m : ℕ) (γ : FullGroup n) (x : katoKOLevel M q A n m) :
    katoNGE M q A n m (katoNAKatoG M q A n m γ x) = katoNGG M q A n m γ (katoNGE M q A n m x) :=
  katoNGTransportG_e _ _ γ x

variable {A} (hA : ∀ m (x : (A m).obj.V), (2 ^ m : ℕ) • x = 0)

include hA in
/-- Kato's literal levels are killed by `2^m`. -/
theorem katoNGLevel_torsion (n m : ℕ) (y : katoNGLevel M q A n m) : (2 ^ m : ℕ) • y = 0 :=
  katoNGTorsion_transport (katoNGE M q A n m) (katoKOLevel_torsion M q hA n m) y

/-- **The natural `Λ`-action** on Kato's literal levels, through `ℤ/2^m[G_n]`. -/
def katoNGPsi : ∀ n m, fullIwasawaRing →+* AddMonoid.End (katoNGLevel M q A n m) :=
  katoKOPsi (katoNGLevel_torsion M q hA) (katoNGG M q A)

/-- **(G2) The level isomorphisms intertwine both transitions and the natural `Λ`-actions.** -/
theorem katoNGE_isHom :
    KatoKOIsHom (tn := katoKOTn M q A) (tm := katoKOTm M q A t) (ψ := katoNAKatoPsi M q hA)
      (tn' := katoNGTn M q A) (tm' := katoNGTm M q A t) (ψ' := katoNGPsi M q hA)
      fun n m => (katoNGE M q A n m).toAddMonoidHom where
  fst n m x := (katoNGE_cor M q A n m x).symm
  snd n m x := (katoNGE_coeff M q A t n m x).symm
  act n m l x := by
    change (katoNGE M q A n m) (katoKOLevelAct m (katoKOLevel_torsion M q hA n m)
        (katoNAKatoG M q A n m) (katoKOTheta n m l) x) =
      katoKOLevelAct m (katoNGLevel_torsion M q hA n m) (katoNGG M q A n m)
        (katoKOTheta n m l) ((katoNGE M q A n m) x)
    refine katoKOLevelAct_compat m (katoKOLevel_torsion M q hA n m)
      (katoNGLevel_torsion M q hA n m) (katoNAKatoG M q A n m) (katoNGG M q A n m)
      (katoNGE M q A n m).toAddMonoidHom (MonoidHom.id _) dvd_rfl (RingHom.id _)
      (fun γ r => ?_) (fun γ y => ?_) _ x
    · change MonoidAlgebra.single γ r = MonoidAlgebra.single γ _
      congr 1
      exact congrArg (fun φ : ZMod (2 ^ m) →+* ZMod (2 ^ m) => φ r)
        (Subsingleton.elim (RingHom.id _) _)
    · exact katoNGE_galois M q A n m γ y

/-- The natural action on Kato's literal levels commutes with both transitions. -/
theorem katoNG_compat :
    KatoKOCompat (katoNGTn M q A) (katoNGTm M q A t) (katoNGPsi M q hA) :=
  katoKOCompat_of_equiv _ _ _ (fun n m => (katoNGE M q A n m).symm)
    (katoNGIsHom_symm _ (katoNGE_isHom M q t hA)) (katoNAKato_compat M q t hA)

/-- The compatible families of Kato's literal levels. -/
abbrev katoNGDbl : AddSubgroup (∀ n m, katoNGLevel M q A n m) :=
  katoKODbl (katoNGTn M q A) (katoNGTm M q A t)

/-- **(G3) Kato's literal global object**
`lim_n lim_m H^q(Y_n, η_{Y_n *} (Res A_m)~)` with the natural `Λ`-action. -/
def katoNGHMod : ModuleCat.{0} fullIwasawaRing := katoKODblMod (katoNG_compat M q t hA)

/-- **(G3)** `katoNAHMod ≅ katoNGHMod` as `Λ`-modules, levelwise `katoNGLevelIso`. -/
def katoNGHModIso : katoNAHMod M q t hA ≅ katoNGHMod M q t hA :=
  katoKODblIso (katoNAKato_compat M q t hA) (katoNG_compat M q t hA) (katoNGE M q A)
    (katoNGE_isHom M q t hA)

theorem katoNGHModIso_hom_apply (x : katoNAHMod M q t hA) (n m : ℕ) :
    ((katoNGHModIso M q t hA).hom.hom x : katoNGDbl M q t).1 n m =
      (katoNGLevelIso M q A n m).hom ((x : katoKOH M q A t).1 n m) :=
  katoKODblHom_apply (katoNAKato_compat M q t hA) (katoNG_compat M q t hA) _
    (katoNGE_isHom M q t hA) x n m

end Objects

section FromT

variable (T : Type) [AddCommGroup T] [Module ℤ_[2] T]
  (ρ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* (T →ₗ[ℤ_[2]] T))

/-- **(G3) Kato's `𝐇^q(T)`, literal form**:
`lim_n lim_m H^q(Y_n, η_{Y_n *} (Res_{G_{K_n}} T/2^m T)~)`, natural action. -/
abbrev katoNGH (hc : KatoContinuous T ρ) (q : ℕ) : Type :=
  katoNGHMod M q (katoNATτ T ρ hc) (katoNATA_tors T ρ hc)

/-- `katoNGH` as a `KatoLam`-module through `katoFullEquiv` (global instance). -/
instance katoNGHModuleLam (hc : KatoContinuous T ρ) (q : ℕ) : Module KatoLam (katoNGH M T ρ hc q) :=
  Module.compHom (katoNGH M T ρ hc q) katoFullEquiv.toRingHom

/-- **(G3)** `katoNGH M T ρ hc q ≃ₗ[fullIwasawaRing] katoNATH M T ρ hc q`, unconditionally. -/
def katoNGHEquiv (hc : KatoContinuous T ρ) (q : ℕ) :
    katoNGH M T ρ hc q ≃ₗ[fullIwasawaRing] katoNATH M T ρ hc q :=
  (katoNGHModIso M q (katoNATτ T ρ hc) (katoNATA_tors T ρ hc)).toLinearEquiv.symm

/-- The same isomorphism, `KatoLam`-linear through `katoFullEquiv`. -/
def katoNGHLamEquiv (hc : KatoContinuous T ρ) (q : ℕ) :
    katoNGH M T ρ hc q ≃ₗ[KatoLam] katoNATH M T ρ hc q :=
  { toAddEquiv := (katoNGHEquiv M T ρ hc q).toAddEquiv
    map_smul' := fun r x => (katoNGHEquiv M T ρ hc q).map_smul (katoFullEquiv r) x }

/-- **(12.2.1) transfers** between the literal and our natural objects. -/
theorem katoNG_kato1221_iff (hc : KatoContinuous T ρ) :
    Kato1221 (katoNGH M T ρ hc) ↔ Kato1221 (katoNATH M T ρ hc) :=
  ⟨katoNA_kato1221_of_equiv (fun q => katoNGHLamEquiv M T ρ hc q),
    katoNA_kato1221_of_equiv (fun q => (katoNGHLamEquiv M T ρ hc q).symm)⟩

/-- **(12.2.2) transfers** between the literal and our natural objects. -/
theorem katoNG_kato1222_iff (hc : KatoContinuous T ρ) (r : ℕ) :
    Kato1222 (katoNGH M T ρ hc) r ↔ Kato1222 (katoNATH M T ρ hc) r :=
  ⟨katoNA_kato1222_of_equiv (fun q => katoNGHLamEquiv M T ρ hc q),
    katoNA_kato1222_of_equiv (fun q => (katoNGHLamEquiv M T ρ hc q).symm)⟩

/-- **`KatoH2Torsion` transfers** between the literal and our natural objects. -/
theorem katoNG_h2Torsion_iff (hc : KatoContinuous T ρ) :
    KatoH2Torsion (katoNGH M T ρ hc) ↔ KatoH2Torsion (katoNATH M T ρ hc) :=
  ⟨katoNA_h2Torsion_of_equiv (fun q => katoNGHLamEquiv M T ρ hc q),
    katoNA_h2Torsion_of_equiv (fun q => (katoNGHLamEquiv M T ρ hc q).symm)⟩

/-- **(12.2.1), literal objects.** -/
def KatoNGProp1221 : Prop :=
  ∀ hT : KatoGlobalTHyp katoGTOmega T ρ, Kato1221 (katoNGH M T ρ hT.cont)

/-- **(12.2.2), literal objects**, rank `finrank_{ℤ₂} ker(1 + ρ c)`. -/
def KatoNGProp1222 (c : katoGTOmega ≃ₐ[ℚ] katoGTOmega) : Prop :=
  ∀ hT : KatoGlobalTHyp katoGTOmega T ρ,
    Kato1222 (katoNGH M T ρ hT.cont) (Module.finrank ℤ_[2] (LinearMap.ker (1 + ρ c)))

theorem katoNG_prop1221_iff : KatoNGProp1221 M T ρ ↔ KatoNAProp1221 M T ρ :=
  forall_congr' fun hT => katoNG_kato1221_iff M T ρ hT.cont

theorem katoNG_prop1222_iff (c : katoGTOmega ≃ₐ[ℚ] katoGTOmega) :
    KatoNGProp1222 M T ρ c ↔ KatoNAProp1222 M T ρ c :=
  forall_congr' fun hT => katoNG_kato1222_iff M T ρ hT.cont _

end FromT

end ZInQ.Manuscript.RC.KatoSupport
