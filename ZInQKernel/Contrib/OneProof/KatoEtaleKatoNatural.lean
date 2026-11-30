import ZInQKernel.Contrib.OneProof.KatoEtaleKatoObjects
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-! # Kato's natural action on his global objects

**(N1) Degree-0 check of the convention.** For a Galois cover `C : EtaleGaloisCover π Γ`
(`π : U' ⟶ U`) and the terminal étale `U`-scheme `W₀ = (U, 𝟙)`, the sections of `π_* π^{-1} F`
over `W₀` are the sections of `F` over `W₀ ×_U U' ≅ U'` (`katoNADegZeroIso`), and on them
`etaleGalSheafAct C γ` is the pullback along `act γ` (`katoNA_galSheafAct_degZero`). For the
cyclotomic covers `katoTowCoverFull n M` (`act σ = Spec (σ⁻¹)`):

* `katoNA_galSheafAct_degZero_tow`: `etaleGalSheafAct σ` is the pullback along `Spec (σ⁻¹)`;
* `katoNA_galSheafAct_degZero_tow_inv`: `etaleGalSheafAct σ⁻¹` is the pullback along `Spec σ`,
  i.e. transport of structure along `σ` (on points `P ↦ σ P`).

So the action `[σ] ↦ etaleGalSheafAct σ` used for `katoKOHMod` acts on degree-0 classes through
`σ⁻¹`, and Kato's natural action is `[σ] ↦ etaleGalSheafAct σ⁻¹`.

**Source and reading.** K. Kato, *p-adic Hodge theory and values of zeta functions of modular
forms*, Astérisque 295 (2004):

* (13.1.1), p. 225: "… and we regard P_ℓ(ℓ⁻¹σ_ℓ⁻¹) as an element of the group ring
  O_L[Gal(ℚ(ζ_m)/ℚ)] which acts naturally on H¹(ℤ[ζ_m, 1/p], T)", with "σ_ℓ is the arithmetic
  Frobenius of ℓ in Gal(ℚ(ζ_m)/ℚ)".
* Proof of Theorem 12.4 (2), p. 228: "For n ⩾ 0, H^q(ℤ[ζ_{p^n}, 1/p], T) ≃
  H^q(ℤ[1/p], T ⊗_{O_λ} O_λ[G_n]) where Gal(ℚ̄/ℚ) acts on the tensor product as follows :
  σ ∈ Gal(ℚ̄/ℚ) acts by σ ⊗ σ_n⁻¹ where σ_n denotes the canonical image of σ in G_n."
* Example 13.2, p. 225: P_ℓ(ℓ⁻¹σ_ℓ⁻¹) = 1 − σ_ℓ⁻¹, and the norm sends 1 − ζ_{mℓ} to
  (1 − ζ_m)(1 − σ_ℓ⁻¹(ζ_m))⁻¹: the group-ring element acts on Kummer classes by the field
  automorphism.

Kato never writes the action as a formula. Reading "acts naturally" as transport of structure
(`P ↦ σ P` in degree 0, i.e. `[σ] ↦ (Spec σ)^*`) is OUR reading, from the p. 228 convention and
Example 13.2; `katoNA_galSheafAct_degZero_tow_inv` is the check.

**(N2) The natural `Λ`-module.**

* `katoNAInv`: the involution `ι : [γ] ↦ [γ⁻¹]` of `Λ = fullIwasawaRing = lim ℤ/2^k[G_k]`
  (`katoNAInv_invol`, `katoNAInvEquiv`).
* `katoNAKatoG n m`: `γ ↦ etaleGalSheafAct (((deltaCChi n).symm γ)⁻¹)` on Kato's level (a monoid
  map since `G_n` is abelian), `katoNAKatoG_eq`: it is `katoKOKatoG` precomposed with inversion.
* `katoNAKatoPsi`: the `Λ`-action through `ℤ/2^m[G_n]`; `katoNAKatoPsi_eq`: it is
  `katoKOKatoPsi ∘ ι`; `katoNAKato_compat`: compatibility with corestriction and coefficient maps.
* `katoNAHMod`: Kato's global object with the natural action; `katoNAHModuleLam` through
  `katoFullEquiv`; `katoNAHModIso`: `katoNAHMod ≅ (restrictScalars ι).obj katoKOHMod`. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

universe u

section DegZero

variable {U' U : Scheme.{u}} {π : U' ⟶ U} [Etale π] {Γ : Type} [Group Γ] [Finite Γ]
  (C : EtaleGaloisCover π Γ)

variable (U) in
/-- The terminal étale `U`-scheme `W₀ = (U, 𝟙)`. -/
def katoNATerminal : U.Etale :=
  MorphismProperty.Over.mk ⊤ (𝟙 U) inferInstance

variable (π) in
/-- `U'` as an étale `U`-scheme, `(U', π)`. -/
def katoNACoverObj : U.Etale :=
  MorphismProperty.Over.mk ⊤ π ‹Etale π›

variable (π) in
/-- `U ×_U U' ≅ U'`, by the second projection. -/
def katoNAPullbackIso : pullback (𝟙 U) π ≅ U' where
  hom := pullback.snd (𝟙 U) π
  inv := pullback.lift π (𝟙 U') (by rw [Category.comp_id, Category.id_comp])
  hom_inv_id := pullback.hom_ext
    (by rw [Category.assoc, pullback.lift_fst, Category.id_comp, ← pullback.condition,
      Category.comp_id])
    (by rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp])
  inv_hom_id := pullback.lift_snd _ _ _

variable (π) in
/-- `W₀ ×_U U' ≅ U'` over `U`, by the second projection. -/
def katoNADegZeroIso :
    (etaleBaseChange π ⋙ etalePostcompose π).obj (katoNATerminal U) ≅ katoNACoverObj π :=
  MorphismProperty.Over.isoMk (katoNAPullbackIso π) rfl

/-- `act γ` as an endomorphism of `(U', π)` in `U.Etale`. -/
def katoNACoverAct (γ : Γ) : katoNACoverObj π ⟶ katoNACoverObj π :=
  MorphismProperty.Over.homMk (C.act γ) (C.act_comp γ) trivial

/-- Under `W₀ ×_U U' ≅ U'`, `1 ×_U act γ` is `act γ`. -/
theorem katoNA_galAct_degZero (γ : Γ) :
    (etaleGalAct C γ).app (katoNATerminal U) ≫ (katoNADegZeroIso π).hom =
      (katoNADegZeroIso π).hom ≫ katoNACoverAct C γ :=
  MorphismProperty.Over.Hom.ext (by
    change etaleGalActLeft C γ (katoNATerminal U) ≫ pullback.snd (𝟙 U) π =
      pullback.snd (𝟙 U) π ≫ C.act γ
    exact etaleGalActLeft_snd C γ (katoNATerminal U))

/-- **Degree-0 form of the action.** On sections over `W₀`, transported to sections of `F` over
`U'` by `W₀ ×_U U' ≅ U'`, `etaleGalSheafAct C γ` is the pullback along `act γ`. -/
theorem katoNA_galSheafAct_degZero (γ : Γ) (F : EtaleAb U) :
    F.obj.map (katoNADegZeroIso π).hom.op ≫
        (etaleGalSheafAct C γ F).hom.app (op (katoNATerminal U)) ≫
          F.obj.map (katoNADegZeroIso π).inv.op =
      F.obj.map (katoNACoverAct C γ).op := by
  have h : (katoNADegZeroIso π).inv ≫ (etaleGalAct C γ).app (katoNATerminal U) ≫
      (katoNADegZeroIso π).hom = katoNACoverAct C γ := by
    rw [katoNA_galAct_degZero, Iso.inv_hom_id_assoc]
  rw [etaleGalSheafAct_hom_app]
  change F.obj.map (katoNADegZeroIso π).hom.op ≫
      F.obj.map ((etaleGalAct C γ).app (katoNATerminal U)).op ≫
        F.obj.map (katoNADegZeroIso π).inv.op = _
  rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, Category.assoc, h]

end DegZero

section DegZeroTower

variable (n M : ℕ) [NeZero M]

/-- The action of the cyclotomic cover is `σ ↦ Spec (σ⁻¹)`. -/
theorem katoNA_towAct (σ : katoTowG n) :
    (katoTowCoverFull n M).act σ =
      Spec.map (CommRingCat.ofHom (katoTowLocAut (katoCyc_twoM_eq n M) σ⁻¹)) :=
  rfl

/-- `Spec σ` as an endomorphism of `(U_n, π_n)` in `U.Etale`. -/
def katoNASpecAut (σ : katoTowG n) : katoNACoverObj (katoTowPiU n M) ⟶ katoNACoverObj (katoTowPiU n M) :=
  katoNACoverAct (katoTowCoverFull n M) σ⁻¹

theorem katoNASpecAut_left (σ : katoTowG n) :
    (katoNASpecAut n M σ).left =
      Spec.map (CommRingCat.ofHom (katoTowLocAut (katoCyc_twoM_eq n M) σ)) := by
  change (katoTowCoverFull n M).act σ⁻¹ = _
  rw [katoNA_towAct, inv_inv]

theorem katoNACoverAct_tow_left (σ : katoTowG n) :
    (katoNACoverAct (katoTowCoverFull n M) σ).left =
      Spec.map (CommRingCat.ofHom (katoTowLocAut (katoCyc_twoM_eq n M) σ⁻¹)) :=
  rfl

/-- **(N1)** For the cyclotomic cover, on degree-0 sections over `U_n`, `etaleGalSheafAct σ` is the
pullback along `act σ`, whose underlying map is `Spec (σ⁻¹)` (`katoNACoverAct_tow_left`). -/
theorem katoNA_galSheafAct_degZero_tow (σ : katoTowG n) (F : EtaleAb (katoTowU M)) :
    F.obj.map (katoNADegZeroIso (katoTowPiU n M)).hom.op ≫
        (etaleGalSheafAct (katoTowCoverFull n M) σ F).hom.app (op (katoNATerminal (katoTowU M))) ≫
          F.obj.map (katoNADegZeroIso (katoTowPiU n M)).inv.op =
      F.obj.map (katoNACoverAct (katoTowCoverFull n M) σ).op :=
  katoNA_galSheafAct_degZero (katoTowCoverFull n M) σ F

/-- **(N1), natural action = `(Spec σ)^*`.** On degree-0 sections over `U_n`,
`etaleGalSheafAct σ⁻¹` is the pullback along `katoNASpecAut σ`, whose underlying map is `Spec σ`
(`katoTowLocAut σ`, `katoNASpecAut_left`): transport of
structure along `σ`, on points `P ↦ σ P`. -/
theorem katoNA_galSheafAct_degZero_tow_inv (σ : katoTowG n) (F : EtaleAb (katoTowU M)) :
    F.obj.map (katoNADegZeroIso (katoTowPiU n M)).hom.op ≫
        (etaleGalSheafAct (katoTowCoverFull n M) σ⁻¹ F).hom.app
          (op (katoNATerminal (katoTowU M))) ≫
          F.obj.map (katoNADegZeroIso (katoTowPiU n M)).inv.op =
      F.obj.map (katoNASpecAut n M σ).op :=
  katoNA_galSheafAct_degZero (katoTowCoverFull n M) σ⁻¹ F

end DegZeroTower

section Inv

/-- The involution `[γ] ↦ [γ⁻¹]` of `ℤ/2^k[G_k]` (`G_k` is commutative). -/
def katoNAInvLevel (k : ℕ) : fullLevel k →+* fullLevel k :=
  MonoidAlgebra.mapDomainRingHom (ZMod (2 ^ k)) (invMonoidHom : FullGroup k →* FullGroup k)

theorem katoNAInvLevel_single (k : ℕ) (a : FullGroup k) (r : ZMod (2 ^ k)) :
    katoNAInvLevel k (MonoidAlgebra.single a r) = MonoidAlgebra.single a⁻¹ r := by
  rw [katoNAInvLevel, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
  rfl

theorem katoNAInvLevel_invol (k : ℕ) (x : fullLevel k) : katoNAInvLevel k (katoNAInvLevel k x) = x := by
  rw [← RingHom.comp_apply, katoNAInvLevel, ← MonoidAlgebra.mapDomainRingHom_comp]
  have h : (invMonoidHom : FullGroup k →* FullGroup k).comp invMonoidHom = MonoidHom.id _ :=
    MonoidHom.ext fun a => inv_inv a
  rw [h, MonoidAlgebra.mapDomainRingHom_id]
  rfl

theorem katoNAInvLevel_trans (k : ℕ) :
    (fullTransition k).comp (katoNAInvLevel (k + 1)) = (katoNAInvLevel k).comp (fullTransition k) := by
  apply MonoidAlgebra.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, katoNAInvLevel_single, fullTransition_single, inv_one, map_one]
  · intro a
    simp only [RingHom.comp_apply, katoNAInvLevel_single, fullTransition_single, map_inv]

/-- **The involution `ι` of `Λ = fullIwasawaRing`**, levelwise `[γ] ↦ [γ⁻¹]`. -/
def katoNAInv : fullIwasawaRing →+* fullIwasawaRing :=
  (RingHom.pi fun k => (katoNAInvLevel k).comp (seqRingLimProj fullTransition k)).codRestrict
    (seqRingLim fullTransition) fun x k => by
      show fullTransition k (katoNAInvLevel (k + 1) ((x : ∀ k, fullLevel k) (k + 1))) =
        katoNAInvLevel k ((x : ∀ k, fullLevel k) k)
      rw [← RingHom.comp_apply, katoNAInvLevel_trans, RingHom.comp_apply, x.2 k]

theorem katoNAInv_apply_coe (x : fullIwasawaRing) (k : ℕ) :
    ((katoNAInv x : fullIwasawaRing) : ∀ k, fullLevel k) k =
      katoNAInvLevel k ((x : ∀ k, fullLevel k) k) :=
  rfl

theorem katoNAInv_invol (x : fullIwasawaRing) : katoNAInv (katoNAInv x) = x :=
  Subtype.ext (funext fun k => katoNAInvLevel_invol k _)

/-- `ι` as an (involutive) ring automorphism of `Λ`. -/
def katoNAInvEquiv : fullIwasawaRing ≃+* fullIwasawaRing :=
  RingEquiv.ofRingHom katoNAInv katoNAInv (RingHom.ext katoNAInv_invol)
    (RingHom.ext katoNAInv_invol)

theorem katoNAInvEquiv_apply (x : fullIwasawaRing) : katoNAInvEquiv x = katoNAInv x := rfl

/-- Inversion on `ℤ/2^m[G_n]`. -/
def katoNAInvNM (n m : ℕ) :
    MonoidAlgebra (ZMod (2 ^ m)) (FullGroup n) →+* MonoidAlgebra (ZMod (2 ^ m)) (FullGroup n) :=
  MonoidAlgebra.mapDomainRingHom (ZMod (2 ^ m)) (invMonoidHom : FullGroup n →* FullGroup n)

theorem katoNAInvNM_single (n m : ℕ) (a : FullGroup n) (r : ZMod (2 ^ m)) :
    katoNAInvNM n m (MonoidAlgebra.single a r) = MonoidAlgebra.single a⁻¹ r := by
  rw [katoNAInvNM, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
  rfl

theorem katoNARed_inv (k n m : ℕ) (hn : n ≤ k) (hm : m ≤ k) :
    (katoKORed k n m hn hm).comp (katoNAInvLevel k) = (katoNAInvNM n m).comp (katoKORed k n m hn hm) := by
  apply katoKO_ringHom_ext
  intro u r
  rw [RingHom.comp_apply, RingHom.comp_apply, katoNAInvLevel_single, katoKORed_single,
    katoKORed_single, katoNAInvNM_single, map_inv]

/-- The projections `Λ → ℤ/2^m[G_n]` intertwine `ι` with inversion. -/
theorem katoNATheta_inv (n m : ℕ) (l : fullIwasawaRing) :
    katoKOTheta n m (katoNAInv l) = katoNAInvNM n m (katoKOTheta n m l) := by
  rw [katoKOTheta, RingHom.comp_apply, RingHom.comp_apply]
  change katoKORed (max n m) n m (le_max_left n m) (le_max_right n m)
      (katoNAInvLevel (max n m) (seqRingLimProj fullTransition (max n m) l)) = _
  rw [← RingHom.comp_apply, katoNARed_inv, RingHom.comp_apply]

/-- The `ℤ/2^m[G]`-action of `g ∘ inv` is the action of `g` after inversion. -/
theorem katoNALevelAct_inv {G : Type} [CommGroup G] {X : Type u} [AddCommGroup X] (m : ℕ)
    (hX : ∀ x : X, (2 ^ m : ℕ) • x = 0) (g : G →* AddMonoid.End X) :
    katoKOLevelAct m hX (g.comp invMonoidHom) =
      (katoKOLevelAct m hX g).comp
        (MonoidAlgebra.mapDomainRingHom (ZMod (2 ^ m)) (invMonoidHom : G →* G)) := by
  apply MonoidAlgebra.ringHom_ext
  · intro r
    refine DFunLike.ext _ _ fun x => ?_
    rw [RingHom.comp_apply, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
      katoKOLevelAct_single, katoKOLevelAct_single]
    simp
  · intro a
    refine DFunLike.ext _ _ fun x => ?_
    rw [RingHom.comp_apply, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
      katoKOLevelAct_single, katoKOLevelAct_single]
    rfl

end Inv

variable (M : ℕ) [NeZero M] (q : ℕ)

section Objects

variable (A : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) (t : ∀ m, A (m + 1) ⟶ A m)

/-- **Kato's natural action of `G_n` on his level** `(n, m)`:
`γ ↦ etaleGalSheafAct (((deltaCChi n).symm γ)⁻¹)` transported by Shapiro on `Y`, i.e. `[σ]` acts by
transport of structure `(Spec σ)^*` (`katoNA_galSheafAct_degZero_tow_inv`). A monoid map since
`G_n` is abelian. -/
def katoNAKatoG (n m : ℕ) : FullGroup n →* AddMonoid.End (katoKOLevel M q A n m) :=
  katoKOConjHom (katoKOFull_comm n) (katoK16HqY ℚ M q)
    (fun γ => etaleGalSheafAct (katoTowCoverFull n M) ((deltaCChi n).symm γ)⁻¹
      ((katoKOSheaf M).obj (A m)))
    (by rw [map_one, inv_one, etaleGalSheafAct_one])
    (fun x y => by rw [mul_comm x y, map_mul, mul_inv_rev, etaleGalSheafAct_mul])
    (katoKOPhi M q n ((katoKOSheaf M).obj (A m)))

theorem katoNAKatoG_apply (n m : ℕ) (γ : FullGroup n) (x : katoKOLevel M q A n m) :
    katoNAKatoG M q A n m γ x =
      (katoKOActK M q n ((deltaCChi n).symm γ)⁻¹ ((katoKOSheaf M).obj (A m))).hom x :=
  rfl

/-- The natural action is `katoKOKatoG` precomposed with inversion. -/
theorem katoNAKatoG_eq (n m : ℕ) :
    katoNAKatoG M q A n m = (katoKOKatoG M q A n m).comp invMonoidHom := by
  refine MonoidHom.ext fun γ => DFunLike.ext _ _ fun x => ?_
  rw [katoNAKatoG_apply, MonoidHom.comp_apply, katoKOKatoG_apply, invMonoidHom_apply, map_inv]

variable {A} (hA : ∀ m (x : (A m).obj.V), (2 ^ m : ℕ) • x = 0)

/-- **The natural `Λ`-action on Kato's levels**, through `ℤ/2^m[G_n]`. -/
def katoNAKatoPsi : ∀ n m, fullIwasawaRing →+* AddMonoid.End (katoKOLevel M q A n m) :=
  katoKOPsi (katoKOLevel_torsion M q hA) (katoNAKatoG M q A)

/-- The natural `Λ`-action is the old one after `ι`. -/
theorem katoNAKatoPsi_eq (n m : ℕ) (l : fullIwasawaRing) :
    katoNAKatoPsi M q hA n m l = katoKOKatoPsi M q hA n m (katoNAInv l) := by
  rw [katoNAKatoPsi, katoKOKatoPsi, katoKOPsi, katoKOPsi, RingHom.comp_apply, RingHom.comp_apply,
    katoNATheta_inv, katoNAKatoG_eq, katoNALevelAct_inv]
  rfl

/-- **Compatibility of the natural action** with corestriction and coefficient maps (from
`katoKOKato_compat` through `ι`). -/
theorem katoNAKato_compat :
    KatoKOCompat (katoKOTn M q A) (katoKOTm M q A t) (katoNAKatoPsi M q hA) :=
  ⟨fun n m l x => by
    rw [katoNAKatoPsi_eq, katoNAKatoPsi_eq]
    exact (katoKOKato_compat M q t hA).1 n m _ x,
   fun n m l x => by
    rw [katoNAKatoPsi_eq, katoNAKatoPsi_eq]
    exact (katoKOKato_compat M q t hA).2 n m _ x⟩

/-- **(N2) Kato's global object with the natural action**,
`lim_n lim_m H^q(Y_n, j_{n*} π_n^{-1} F̃_m)` as a `Λ`-module, `[σ]` acting by `(Spec σ)^*`. -/
def katoNAHMod : ModuleCat.{0} fullIwasawaRing := katoKODblMod (katoNAKato_compat M q t hA)

/-- The natural global object as a `KatoLam`-module through `katoFullEquiv`. -/
abbrev katoNAHModuleLam : Module KatoLam (katoNAHMod M q t hA) :=
  Module.compHom (katoNAHMod M q t hA) katoFullEquiv.toRingHom

theorem katoNAHMod_smul_coe (l : fullIwasawaRing) (x : katoNAHMod M q t hA) (n m : ℕ) :
    ((l • x : katoNAHMod M q t hA) : katoKOH M q A t).1 n m =
      katoKOKatoPsi M q hA n m (katoNAInv l) ((x : katoKOH M q A t).1 n m) :=
  katoNAKatoPsi_eq M q hA n m l ▸ rfl

/-- The identity of underlying groups, `katoNAHMod ≃ (restrictScalars ι).obj katoKOHMod`. -/
def katoNAHModEquiv :
    katoNAHMod M q t hA ≃ₗ[fullIwasawaRing]
      (ModuleCat.restrictScalars katoNAInv).obj (katoKOHMod M q t hA) where
  toFun x := (x : katoKOH M q A t)
  invFun x := (x : katoKOH M q A t)
  map_add' _ _ := rfl
  map_smul' l x := Subtype.ext (funext fun n => funext fun m =>
    katoNAHMod_smul_coe M q t hA l x n m)
  left_inv _ := rfl
  right_inv _ := rfl

/-- **(N2) The natural module is the restriction of scalars of `katoKOHMod` along `ι`.** -/
def katoNAHModIso :
    katoNAHMod M q t hA ≅ (ModuleCat.restrictScalars katoNAInv).obj (katoKOHMod M q t hA) :=
  (katoNAHModEquiv M q t hA).toModuleIso

theorem katoNAHModIso_hom_apply (x : katoNAHMod M q t hA) :
    ((katoNAHModIso M q t hA).hom.hom x : katoKOH M q A t) = (x : katoKOH M q A t) :=
  rfl

/-- The identity of underlying groups `katoKOHMod ≃ katoNAHMod`. -/
def katoNAHModAddEquiv : katoKOHMod M q t hA ≃+ katoNAHMod M q t hA :=
  (katoNAHModEquiv M q t hA).symm.toAddEquiv

/-- Under the identity of underlying groups, `l` acts on `katoKOHMod` as `ι l` on `katoNAHMod`. -/
theorem katoNAHModAddEquiv_smul (l : fullIwasawaRing) (x : katoKOHMod M q t hA) :
    katoNAHModAddEquiv M q t hA (l • x) = katoNAInv l • katoNAHModAddEquiv M q t hA x := by
  have h := (katoNAHModEquiv M q t hA).symm.map_smul (katoNAInv l)
    (show (ModuleCat.restrictScalars katoNAInv).obj (katoKOHMod M q t hA) from x)
  rw [ModuleCat.restrictScalars.smul_def, katoNAInv_invol] at h
  exact h

end Objects

end ZInQ.Manuscript.RC.KatoSupport
