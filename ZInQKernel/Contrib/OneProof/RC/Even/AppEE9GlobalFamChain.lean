import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9GlobalFamModel
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9GlobalKC2
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9KC2
import ZInQKernel.Contrib.OneProof.K16KatoLocTwist
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9BLam

/-!
# ELLIOT E9, (G-c): the family-level transport specializes to lane (a)'s chain at `x`

For the model's data (lane (e)'s descents, lane (a)'s coefficient map), the `x`-specialization `towSpec` of the
family-level transport `e9FamTransport` (file 4) of a family class `y` is, at level `k`, the comparison with
continuous cohomology of lane (a)'s chain class `e9ChainLev k (w k)` (file 5), where `w k` is `y`'s Kato entry at
`(k+1, k+1)` (**`e9FamTransport_towSpec`**, PROVED). In lane (b)'s `ℤ`-form (`ofDiscreteModule ℤ`, `posTrCoeffZ`,
`towCohTr`; the identification with the `discModToTopRep` form is definitional): **`e9KC4aZ`** (the transport, levelwise),
**`e9KC4aZ_compat`** (compatible under `towCohTr`) and **`e9FamTransport_towSpecZ`** / **`e9KC4a_model_towSpecZ`** (the
chain formula, at any family class and at lane (b)'s `katoFamClassDy`).

The proof is `e9ExtCont`'s naturality in the coefficient, associativity of `Ext` composition with degree-zero
classes, and the levelwise formulas: KC4a's diagonal route is `katoKOE` at `(k+1, k+1)` (by definition), and `f₁` of
the transport is lane (a)'s `e9F1` at degree one.

**The entries of the `x`-constituent** (**`e9FamSpec_entry`**, PROVED): the `(n, m)` entry of the `ε_x`-specialization of
a family class (`katoNATHMap (famSpec (sgnChar x))`, Kato's tower isomorphism, the character cast) is `katoKOKatoMap` of
lane (a)'s `e9FamSpecAOf` at the `(n, m)` entry of the family class.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.GaloisPT ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.EtaleGaloisComparison
  ZInQ.Contrib.MilneII29Printed ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.K16CoeffSheaf
  ZInQ.Manuscript.RC.IwasawaLimit

section Generic

variable {M : ℕ}

/-- **`e9ExtCont⁻¹` is natural in the coefficient** (PROVED, from the six-term lane's `e9ExtCont_naturality`). -/
theorem e9ExtCont_symm_map {N N' : DiscreteModCat (GS (k16S M))} (f : N ⟶ N')
    (z : continuousCohomology 1 ((discModToTopRep (GS (k16S M))).obj N)) :
    (e9ExtCont N').symm (ContinuousCohomology.map (ContinuousMonoidHom.id (GS (k16S M)))
        ((discModToTopRep (GS (k16S M))).map f) 1 z) =
      ((e9ExtCont N).symm z).comp (Ext.mk₀ f) (add_zero 1) := by
  apply (e9ExtCont N').injective
  rw [AddEquiv.apply_symm_apply, e9ExtCont_naturality, AddEquiv.apply_symm_apply]

end Generic

section Chain

variable {M nb : ℕ} [NeZero M] {D : PosTowerData (k16S M) nb} {E : WeierstrassCurve ℚ} [E.IsElliptic]
  {χ₀ : Gal(katoGTOmega/ℚ) →* ℤˣ} (hχ₀ : IsOpen (χ₀.ker : Set Gal(katoGTOmega/ℚ)))
  {ψ : Gal(katoGTOmega/ℚ) →* Multiplicative (Fin nb → ZMod 2)} (hψ : IsOpen (ψ.ker : Set Gal(katoGTOmega/ℚ)))
  (F : E9FamLink D E χ₀ ψ)
  (hB : ∀ N : DiscreteModCat (GS (k16S M)), EtaleGaloisCqBij M (etaleGaloisExactE M) N 1)
  (x : Fin nb → ZMod 2)

/-- Lane (a)'s chain at level `k`, unfolded at the model's descent (PROVED, by definition). -/
theorem e9ChainLev_eq_model (k : ℕ)
    (w : katoKOLevel M 1 (fun m => katoNATA (famTate nb E) (famRep χ₀ ψ) (famRep_cont χ₀ hχ₀ ψ hψ) m) (k + 1) (k + 1)) :
    e9ChainLev x (famRep_cont χ₀ hχ₀ ψ hψ) F hB k w =
      (e9Cmp hB (e9ModelDesc F hχ₀ hψ k)
        (e9F₁ (famDiagA (E' := E) χ₀ hχ₀ ψ hψ k) (katoKOE M 1
          (fun m => katoNATA (famTate nb E) (famRep χ₀ ψ) (famRep_cont χ₀ hχ₀ ψ hψ) m) (k + 1) (k + 1) w))).comp
        (Ext.mk₀ (e9CoeffMap F k ≫ towSpecMap D x k)) (add_zero 1) :=
  rfl

/-- Lane (a)'s chain on the Kato entry of a family class is the chain on KC4a's diagonal route (PROVED). -/
theorem e9ChainLev_eq_route (k : ℕ) (y : katoNATH M (famTate nb E) (famRep χ₀ ψ) (famRep_cont χ₀ hχ₀ ψ hψ) 1) :
    e9ChainLev x (famRep_cont χ₀ hχ₀ ψ hψ) F hB k
        ((y : katoKOH M 1 (katoNATA (famTate nb E) (famRep χ₀ ψ) (famRep_cont χ₀ hχ₀ ψ hψ))
          (katoNATτ (famTate nb E) (famRep χ₀ ψ) (famRep_cont χ₀ hχ₀ ψ hψ))).1 (k + 1) (k + 1)) =
      (e9Cmp hB (e9ModelDesc F hχ₀ hψ k)
        (e9F₁ (famDiagA (E' := E) χ₀ hχ₀ ψ hψ k) ((famRouteDiag M χ₀ hχ₀ ψ hψ y).1 k))).comp
        (Ext.mk₀ (e9CoeffMap F k ≫ towSpecMap D x k)) (add_zero 1) := by
  rw [e9ChainLev_eq_model]
  exact congrArg (fun z => (e9Cmp hB (e9ModelDesc F hχ₀ hψ k) (e9F₁ (famDiagA (E' := E) χ₀ hχ₀ ψ hψ k) z)).comp
    (Ext.mk₀ (e9CoeffMap F k ≫ towSpecMap D x k)) (add_zero 1))
    (katoNATRouteDiag_apply M (famTate nb E) (famRep χ₀ ψ) (famRep_cont χ₀ hχ₀ ψ hψ) y k).symm

/-- **The `x`-specialization of the family-level transport is lane (a)'s chain**, in `Ext¹` (PROVED). -/
theorem e9FamTransport_towSpec_ext (y : katoNATH M (famTate nb E) (famRep χ₀ ψ) (famRep_cont χ₀ hχ₀ ψ hψ) 1)
    (k : ℕ) :
    ((e9ExtCont (towMDisc D k)).symm
        ((e9FamTransport χ₀ hχ₀ ψ hψ M hB (e9ModelDesc F hχ₀ hψ) (e9ModelDescHom F hχ₀ hψ)
          (B := towMDisc D) (towMuDisc D) (e9CoeffMap F) (e9ModelDescHom_coeff F hχ₀ hψ) y).1 k)).comp
        (Ext.mk₀ (towSpecMap D x k)) (add_zero 1) =
      e9ChainLev x (famRep_cont χ₀ hχ₀ ψ hψ) F hB k
        ((y : katoKOH M 1 (katoNATA (famTate nb E) (famRep χ₀ ψ) (famRep_cont χ₀ hχ₀ ψ hψ))
          (katoNATτ (famTate nb E) (famRep χ₀ ψ) (famRep_cont χ₀ hχ₀ ψ hψ))).1 (k + 1) (k + 1)) := by
  have h1 := e9FamTransport_apply' χ₀ hχ₀ ψ hψ M hB (e9ModelDesc F hχ₀ hψ) (e9ModelDescHom F hχ₀ hψ)
    (B := towMDisc D) (towMuDisc D) (e9CoeffMap F) (e9ModelDescHom_coeff F hχ₀ hψ) y k
  rw [e9ChainLev_eq_route hχ₀ hψ F hB x k y]
  refine (congrArg (fun z => ((e9ExtCont (towMDisc D k)).symm z).comp (Ext.mk₀ (towSpecMap D x k)) (add_zero 1))
    h1).trans ?_
  refine (congrArg (fun z => z.comp (Ext.mk₀ (towSpecMap D x k)) (add_zero 1))
    ((e9ExtCont (towMDisc D k)).symm_apply_apply _)).trans ?_
  refine (Ext.comp_assoc_of_third_deg_zero _ _ _ _).trans ?_
  exact congrArg (fun z => Ext.comp _ z (add_zero 1)) (Ext.mk₀_comp_mk₀ _ _)

/-- **The `x`-specialization of the family-level transport is lane (a)'s chain**, in `H¹_cts` read back in `Ext¹`
(PROVED): lane (e)'s levelwise chain formula. -/
theorem e9FamTransport_towSpec (y : katoNATH M (famTate nb E) (famRep χ₀ ψ) (famRep_cont χ₀ hχ₀ ψ hψ) 1)
    (k : ℕ) :
    (e9ExtCont (towMxDisc D x k)).symm (ContinuousCohomology.map (ContinuousMonoidHom.id (GS (k16S M)))
        ((discModToTopRep (GS (k16S M))).map (towSpecMap D x k)) 1
        ((e9FamTransport χ₀ hχ₀ ψ hψ M hB (e9ModelDesc F hχ₀ hψ) (e9ModelDescHom F hχ₀ hψ)
          (B := towMDisc D) (towMuDisc D) (e9CoeffMap F) (e9ModelDescHom_coeff F hχ₀ hψ) y).1 k)) =
      e9ChainLev x (famRep_cont χ₀ hχ₀ ψ hψ) F hB k
        ((y : katoKOH M 1 (katoNATA (famTate nb E) (famRep χ₀ ψ) (famRep_cont χ₀ hχ₀ ψ hψ))
          (katoNATτ (famTate nb E) (famRep χ₀ ψ) (famRep_cont χ₀ hχ₀ ψ hψ))).1 (k + 1) (k + 1)) :=
  (e9ExtCont_symm_map (towSpecMap D x k) _).trans (e9FamTransport_towSpec_ext hχ₀ hψ F hB x y k)

end Chain

section YSide

variable {M nb : ℕ} [NeZero M] {E : WeierstrassCurve ℚ} [E.IsElliptic]
  {χ₀ : Gal(katoGTOmega/ℚ) →* ℤˣ} {ψ : Gal(katoGTOmega/ℚ) →* Multiplicative (Fin nb → ZMod 2)}
  (x : Fin nb → ZMod 2) (hc : KatoContinuous (famTate nb E) (famRep χ₀ ψ))

/-- `katoKOKatoMap` of a composite of coefficient maps (PROVED, functoriality). -/
theorem katoKOKatoMap_sheaf_comp {X Y Z : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)} (a : X ⟶ Y) (b : Y ⟶ Z)
    (n : ℕ) (u : katoKOKatoObj M 1 n ((katoKOSheaf M).obj X)) :
    (katoKOKatoMap M 1 n ((katoKOSheaf M).map (a ≫ b))).hom u =
      (katoKOKatoMap M 1 n ((katoKOSheaf M).map b)).hom ((katoKOKatoMap M 1 n ((katoKOSheaf M).map a)).hom u) := by
  simp only [katoKOKatoMap, Functor.map_comp]
  rfl

omit [E.IsElliptic] in
/-- `𝐇¹(φ)` levelwise (PROVED, `katoNAHModMap_lvl`). -/
theorem e9NATHMap_lvl {T T' : Type} [AddCommGroup T] [Module ℤ_[2] T] [AddCommGroup T'] [Module ℤ_[2] T']
    {ρ : Gal(katoGTOmega/ℚ) →* (T →ₗ[ℤ_[2]] T)} {ρ' : Gal(katoGTOmega/ℚ) →* (T' →ₗ[ℤ_[2]] T')}
    (hc₁ : KatoContinuous T ρ) (hc₂ : KatoContinuous T' ρ') {φ : T →ₗ[ℤ_[2]] T'} (hφ : KatoEquivariant φ ρ ρ')
    (z : katoNATH M T ρ hc₁ 1) (n m : ℕ) :
    ((katoNATHMap M hc₁ hc₂ hφ 1 z : katoNATH M T' ρ' hc₂ 1) :
        katoKOH M 1 (katoNATA T' ρ' hc₂) (katoNATτ T' ρ' hc₂)).1 n m =
      (katoKOKatoMap M 1 n ((katoKOSheaf M).map (katoNATAHom hc₁ hc₂ hφ m))).hom
        ((z : katoKOH M 1 (katoNATA T ρ hc₁) (katoNATτ T ρ hc₁)).1 n m) :=
  katoNAHModMap_lvl M 1 _ _ _ z n m

/-- Kato's tower isomorphism levelwise (PROVED, `katoNAHModIsoOfTower_lvl`). -/
theorem e9TwTowerIso_lvl {χ : Gal(katoGTOmega/ℚ) →* ℤˣ} (hχ : IsOpen (χ.ker : Set Gal(katoGTOmega/ℚ)))
    (w : katoNATH M (ellTate E katoGTOmega) (katoRTTwistRep E χ) (katoRTTwistRep_cont χ hχ) 1) (n m : ℕ) :
    (((katoTwTowerIso M χ hχ).hom.hom w : katoNAHMod M 1 (concτA E χ hχ) (katoGL_concA_tors E χ hχ)) :
        katoKOH M 1 (concA E χ hχ) (concτA E χ hχ)).1 n m =
      (katoKOKatoMap M 1 n ((katoKOSheaf M).map
        (katoNATowerIso E χ hχ (ellTate E Qb) (katoRTTwistRep E χ) (katoRTLevelEquiv E χ hχ)
          (katoRTLevelEquiv_equivariant E χ hχ) (katoRTTwistRep_cont χ hχ) m).hom)).hom
        ((w : katoKOH M 1 (katoNATA (ellTate E katoGTOmega) (katoRTTwistRep E χ) (katoRTTwistRep_cont χ hχ))
          (katoNATτ (ellTate E katoGTOmega) (katoRTTwistRep E χ) (katoRTTwistRep_cont χ hχ))).1 n m) :=
  katoNAHModIsoOfTower_lvl M 1 _ _ _ _ w n m

/-- **The entries of the `x`-constituent of a family class are the specializations of its entries** (PROVED):
the `(n, m)` entry of the transported `ε_x`-specialization (`katoNATHMap (famSpec (sgnChar x))`, then Kato's
tower isomorphism, then the cast to a character `χ = χ₀ · (sgnChar x ∘ ψ)`) is `katoKOKatoMap` of lane (a)'s
`e9FamSpecAOf` at the `(n, m)` entry of the family class. -/
theorem e9FamSpec_entry {χ : Gal(katoGTOmega/ℚ) →* ℤˣ} (heq : χ = χ₀ * (sgnChar x).comp ψ)
    (hχ : IsOpen (χ.ker : Set Gal(katoGTOmega/ℚ)))
    (hχ' : IsOpen ((χ₀ * (sgnChar x).comp ψ).ker : Set Gal(katoGTOmega/ℚ)))
    (z : katoNATH M (famTate nb E) (famRep χ₀ ψ) hc 1) (n m : ℕ) :
    ((katoNAHModAddEquiv M 1 (concτA E χ hχ) (katoGL_concA_tors E χ hχ)).symm
        (katoNAHCast heq.symm ((katoTwTowerIso M _ hχ').hom.hom
          (katoNATHMap M hc (katoRTTwistRep_cont _ hχ') (famSpec_equivariant (sgnChar x) χ₀ ψ) 1 z)))).1 n m =
      (katoKOKatoMap M 1 n ((katoKOSheaf M).map (e9FamSpecAOf x hc heq hχ m))).hom
        ((z : katoKOH M 1 (katoNATA (famTate nb E) (famRep χ₀ ψ) hc)
          (katoNATτ (famTate nb E) (famRep χ₀ ψ) hc)).1 n m) := by
  subst heq
  refine (e9TwTowerIso_lvl hχ' _ n m).trans ?_
  refine (congrArg (katoKOKatoMap M 1 n ((katoKOSheaf M).map _)).hom
    (e9NATHMap_lvl hc (katoRTTwistRep_cont _ hχ') (famSpec_equivariant (sgnChar x) χ₀ ψ) z n m)).trans ?_
  exact (katoKOKatoMap_sheaf_comp _ _ n _).symm

end YSide

section ZForm

attribute [local instance] PosTowerData.instAddCommGroup PosTowerData.instModule PosTowerData.instTopologicalSpace
  PosTowerData.instDiscreteTopology PosTowerData.instDistribMulAction PosTowerData.instSMulCommClass
  PosTowerData.instContinuousSMul PosTowerData.instFinite TwTensor.instAddCommGroup TwTensor.instModule
  TwTensor.instModuleRight TwTensor.instTopologicalSpace TwTensor.instDiscreteTopology
  TwTensor.instContinuousSMulRight TwTensor.instFinite TwTensor.instDistribMulAction TwTensor.instSMulCommClass
  fact_one_lt_two_pow towRTop discreteTopology_towR finite_cycLevel finite_towR isLocalRing_towR

variable {M nb : ℕ} [NeZero M] {D : PosTowerData (k16S M) nb} {E : WeierstrassCurve ℚ} [E.IsElliptic]
  {χ₀ : Gal(katoGTOmega/ℚ) →* ℤˣ} (hχ₀ : IsOpen (χ₀.ker : Set Gal(katoGTOmega/ℚ)))
  {ψ : Gal(katoGTOmega/ℚ) →* Multiplicative (Fin nb → ZMod 2)} (hψ : IsOpen (ψ.ker : Set Gal(katoGTOmega/ℚ)))
  (F : E9FamLink D E χ₀ ψ)
  (hB : ∀ N : DiscreteModCat (GS (k16S M)), EtaleGaloisCqBij M (etaleGaloisExactE M) N 1)
  (x : Fin nb → ZMod 2)

/-- **KC4a's family-level transport at level `k`, in lane (b)'s `ℤ`-form** (a definition; the `discModToTopRep` form of
`towMDisc D k` is definitionally `ofDiscreteModule ℤ (GS S) (towM D k)`). -/
def e9KC4aZ (y : katoNATH M (famTate nb E) (famRep χ₀ ψ) (famRep_cont χ₀ hχ₀ ψ hψ) 1) (k : ℕ) :
    ↑((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj
      (continuousCohomology 1 (TauCeti.ofDiscreteModule ℤ (GS (k16S M)) (towM D k)))) :=
  (e9FamTransport χ₀ hχ₀ ψ hψ M hB (e9ModelDesc F hχ₀ hψ) (e9ModelDescHom F hχ₀ hψ)
    (B := towMDisc D) (towMuDisc D) (e9CoeffMap F) (e9ModelDescHom_coeff F hχ₀ hψ) y).1 k

/-- **The `ℤ`-form transport is compatible under lane (b)'s `towCohTr`** (PROVED: `e9ContSeq`'s compatibility). -/
theorem e9KC4aZ_compat (y : katoNATH M (famTate nb E) (famRep χ₀ ψ) (famRep_cont χ₀ hχ₀ ψ hψ) 1) (k : ℕ) :
    towCohTr k (e9KC4aZ hχ₀ hψ F hB y (k + 1)) = e9KC4aZ hχ₀ hψ F hB y k :=
  (e9FamTransport χ₀ hχ₀ ψ hψ M hB (e9ModelDesc F hχ₀ hψ) (e9ModelDescHom F hχ₀ hψ)
    (B := towMDisc D) (towMuDisc D) (e9CoeffMap F) (e9ModelDescHom_coeff F hχ₀ hψ) y).2 k

/-- **(G-c) in lane (e)'s `hb₀` form** (PROVED: `e9FamTransport_towSpec`, the `ℤ`-form being definitional). -/
theorem e9FamTransport_towSpecZ (y : katoNATH M (famTate nb E) (famRep χ₀ ψ) (famRep_cont χ₀ hχ₀ ψ hψ) 1)
    (k : ℕ) :
    (e9ExtCont (towMxDisc D x k)).symm (((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map
        (ContinuousCohomology.map (ContinuousMonoidHom.id (GS (k16S M)))
          (posTrCoeffZ (towSpec D x k) (towSpec_gsmul D x k)) 1)).hom (e9KC4aZ hχ₀ hψ F hB y k)) =
      e9ChainLev x (famRep_cont χ₀ hχ₀ ψ hψ) F hB k
        ((y : katoKOH M 1 (katoNATA (famTate nb E) (famRep χ₀ ψ) (famRep_cont χ₀ hχ₀ ψ hψ))
          (katoNATτ (famTate nb E) (famRep χ₀ ψ) (famRep_cont χ₀ hχ₀ ψ hψ))).1 (k + 1) (k + 1)) :=
  e9FamTransport_towSpec hχ₀ hψ F hB x y k

end ZForm

section ZFormModel

open ZInQ.Contrib.K16KatoModular

attribute [local instance] PosTowerData.instAddCommGroup PosTowerData.instModule PosTowerData.instTopologicalSpace
  PosTowerData.instDiscreteTopology PosTowerData.instDistribMulAction PosTowerData.instSMulCommClass
  PosTowerData.instContinuousSMul PosTowerData.instFinite TwTensor.instAddCommGroup TwTensor.instModule
  TwTensor.instModuleRight TwTensor.instTopologicalSpace TwTensor.instDiscreteTopology
  TwTensor.instContinuousSMulRight TwTensor.instFinite TwTensor.instDistribMulAction TwTensor.instSMulCommClass
  fact_one_lt_two_pow towRTop discreteTopology_towR finite_cycLevel finite_towR isLocalRing_towR
  KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ KatoNewformRep.tower KatoNewformRep.fin

/-- **(G-c) at `e9KC4a_model`'s output, in lane (e)'s `hb₀` form** (PROVED): with `vZ k := e9KC4aZ … (katoFamClassDy …) k`
(compatible under `towCohTr`, `e9KC4aZ_compat`) and `wK k` the `(k+1, k+1)` Kato entry of lane (b)'s `katoFamClassDy`. -/
theorem e9KC4a_model_towSpecZ {nb : ℕ} {E : WeierstrassCurve ℚ} [E.IsElliptic] {W : KatoNewformRep E} {M : ℕ} [NeZero M]
    {D : PosTowerData (k16S M) nb} (Z : KatoZetaData W M) (Dlev : ℕ+)
    (ψo : (ZMod Dlev)ˣ →* ℤˣ) (ψG : (ZMod Dlev)ˣ →* Multiplicative (Fin nb → ZMod 2))
    (χo : Gal(katoGTOmega/ℚ) →* ℤˣ) (hχo : IsOpen (χo.ker : Set Gal(katoGTOmega/ℚ)))
    (ψ : Gal(katoGTOmega/ℚ) →* Multiplicative (Fin nb → ZMod 2)) (hψ : IsOpen (ψ.ker : Set Gal(katoGTOmega/ℚ)))
    (hfo : ∀ σ, χo σ = ψo (katoCycD Dlev σ)) (hfG : ∀ σ, ψ σ = ψG (katoCycD Dlev σ)) (ψ₂ : FullGroup 1 →* ℤˣ)
    (hχ : IsOpen ((χo * katoDyChar ψ₂).ker : Set Gal(katoGTOmega/ℚ)))
    (hB : ∀ N : DiscreteModCat (GS (k16S M)), EtaleGaloisCqBij M (etaleGaloisExactE M) N 1)
    (F : E9FamLink D E (χo * katoDyChar ψ₂) ψ) (x : Fin nb → ZMod 2) (k : ℕ) :
    (e9ExtCont (towMxDisc D x k)).symm (((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map
        (ContinuousCohomology.map (ContinuousMonoidHom.id (GS (k16S M)))
          (posTrCoeffZ (towSpec D x k) (towSpec_gsmul D x k)) 1)).hom
        (e9KC4aZ hχ hψ F hB (katoFamClassDy Z Dlev ψo ψG χo hχo ψ hψ hfo hfG ψ₂ hχ) k)) =
      e9ChainLev x (famRep_cont (χo * katoDyChar ψ₂) hχ ψ hψ) F hB k
        (((katoFamClassDy Z Dlev ψo ψG χo hχo ψ hψ hfo hfG ψ₂ hχ : katoNATH M (famTate nb E)
            (famRep (χo * katoDyChar ψ₂) ψ) (famRep_cont (χo * katoDyChar ψ₂) hχ ψ hψ) 1) :
          katoKOH M 1 (katoNATA (famTate nb E) (famRep (χo * katoDyChar ψ₂) ψ) (famRep_cont (χo * katoDyChar ψ₂) hχ ψ hψ))
            (katoNATτ (famTate nb E) (famRep (χo * katoDyChar ψ₂) ψ)
              (famRep_cont (χo * katoDyChar ψ₂) hχ ψ hψ))).1 (k + 1) (k + 1)) :=
  e9FamTransport_towSpecZ hχ hψ F hB x _ k

end ZFormModel

end ZInQ.Manuscript.RC.Even.AppE
