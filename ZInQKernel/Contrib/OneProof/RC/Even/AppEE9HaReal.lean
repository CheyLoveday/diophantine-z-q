import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9Sigma0Asm
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9Ha
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosTowRealA

/-!
# `ha` for `hcen` at the real class (PROVED): the real family at the root and its `coneA` image

Setting as `AppEE9Sigma0Asm` (the `σ₀` comparison at a root `s` of `h_x`), plus `hR : RealSplit`.

* `haExtZero_extMap`: naturality of the degree-zero identification `Ext⁰(ℤ, −) ≃ (−)^G`;
* `haCohToPosDegreeZero` (with `haZeroIsoInvCoeffMap`, `haCoeffMapDegreeZeroClass`): the boundary of
  the positive complex commutes with coefficient maps on degree-zero classes;
* **(A) `haT₀`**: the real family in `sysHR 0 = H⁰(H_ℝ, E^{(h_x)}[2^∞])`, with level `k + 1`
  the class of the twist (at `s`) of `e⁺_k` (`haT₀_succ`, `haLevel`, `haVal`), level `0` its
  transition;
* **(C) `haReal_level`**: at level `k + 1`, `sigmaAdd1` of the central class of `aΛ`
  (`Mo.realA hR`) is the positive-complex boundary of `t₀`; **`haReal`**: in limit form,
  `sigmaE1 (central class of aΛ) = coneA (t₀)`.

Two declarations carry `set_option maxRecDepth 650` (625 fails): the defeq of `sigmaE1` with
`sysQPosEquiv.symm ∘ sigmaAdd1`, and of `centralSpec x` with `towCentral x`.
-/

noncomputable section

open CategoryTheory ZInQ.Manuscript.RC.Even ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53
  ZInQ.Contrib.HochschildSerre ZInQ.Contrib.MilneII29Printed ZInQ.Contrib.TopDegreeDescent

namespace ZInQ.Manuscript.RC.Even.AppE

section ExtZero

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [HasExt.{0} (DiscMod G)]

/-- **Naturality of the degree-zero identification** (PROVED): `Ext⁰(ℤ, f)` is `f` on invariant
values. -/
theorem haExtZero_extMap {M N : DiscMod G} (f : M ⟶ N) (t : Abelian.Ext.{0} (trivialZDisc G) M 0) :
    (extZeroAddEquivInvariants G N (extMap (trivialZDisc G) 0 f t) : N.obj.V) =
      f.hom.hom.hom (extZeroAddEquivInvariants G M t : M.obj.V) := by
  obtain ⟨φ, rfl⟩ : ∃ φ, Abelian.Ext.mk₀ φ = t := ⟨_, Abelian.Ext.mk₀_addEquiv₀_apply t⟩
  have h0 : ∀ {X Y : DiscMod G} (ψ : X ⟶ Y), Abelian.Ext.addEquiv₀ (Abelian.Ext.mk₀ ψ) = ψ :=
    fun ψ =>
    (Abelian.Ext.mk₀_bijective _ _).1 (Abelian.Ext.mk₀_addEquiv₀_apply (Abelian.Ext.mk₀ ψ))
  rw [extMap_apply, Abelian.Ext.mk₀_comp_mk₀]
  change ((coyonedaTrivialIsoInvariantsTop G).app N).hom.hom
      (Abelian.Ext.addEquiv₀ (Abelian.Ext.mk₀ (φ ≫ f))) =
    f.hom.hom.hom (((coyonedaTrivialIsoInvariantsTop G).app M).hom.hom
      (Abelian.Ext.addEquiv₀ (Abelian.Ext.mk₀ φ)))
  rw [h0, h0]
  rfl

end ExtZero

section CohToPos

variable {R : Type} [Ring R] [TopologicalSpace R] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

/-- PROVED: the inverse of the degree-zero iso is natural in the coefficients. -/
theorem haZeroIsoInvCoeffMap {X Y : TopRep R G} (f : X ⟶ Y) :
    (ContinuousCohomology.zeroIso X).inv ≫ TauCeti.ContinuousCohomology.coeffMap f 0 =
      (TopRep.invariantsFunctor R G).map f ≫ (ContinuousCohomology.zeroIso Y).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv,
    TauCeti.ContinuousCohomology.coeffMap_comp_zeroIso_hom]

/-- PROVED: the coefficient map sends the degree-zero class of `u` to that of `f u`. -/
theorem haCoeffMapDegreeZeroClass {X Y : TopRep R G} (f : X ⟶ Y) (u : X) (hu : ∀ g : G, X.ρ g u = u)
    (hfu : ∀ g : G, Y.ρ g (f.hom u) = f.hom u) :
    (TauCeti.ContinuousCohomology.coeffMap f 0).hom
        (TauCeti.ContinuousCohomology.degreeZeroClass X u hu) =
      TauCeti.ContinuousCohomology.degreeZeroClass Y (f.hom u) hfu := by
  have h := congrArg (fun φ => φ.hom (⟨u, fun g => hu g⟩ : X.ρ.invariants)) (haZeroIsoInvCoeffMap f)
  exact h

/-- PROVED: the boundary of the positive complex commutes with the coefficient map on degree-zero
classes. -/
theorem haCohToPosDegreeZero {X Y : TopRep R G} (f : X ⟶ Y) (H : Subgroup G) (u : X)
    (hu : ∀ g : H, (TopRep.res (subgroupInclusion H) X).ρ g u = u)
    (hfu : ∀ g : H, (TopRep.res (subgroupInclusion H) Y).ρ g (f.hom u) = f.hom u) :
    (HomologicalComplex.homologyMap (posCoeffMap H f) ((0 + 1 : ℕ) : ℤ)).hom
        ((cohomologyToPos X H 0).hom (TauCeti.ContinuousCohomology.degreeZeroClass _ u hu)) =
      (cohomologyToPos Y H 0).hom
        (TauCeti.ContinuousCohomology.degreeZeroClass _ (f.hom u) hfu) := by
  have h1 := congrArg (fun φ => φ.hom (TauCeti.ContinuousCohomology.degreeZeroClass _ u hu))
    (cohomologyToPos_naturality f H 0)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
  rw [← h1]
  congr 1
  exact haCoeffMapDegreeZeroClass (subgroupResHom f H) u hu hfu

/-- PROVED: the degree-zero class depends only on the vector. -/
theorem haDegZeroClass_congr {X : TopRep R G} {u u' : X} (h : u = u') (hu : ∀ g : G, X.ρ g u = u)
    (hu' : ∀ g : G, X.ρ g u' = u') :
    TauCeti.ContinuousCohomology.degreeZeroClass X u hu =
      TauCeti.ContinuousCohomology.degreeZeroClass X u' hu' := by
  subst h
  rfl

end CohToPos

section Real

attribute [local instance] gsDataS_compact gsDataS_t2 gsDataS_td
attribute [local instance 2000] ksDecEq
attribute [local instance] TowTw.instAddCommGroup TowTw.instTopologicalSpace
  TowTw.instDistribMulAction instAddCommGroupDiscModCarrier instTopologicalSpaceDiscModCarrier
  instDiscreteTopologyDiscModCarrier instDistribMulActionDiscModCarrier ellT.instAddCommGroup
  ellT.instDistribMulAction TowTw.instDiscreteTopology

variable (ℓ : ℕ) {N : ℕ} (fam : BinaryFamily N) (hℓ : ℓ ≠ 0)
  [(Ecurve ℓ).IsElliptic] (hM : MilneEC2Prop81C (Ecurve ℓ) (k16S (ellFamilyM ℓ fam)))
  (W : WeierstrassCurve ℤ) (hW : W.map (Int.castRingHom ℚ) = Ecurve ℓ)
  (hgood : ∀ p : ℕ, p.Prime → p ∉ k16S (ellFamilyM ℓ fam) → padicValRat p (Ecurve ℓ).Δ = 0)
  (x : Fin fam.b → ZMod 2) (s : Qbar) (hs : s ^ 2 = (((fam.h x : ℤ) : ℚ) : Qbar)) (hs0 : s ≠ 0)
  (hR : RealX2.RealSplit (ellTowerData ℓ fam hℓ hM W hW hgood))
  (invv : ∀ v : placesS (k16S (ellFamilyM ℓ fam)),
    CategoryTheory.Abelian.Ext.{0} (trivialZDisc (GvS (k16S (ellFamilyM ℓ fam)) v))
      ((pullbackDisc (φvS (k16S (ellFamilyM ℓ fam)) v)).obj (μS (k16S (ellFamilyM ℓ fam)))) 2 →+ Λ₂)
  (invR : CategoryTheory.Abelian.Ext.{0} (trivialZDisc (HrealS (k16S (ellFamilyM ℓ fam))))
    ((pullbackDisc (subgroupIncl (HrealS (k16S (ellFamilyM ℓ fam))))).obj
      (μS (k16S (ellFamilyM ℓ fam)))) 2 →+ Λ₂)
  [(ellE ℓ (fam.h x)).IsElliptic]

/-- The real value at level `k + 1`: the twist of `e⁺_k`. -/
def haVal (k : ℕ) : DiscModCarrier (GS (k16S (ellFamilyM ℓ fam)))
    (towerA (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) (k + 1)) :=
  towTwTwistEquiv ℓ fam hℓ hM W hW hgood x s hs hs0 k
    (TowTw.mk _ (towChiX (ellTowerData ℓ fam hℓ hM W hW hgood) x) k (hR.basis k 0))

omit [(ellE ℓ (fam.h x)).IsElliptic] in
theorem haVal_inv (k : ℕ) (g : HrealS (k16S (ellFamilyM ℓ fam))) :
    (g : GS (k16S (ellFamilyM ℓ fam))) • haVal ℓ fam hℓ hM W hW hgood x s hs hs0 hR k =
      haVal ℓ fam hℓ hM W hW hgood x s hs hs0 hR k := by
  unfold haVal
  rw [← towTwTwistEquiv_smul]
  exact congrArg _ (towTwRealGen_mem _ hR x k g)

/-- **The real class at level `k + 1`**: the degree-zero class with invariant value `haVal k`. -/
def haLevel (k : ℕ) : (gsDataS (k16S (ellFamilyM ℓ fam)) invv invR).HR 0
    ((gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) invv invR).A (k + 1)) :=
  (extZeroAddEquivInvariants _ _).symm ⟨haVal ℓ fam hℓ hM W hW hgood x s hs hs0 hR k,
    fun g _ => haVal_inv ℓ fam hℓ hM W hW hgood x s hs hs0 hR k g⟩

omit [(ellE ℓ (fam.h x)).IsElliptic] in
/-- PROVED: the transitions carry the real values to the real values. -/
theorem haVal_trans (k : ℕ) :
    (towerU (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) (k + 1)).hom.hom
        (haVal ℓ fam hℓ hM W hW hgood x s hs hs0 hR (k + 1)) =
      haVal ℓ fam hℓ hM W hW hgood x s hs hs0 hR k := by
  rw [haVal, haVal, ← towTwTwistEquiv_tau]
  exact congrArg _ (hR.compat_pos k)

/-- PROVED: the six-term transitions carry the real classes to the real classes. -/
theorem haLevel_trans (h3 : (gsDataS (k16S (ellFamilyM ℓ fam)) invv invR).FiniteCohReal) (k : ℕ) :
    ((gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) invv invR).sysHR 0 h3).t (k + 1)
        (haLevel ℓ fam hℓ hM W hW hgood x s hs hs0 hR invv invR (k + 1)) =
      haLevel ℓ fam hℓ hM W hW hgood x s hs hs0 hR invv invR k := by
  apply (extZeroAddEquivInvariants _ _).injective
  apply Subtype.ext
  refine (haExtZero_extMap _ _).trans ?_
  rw [haLevel, haLevel, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  exact haVal_trans ℓ fam hℓ hM W hW hgood x s hs hs0 hR k

/-- **(A) The real family at the root** `t₀`: level `k + 1` is the degree-zero class with value the
twist of `e⁺_k`; level `0` is the transition of level `1`. -/
def haT₀ (h3 : (gsDataS (k16S (ellFamilyM ℓ fam)) invv invR).FiniteCohReal) :
    ((gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) invv invR).sysHR 0 h3).L :=
  (invLimTail
    (X := ((gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) invv invR).sysHR 0 h3).X)
    ((gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) invv invR).sysHR 0 h3).t).symm
    ⟨fun k => haLevel ℓ fam hℓ hM W hW hgood x s hs hs0 hR invv invR k,
      fun k => haLevel_trans ℓ fam hℓ hM W hW hgood x s hs hs0 hR invv invR h3 k⟩

theorem haT₀_succ (h3 : (gsDataS (k16S (ellFamilyM ℓ fam)) invv invR).FiniteCohReal) (k : ℕ) :
    (haT₀ ℓ fam hℓ hM W hW hgood x s hs hs0 hR invv invR h3).1 (k + 1) =
      haLevel ℓ fam hℓ hM W hW hgood x s hs hs0 hR invv invR k :=
  rfl

variable (Mo : TowerModel (ellTowerData ℓ fam hℓ hM W hW hgood))
  (hN : NSW8610ii (k16S (ellFamilyM ℓ fam)))

/-- **(C) `ha` at level `k + 1`** (PROVED): the `σ₀`-comparison of the central class of the real
model class `aΛ` is, at level `k + 1`, the positive-complex boundary of the real class `t₀`. -/
theorem haReal_level (h1 : (gsDataS (k16S (ellFamilyM ℓ fam)) invv invR).FiniteCohGS)
    (h3 : (gsDataS (k16S (ellFamilyM ℓ fam)) invv invR).FiniteCohReal) (k : ℕ) :
    (sigmaAdd1 ℓ fam hℓ hM W hW hgood x s hs hs0 Mo hN invv invR h1 h3
      ((twoTermHomologyOneEquiv _).symm (innerUnitH1 ℤ_[2] (towCentral x) (twoTermComplex Mo.DA)
        (Mo.realA hR)))).1 (k + 1) =
      realBoundary _
        (realCls _ ((haT₀ ℓ fam hℓ hM W hW hgood x s hs hs0 hR invv invR h3).1 (k + 1))) := by
  have h2 := TowerModel.towSigmaLimH1_realA (ellTowerData ℓ fam hℓ hM W hW hgood) hR Mo x hN
    (two_mem_ellS ℓ fam hℓ) k
  change (towTwPosHomologyIso ℓ fam hℓ hM W hW hgood x s hs hs0 k _).hom
    ((towSigmaLimH1 _ Mo x hN (two_mem_ellS ℓ fam hℓ) _).1 k) = _
  rw [h2]
  have h4 := haCohToPosDegreeZero (TauCeti.ofDiscreteModuleIso
    (towTwTwistEquiv ℓ fam hℓ hM W hW hgood x s hs hs0 k)
    (towTwTwistEquiv_smul ℓ fam hℓ hM W hW hgood x s hs hs0 k)).hom
    (HrealS (k16S (ellFamilyM ℓ fam)))
    (TowTw.mk _ (towChiX (ellTowerData ℓ fam hℓ hM W hW hgood) x) k (hR.basis k 0))
    (towTwRealGen_mem _ hR x k) (fun g => haVal_inv ℓ fam hℓ hM W hW hgood x s hs hs0 hR k g)
  refine h4.trans ?_
  have hv : realVal _ ((haT₀ ℓ fam hℓ hM W hW hgood x s hs hs0 hR invv invR h3).1 (k + 1)) =
      haVal ℓ fam hℓ hM W hW hgood x s hs hs0 hR k := by
    change ((extZeroAddEquivInvariants _ _
      (haLevel ℓ fam hℓ hM W hW hgood x s hs hs0 hR invv invR k)).1) = _
    rw [haLevel, AddEquiv.apply_symm_apply]
  have hrb : realBoundary _
      (realCls _ ((haT₀ ℓ fam hℓ hM W hW hgood x s hs hs0 hR invv invR h3).1 (k + 1))) =
      (cohomologyToPos ((discModToTopRep (GS (k16S (ellFamilyM ℓ fam)))).obj
        (towerA (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) (k + 1)))
          (HrealS (k16S (ellFamilyM ℓ fam))) 0).hom
        (TauCeti.ContinuousCohomology.degreeZeroClass _
          (realVal _ ((haT₀ ℓ fam hℓ hM W hW hgood x s hs hs0 hR invv invR h3).1 (k + 1)))
          (realVal_inv _ ((haT₀ ℓ fam hℓ hM W hW hgood x s hs hs0 hR invv invR h3).1 (k + 1)))) :=
    rfl
  rw [hrb]
  exact congrArg _ (haDegZeroClass_congr hv.symm _ _)

set_option maxRecDepth 650 in
/-- PROVED: `sysQPosEquiv ∘ sigmaE1 = sigmaAdd1`. -/
theorem haSigmaE1_pos (h1 : (gsDataS (k16S (ellFamilyM ℓ fam)) invv invR).FiniteCohGS)
    (h3 : (gsDataS (k16S (ellFamilyM ℓ fam)) invv invR).FiniteCohReal)
    (y : (baseChangeComplex (centralSpec x) (twoTermComplex Mo.DA)).homology 1) :
    sysQPosEquiv _ (extContNatA _) 0 h1 h3
        (sigmaE1 ℓ fam hℓ hM W hW hgood x s hs hs0 Mo hN invv invR h1 h3 y) =
      sigmaAdd1 ℓ fam hℓ hM W hW hgood x s hs hs0 Mo hN invv invR h1 h3 y :=
  (sysQPosEquiv _ (extContNatA _) 0 h1 h3).apply_symm_apply _

set_option maxRecDepth 650 in
/-- **(C) `ha` in limit form** (PROVED): `σ₀`'s `eP` (`sigmaE1`) sends the central class of the real
model class `aΛ` to the six-term `coneA` of the real family `t₀`. -/
theorem haReal (h1 : (gsDataS (k16S (ellFamilyM ℓ fam)) invv invR).FiniteCohGS)
    (h3 : (gsDataS (k16S (ellFamilyM ℓ fam)) invv invR).FiniteCohReal) :
    sigmaE1 ℓ fam hℓ hM W hW hgood x s hs hs0 Mo hN invv invR h1 h3
      ((twoTermHomologyOneEquiv _).symm (innerUnitH1 ℤ_[2] (towCentral x) (twoTermComplex Mo.DA)
        (Mo.realA hR))) =
      ((gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) invv invR).coneAHom 0 h1 h3).lim
        (haT₀ ℓ fam hℓ hM W hW hgood x s hs hs0 hR invv invR h3) := by
  apply (sysQPosEquiv _ (extContNatA _) 0 h1 h3).injective
  have hL : ∀ k, ((sysQPosEquiv _ (extContNatA _) 0 h1 h3)
      (sigmaE1 ℓ fam hℓ hM W hW hgood x s hs hs0 Mo hN
      invv invR h1 h3 ((twoTermHomologyOneEquiv _).symm (innerUnitH1 ℤ_[2] (towCentral x)
        (twoTermComplex Mo.DA) (Mo.realA hR))))).1 (k + 1) =
      ((sysQPosEquiv _ (extContNatA _) 0 h1 h3)
        (((gsTowerS (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) invv invR).coneAHom 0 h1 h3).lim
          (haT₀ ℓ fam hℓ hM W hW hgood x s hs hs0 hR invv invR h3))).1
          (k + 1) := by
    intro k
    rw [sysQPosEquiv_coneA _ _ (extContNatA_degZero _)]
    refine Eq.trans ?_ (haReal_level ℓ fam hℓ hM W hW hgood x s hs hs0 hR invv invR Mo hN h1 h3 k)
    rw [haSigmaE1_pos]
    rfl
  apply Subtype.ext
  funext n
  cases n with
  | zero =>
    rw [← ((sysQPosEquiv _ (extContNatA _) 0 h1 h3) (sigmaE1 ℓ fam hℓ hM W hW hgood x s hs hs0 Mo hN
      invv invR h1 h3 _)).2 0, ← ((sysQPosEquiv _ (extContNatA _) 0 h1 h3) _).2 0, hL 0]
  | succ k => exact hL k

end Real

end ZInQ.Manuscript.RC.Even.AppE
