import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9HlocAlg
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9HlocReal
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9DescEll
import ZInQKernel.Contrib.OneProof.K16KatoTwistScope
import ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllV1
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9LocExt
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9GlobalKC2Wire
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosTowRealSpec
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9BLam
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosSmulCoeff
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9LocExt2

/-!
# E9 hloc: the local comparison `LocalCmpPre`

`e9LocalCmpPre_nonempty_of_parts` assembles a `LocalCmpPre` from
* an isomorphism `Φ₀ : ker d̄_R ≃ R ⊗_Λ K` onto a flat base change, sending the real class to `1 ⊗ αₓ`;
* a `Λ`-linear `f : K → T` whose kernel is `Λ αₓ` (`αₓ` torsion-free) and whose base change is onto;
* an isomorphism `ε : R ⊗_Λ T ≃ Mfull` into the cone, and a unit `u` making the positive-lift field exact.

The map is `π := u • (f₁⁻¹ ∘ ε ∘ (1 ⊗ f) ∘ Φ₀)`. `H²` is torsion by the rank route: `ker d̄` has rank two.
-/

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory TensorProduct

section Parts

variable {A : Subring (PowerSeries ℚ_[2])} {nb : ℕ} {hΛ : ∀ l : PowerSeries ℤ_[2], Outer.coeLam l ∈ A}
  {ΛG : Type} [CommRing ΛG] {toOuter : ΛG →+* Outer.LamTwoGroupRing nb}

/-- **`LocalCmpPre` from its parts.** -/
theorem e9LocalCmpPre_nonempty_of_parts (Pm : EvenPosModel hΛ ΛG toOuter) (cE : ℕ) (x : Fin nb → ZMod 2)
    (R : Type) [CommRing R] [IsDomain R] [Algebra R (FractionRing A)] (toR : ΛG →+* R)
    (C : K16ConeData R) (y : C.Mj) (F : R)
    {n₁ n₂ : ℕ} (DA : Matrix (Fin n₂) (Fin n₁) ΛG) (hP : Pm.P = twoTermComplex DA) (hn : n₁ = n₂ + 2)
    (hMj : Module.rank R C.Mj = 1)
    {Λ K : Type} {T : Type*} [CommRing Λ] [Algebra Λ R] [Module.Flat Λ R] [AddCommGroup K] [Module Λ K]
    [AddCommGroup T] [Module Λ T]
    (hcompat : (algebraMap R (FractionRing A)).comp toR = (Outer.baseChangeHom A hΛ x).comp toOuter)
    (Φ₀ : LinearMap.ker (twoTermDbar (baseChangeComplex toR Pm.P)) ≃ₗ[R] R ⊗[Λ] K)
    (f : K →ₗ[Λ] T) (ε : R ⊗[Λ] T ≃ₗ[R] C.Mfull) (hfs : Function.Surjective (f.baseChange R))
    (αx : K) (hΦa : Φ₀ (innerUnitH1 R toR Pm.P Pm.aΛ) = 1 ⊗ₜ αx)
    (hk : LinearMap.ker f = Λ ∙ αx) (htf : ∀ l : Λ, l • αx = 0 → l = 0) (c : R) (hc : IsUnit c)
    (hb : c • (e9ConeF₁Equiv C).symm (ε (f.baseChange R (Φ₀ (innerUnitH1 R toR Pm.P Pm.bΛ)))) =
      ((2 : R) ^ (cE + 1) * F) • y)
    (eH2 : C.H2full ≃ₗ[R] (twoTermZ2 (baseChangeComplex toR Pm.P) ⧸
      LinearMap.range (twoTermDbar (baseChangeComplex toR Pm.P)))) :
    Nonempty (Pm.LocalCmpPre cE x R toR C.Mj y F C.H2full) := by
  let Φ : LinearMap.ker (twoTermDbar (baseChangeComplex toR Pm.P)) →ₗ[R] C.Mj :=
    (e9ConeF₁Equiv C).symm.toLinearMap ∘ₗ ε.toLinearMap ∘ₗ (f.baseChange R) ∘ₗ Φ₀.toLinearMap
  have hΦs : Function.Surjective Φ :=
    (e9ConeF₁Equiv C).symm.surjective.comp (ε.surjective.comp (hfs.comp Φ₀.surjective))
  have hker : LinearMap.ker (f.baseChange R) = R ∙ ((1 : R) ⊗ₜ[Λ] αx) := e9_flat_ker_span f αx hk
  have hΦk : LinearMap.ker Φ = R ∙ innerUnitH1 R toR Pm.P Pm.aΛ := by
    ext z
    have h1 : z ∈ LinearMap.ker Φ ↔ Φ₀ z ∈ LinearMap.ker (f.baseChange R) := by
      simp only [LinearMap.mem_ker, Φ, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.map_eq_zero_iff]
    rw [h1, hker, Submodule.mem_span_singleton, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨r, hr⟩
      exact ⟨r, Φ₀.injective (by rw [map_smul, hΦa, hr])⟩
    · rintro ⟨r, rfl⟩
      exact ⟨r, by rw [map_smul, hΦa]⟩
  have ha_tf : ∀ r : R, r • innerUnitH1 R toR Pm.P Pm.aΛ = 0 → r = 0 := fun r hr =>
    e9_flat_tf αx htf r (by rw [← hΦa, ← map_smul, hr, map_zero])
  have hrk : Module.rank R (LinearMap.ker (twoTermDbar (baseChangeComplex toR Pm.P))) = 2 :=
    e9_rank_ker_two Φ hΦs _ hΦk ha_tf hMj
  have hH2 : TwoTermH2Torsion (baseChangeComplex toR Pm.P) := by
    rw [hP] at hrk ⊢
    exact e9_bc_twoTermH2Torsion toR DA hn hrk
  have hex : ∀ i : ℤ, i ≠ 1 → i ≠ 2 → (baseChangeComplex toR Pm.P).ExactAt i := by
    rw [hP]
    exact e9_bc_twoTerm_exactAt toR DA
  obtain ⟨u, rfl⟩ := hc
  exact ⟨e9LocalCmpPreOfUnit Pm cE x R toR C.Mj y F C.H2full hcompat hex Φ hΦs hΦk ha_tf u hb eH2 hH2⟩

/-- **The positive-lift field from the cone route and KC2.** If `ε a₁ = f₁ m` (cone route = chain route) and
`f₁ ((c₀ · 2) • m) = f₁ ((c₀ · 2 · P) • Y)` (KC2 at `c = c₀ · 2`), then
`2^{cE} • f₁⁻¹ (ε ((c₀ · 2) • a₁)) = (2^{cE+1} · (c₀ · P)) • Y`. -/
theorem e9_hb_of_cone {R : Type} [CommRing R] (C : K16ConeData R) (cE : ℕ) {T' : Type*} [AddCommGroup T']
    [Module R T'] (ε : T' →ₗ[R] C.Mfull) (a₁ : T') (m Y : C.Mj) (c₀ P : R) (hA : ε a₁ = C.f₁ m)
    (hK : C.f₁ ((c₀ * 2) • m) = C.f₁ ((c₀ * 2 * P) • Y)) :
    ((2 : R) ^ cE) • (e9ConeF₁Equiv C).symm (ε ((c₀ * 2) • a₁)) = ((2 : R) ^ (cE + 1) * (c₀ * P)) • Y := by
  have h1 : ε ((c₀ * 2) • a₁) = e9ConeF₁Equiv C ((c₀ * 2 * P) • Y) := by
    rw [map_smul, hA, ← map_smul, hK]
    rfl
  rw [h1, LinearEquiv.symm_apply_apply, smul_smul]
  congr 1
  ring

end Parts

/-! ### Lane (a)'s compatibility `hLF` at `E_ℓ`, in the `familyChar` form -/

section EllLink

open ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.GaloisPT ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.MilneII29Printed ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Contrib.K16KatoModular ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.KatoGaloisCoinduction

variable (ℓ : ℕ) {N : ℕ} (fam : BinaryFamily N) (hℓ : ℓ ≠ 0) [(Ecurve ℓ).IsElliptic]
  (hM : MilneEC2Prop81C (Ecurve ℓ) (k16S (ellFamilyM ℓ fam))) (W : WeierstrassCurve ℤ)
  (hW : W.map (Int.castRingHom ℚ) = Ecurve ℓ)
  (hgood : ∀ p : ℕ, p.Prime → p ∉ k16S (ellFamilyM ℓ fam) → padicValRat p (Ecurve ℓ).Δ = 0)

/-- **`hLF` for the link at `χ_x = familyChar`**: the point attached to `φT_k t` is the world's
level-`(k + 1)` reduction of `t`. -/
theorem e9Ell_hLF' (x : Fin fam.b → ZMod 2) (k : ℕ) (t : ellTate (Ecurve ℓ) katoGTOmega) :
    e9XPt (e9EllXLink ℓ fam hℓ hM W hW hgood x) k ((e9EllFamLink ℓ fam hℓ hM W hW hgood).φT k t) =
      katoRTLevelEquiv (Ecurve ℓ) (familyChar Qbar fam x) (isOpen_ker_familyChar Qbar fam x)
        (k + 1) (Submodule.Quotient.mk t) := by
  change ellTorsionTwist.mk (ksTorsMap (k16S (ellFamilyM ℓ fam)) (Ecurve ℓ) (k + 1)
    (ellTatePhi (k16S (ellFamilyM ℓ fam)) ℓ hM W hW (AppE.two_mem_ellS ℓ fam hℓ) hgood k t)) = _
  rw [ksTorsMap_ellTatePhi]
  rfl

end EllLink

/-! ### The cone's `Mj` at `E_ℓ`: free of rank one (lane (d)'s twist-curve forms) -/

section Mj

open ZInQ.Manuscript.RC.Even.Assembled ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.K16KatoTwist
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.K16CoeffSheaf

attribute [local instance] katoK16EllM_neZero katoK16Ell_isElliptic

variable {N₀ : ℕ} (ℓ : ℕ) [NeZero ℓ] (fam : BinaryFamily N₀)
  (hM8 : MilneEC2Prop81C (Ecurve ℓ) (ellBadSet ℓ))
  (hK : ∀ x : Fin fam.b → ZMod 2, KatoNAProp1242 (ellFamilyM ℓ fam) (ellTate (ellTwCurve ℓ fam x) Qb)
    (katoTwInvRep (katoRTTwistRep (ellTwCurve ℓ fam x) 1)))

include hM8 hK

/-- `hfree` of the ELLIOT conjunct, from lane (d)'s twist-curve form. -/
theorem e9Ell_hfree : ∀ (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime], 𝔭.height = 1 →
    Module.Free (Localization.AtPrime 𝔭) (ellCone ℓ fam x 𝔭).Mj :=
  fun x 𝔭 _ _ => ellConeMj_free_of_twCurve ℓ (NeZero.ne ℓ) fam x 𝔭 hM8 (hK x)

/-- `hfin` of the ELLIOT conjunct, from lane (d)'s twist-curve form. -/
theorem e9Ell_hfin : ∀ (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime], 𝔭.height = 1 →
    Module.Finite (Localization.AtPrime 𝔭) (ellCone ℓ fam x 𝔭).Mj :=
  fun x 𝔭 _ _ => ellConeMj_finite_of_twCurve ℓ (NeZero.ne ℓ) fam x 𝔭 hM8 (hK x)

/-- `hrk` of the ELLIOT conjunct, from lane (d)'s twist-curve form. -/
theorem e9Ell_hrk : ∀ (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime], 𝔭.height = 1 →
    Module.finrank (Localization.AtPrime 𝔭) (ellCone ℓ fam x 𝔭).Mj = 1 :=
  fun x 𝔭 _ _ => ellConeMj_finrank_of_twCurve ℓ (NeZero.ne ℓ) fam x 𝔭 hM8 (hK x)

/-- The cone's `Mj` has rank one (for the rank route of `hH2`). -/
theorem e9Ell_rankMj (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime] :
    Module.rank (Localization.AtPrime 𝔭) (ellCone ℓ fam x 𝔭).Mj = 1 :=
  Module.rank_eq_one_iff_finrank_eq_one.mpr (ellConeMj_finrank_of_twCurve ℓ (NeZero.ne ℓ) fam x 𝔭 hM8 (hK x))

end Mj

/-! ### The real class of a tower model -/

theorem e9Hloc_realA_eq {S : Finset ℕ} {nb : ℕ} {D : PosTowerData S nb} (Mo : TowerModel D)
    (hR : RealX2.RealSplit D) :
    TowerModel.realA hR Mo =
      twoTermHomologyOneEquiv (twoTermComplex Mo.DA) (twoTrH1Equiv Mo.DA (TowerModel.realAVec hR Mo)) := by
  rw [TowerModel.realAVec, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-! ### The local comparison for a tower model over `k16S (ellFamilyM ℓ fam)` -/

section Tower

open ZInQ.Manuscript.RC.Even.Assembled ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.CloudB3RC53
  ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.GaloisPT ZInQ.Contrib.MilneII29Printed
  ZInQ.Contrib.EtaleGaloisComparison ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.TopDegreeDescent

attribute [local instance] katoK16EllM_neZero katoK16Ell_isElliptic katoELAtPrimeAlgebra e9LevAddCommGroup
  e9ActModule

attribute [local instance] ZInQ.Manuscript.RC.Even.AppE.TwTensor.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instModule
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instModuleRight
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instContinuousSMulRight
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instFinite
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.fact_one_lt_two_pow
  ZInQ.Manuscript.RC.Even.AppE.towRTop
  ZInQ.Manuscript.RC.Even.AppE.discreteTopology_towR
  ZInQ.Manuscript.RC.Even.AppE.finite_cycLevel
  ZInQ.Manuscript.RC.Even.AppE.finite_towR
  ZInQ.Manuscript.RC.Even.AppE.isLocalRing_towR
  ZInQ.Manuscript.RC.Even.AppE.isLocalHom_towRho
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instModule
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instContinuousSMul
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instFinite
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.T_free
  ZInQ.Manuscript.RC.Even.AppE.continuousSMul_towM
  ZInQ.Manuscript.RC.Even.AppE.cycLevelTop
  ZInQ.Manuscript.RC.Even.AppE.discreteTopology_cycLevel
  ZInQ.Manuscript.RC.Even.AppE.continuousSMul_towMx

variable {N₀ : ℕ} (ℓ : ℕ) [NeZero ℓ] (fam : BinaryFamily N₀) {Dl : PosTowerData (k16S (ellFamilyM ℓ fam)) fam.b}
  (Mo : TowerModel Dl) (x : Fin fam.b → ZMod 2) (hN : NSW8610ii (k16S (ellFamilyM ℓ fam)))
  (hS : 2 ∈ k16S (ellFamilyM ℓ fam)) (hR : RealX2.RealSplit Dl)
  (L : E9XLink Dl (Ecurve ℓ) (familyChar Qb fam x) x) (hsc : E9SmulCoeff ℓ fam Dl x)

omit [NeZero ℓ] in
/-- **SMUL-COEFF at the specialized levels** (lane (c)'s `homologyPosComplexIntAddEquiv_smul`). -/
theorem e9Hloc_smulCoeff : E9SmulCoeff ℓ fam Dl x :=
  fun k r c => homologyPosComplexIntAddEquiv_smul (towMx Dl x k) (HrealS _) 1 r c

omit [NeZero ℓ] in
/-- The levels of `ker DΛ`, read in `H¹` of the `ℤ`-form positive complexes. -/
noncomputable def e9HlocLev : LinearMap.ker (e9DLam Mo x).mulVecLin →+
    ∀ k, (posComplex (e9RT Dl x k) (HrealS (k16S (ellFamilyM ℓ fam)))).homology 1 :=
  (invLim (fun k => (posComplex (TauCeti.ofDiscreteModule ℤ (GS (k16S (ellFamilyM ℓ fam))) (towMx Dl x k))
    (HrealS (k16S (ellFamilyM ℓ fam)))).homology 1) (fun k => e9MxTrans Dl x 1 k)).subtype.comp
    (e9LocKerLim Mo x hN hS).toAddMonoidHom

omit [NeZero ℓ] in
theorem e9HlocLev_apply (v : LinearMap.ker (e9DLam Mo x).mulVecLin) (k : ℕ) :
    e9HlocLev ℓ fam Mo x hN hS v k = (e9LocKerLim Mo x hN hS v).1 k := rfl

/-- The `x`-specialized real class, a vector of `ker DΛ`. -/
noncomputable def e9HlocAlpha : LinearMap.ker (e9DLam Mo x).mulVecLin :=
  ⟨_, towLamX_mem_ker Mo x (TowerModel.realAVec hR Mo)⟩

omit [NeZero ℓ] in
/-- The levels of the real class are `cohomologyToPos` of the real generators. -/
theorem e9HlocLev_alpha (k : ℕ) :
    e9HlocLev ℓ fam Mo x hN hS (e9HlocAlpha ℓ fam Mo x hR) k =
      e9C2P (HrealS (k16S (ellFamilyM ℓ fam))) (e9RT Dl x k) (e9RRealGen Dl x hR k 1) := by
  rw [e9HlocLev_apply, e9HlocAlpha]
  refine (e9LocKerLim_bc Mo x hN hS (TowerModel.realAVec hR Mo) k).trans ?_
  exact (TowerModel.realA_levelX Dl hR Mo x k).trans (e9C2P_realGen_one Dl x hR k).symm

omit [NeZero ℓ] in
include hsc in
theorem e9HlocLev_smul (l : cycIwasawaRing) (v : LinearMap.ker (e9DLam Mo x).mulVecLin) (k : ℕ) :
    e9HlocLev ℓ fam Mo x hN hS (l • v) k =
      (HomologicalComplex.homologyMap (posCoeffMap (HrealS (k16S (ellFamilyM ℓ fam)))
        (e9RMul Dl x k (seqRingLimProj cycTransition (k + 1) l))) 1).hom (e9HlocLev ℓ fam Mo x hN hS v k) := by
  rw [e9HlocLev_apply, e9HlocLev_apply, e9LocKerLim_apply, e9LocKerLim_apply, e9LamKerLim_smul]
  exact e9LocE1_smul ℓ fam x Mo hN hS hsc k _ _

omit [NeZero ℓ] in
theorem e9HlocLev_inj : Function.Injective (e9HlocLev ℓ fam Mo x hN hS) :=
  Subtype.val_injective.comp (e9LocKerLim Mo x hN hS).injective

omit [NeZero ℓ] in
theorem e9HlocLev_comp (v : LinearMap.ker (e9DLam Mo x).mulVecLin) (k : ℕ) :
    (HomologicalComplex.homologyMap (posCoeffMap (HrealS (k16S (ellFamilyM ℓ fam))) (e9RMu Dl x k)) 1).hom
      (e9HlocLev ℓ fam Mo x hN hS v (k + 1)) = e9HlocLev ℓ fam Mo x hN hS v k :=
  (e9LocKerLim Mo x hN hS v).2 k

theorem e9LocF_eq_zero_iff (v : LinearMap.ker (e9DLam Mo x).mulVecLin) :
    e9LocF ℓ fam x Mo L hN hS hsc v = 0 ↔
      ∀ k, (posToCohomology (e9RT Dl x k) (HrealS (k16S (ellFamilyM ℓ fam))) 1).hom
        (e9HlocLev ℓ fam Mo x hN hS v k) = 0 := by
  constructor
  · intro h k
    have h1 := congrArg (fun a : e9LocDom1 ℓ fam x L => a.1 k) h
    rw [e9LocF_apply] at h1
    exact (AddEquiv.map_eq_zero_iff _).mp h1
  · intro h
    apply Subtype.ext
    funext k
    rw [e9LocF_apply]
    exact (AddEquiv.map_eq_zero_iff _).mpr (h k)

/-- **The kernel of the degree-one comparison** is spanned by the real class. -/
theorem e9LocF_ker :
    LinearMap.ker (e9LocF ℓ fam x Mo L hN hS hsc) = cycIwasawaRing ∙ e9HlocAlpha ℓ fam Mo x hR :=
  e9Real_ker_eq_span Dl x hR (e9HlocLev ℓ fam Mo x hN hS) (e9HlocLev_inj ℓ fam Mo x hN hS)
    (e9HlocLev_comp ℓ fam Mo x hN hS) (e9HlocLev_smul ℓ fam Mo x hN hS hsc) _ (e9HlocLev_alpha ℓ fam Mo x hN hS hR)
    _ (e9LocF_eq_zero_iff ℓ fam Mo x hN hS L hsc)

include hN hS hsc in
/-- **The real class is torsion-free** over the Iwasawa ring. -/
theorem e9HlocAlpha_tf (TL : RealX2.TateLink Dl (Ecurve ℓ))
    (hSerre : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 (Ecurve ℓ))
    (hNoCM : ZInQ.Contrib.K16KatoTwist.EllNoCMQbar (Ecurve ℓ)) :
    ∀ l : cycIwasawaRing, l • e9HlocAlpha ℓ fam Mo x hR = 0 → l = 0 :=
  e9Real_tf_lam Dl x TL hSerre hNoCM hR (e9HlocLev ℓ fam Mo x hN hS) (e9HlocLev_smul ℓ fam Mo x hN hS hsc) _
    (e9HlocLev_alpha ℓ fam Mo x hN hS hR)

/-- `ε₁` at `(x, 𝔭)` (the six-term lane's `e9X3Mfull`), on the codomain of `e9LocF`. -/
noncomputable def e9HlocEps (𝔭 : Ideal lamHalf) [𝔭.IsPrime]
    (hB1 : ∀ N : DiscreteModCat (GS (k16S (ellFamilyM ℓ fam))),
      EtaleGaloisCqBij (ellFamilyM ℓ fam) (etaleGaloisExactE (ellFamilyM ℓ fam)) N 1) :
    Localization.AtPrime 𝔭 ⊗[cycIwasawaRing] e9LocDom1 ℓ fam x L ≃ₗ[Localization.AtPrime 𝔭]
      (ellCone ℓ fam x 𝔭).Mfull :=
  e9X3Mfull ℓ (NeZero.ne ℓ) fam x 𝔭 L hB1

/-- **`LocalCmpPre` at `(x, 𝔭)`** for the positive model `(aΛ, bΛ) = (realA, bΛ)` of a tower model over
`k16S (ellFamilyM ℓ fam)`: `π = 2^{cE} • (f₁⁻¹ ∘ ε₁ ∘ (1 ⊗ e9LocF) ∘ e9LocPosH1)`. -/
theorem e9Hloc_at (𝔭 : Ideal lamHalf) [𝔭.IsPrime] (cE : ℕ)
    (hB1 : ∀ N : DiscreteModCat (GS (k16S (ellFamilyM ℓ fam))),
      EtaleGaloisCqBij (ellFamilyM ℓ fam) (etaleGaloisExactE (ellFamilyM ℓ fam)) N 1)
    (TL : RealX2.TateLink Dl (Ecurve ℓ)) (hSerre : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 (Ecurve ℓ))
    (hNoCM : ZInQ.Contrib.K16KatoTwist.EllNoCMQbar (Ecurve ℓ))
    (bΛ : ↥(twoTermDbar (twoTermComplex Mo.DA)).ker) (Y : (ellCone ℓ fam x 𝔭).Mj) (Fx : Localization.AtPrime 𝔭)
    (hMj : Module.rank (Localization.AtPrime 𝔭) (ellCone ℓ fam x 𝔭).Mj = 1)
    (hfs : Function.Surjective ((e9LocF ℓ fam x Mo L hN hS hsc).baseChange (Localization.AtPrime 𝔭)))
    (hb : ((2 : Localization.AtPrime 𝔭) ^ cE) • (e9ConeF₁Equiv (ellCone ℓ fam x 𝔭)).symm
        (e9HlocEps ℓ fam x L 𝔭 hB1
          ((e9LocF ℓ fam x Mo L hN hS hsc).baseChange (Localization.AtPrime 𝔭)
            (e9LocPosH1 x 𝔭 Outer.coeLam_mem_lamHalf Mo (innerUnitH1 (Localization.AtPrime 𝔭)
              (Outer.lamGroupToAtPrime lamHalf Outer.coeLam_mem_lamHalf x 𝔭) (twoTermComplex Mo.DA) bΛ)))) =
      ((2 : Localization.AtPrime 𝔭) ^ (cE + 1) * Fx) • Y)
    (eH2 : (ellCone ℓ fam x 𝔭).H2full ≃ₗ[Localization.AtPrime 𝔭]
      (twoTermZ2 (baseChangeComplex (Outer.lamGroupToAtPrime lamHalf Outer.coeLam_mem_lamHalf x 𝔭)
          (twoTermComplex Mo.DA)) ⧸
        LinearMap.range (twoTermDbar (baseChangeComplex
          (Outer.lamGroupToAtPrime lamHalf Outer.coeLam_mem_lamHalf x 𝔭) (twoTermComplex Mo.DA))))) :
    Nonempty ((Mo.posModel Outer.coeLam_mem_lamHalf (TowerModel.realA hR Mo) bΛ).LocalCmpPre cE x
      (Localization.AtPrime 𝔭) (Outer.lamGroupToAtPrime lamHalf Outer.coeLam_mem_lamHalf x 𝔭)
      (ellCone ℓ fam x 𝔭).Mj Y Fx (ellCone ℓ fam x 𝔭).H2full) := by
  have hfl := katoELAtPrime_flat 𝔭
  refine e9LocalCmpPre_nonempty_of_parts _ cE x (Localization.AtPrime 𝔭) _ (ellCone ℓ fam x 𝔭) Y Fx Mo.DA rfl
    (by rw [Mo.rank, add_comm]) hMj (e9_hcompat Outer.coeLam_mem_lamHalf x 𝔭)
    (e9LocPosH1 x 𝔭 Outer.coeLam_mem_lamHalf Mo) (e9LocF ℓ fam x Mo L hN hS hsc)
    (e9HlocEps ℓ fam x L 𝔭 hB1) hfs (e9HlocAlpha ℓ fam Mo x hR)
    ((congrArg (fun z => e9LocPosH1 x 𝔭 Outer.coeLam_mem_lamHalf Mo (innerUnitH1 (Localization.AtPrime 𝔭)
      (Outer.lamGroupToAtPrime lamHalf Outer.coeLam_mem_lamHalf x 𝔭) (twoTermComplex Mo.DA) z))
        (e9Hloc_realA_eq Mo hR)).trans (e9LocPosH1_innerUnit' x 𝔭 _ Mo _))
    (e9LocF_ker ℓ fam Mo x hN hS hR L hsc) (e9HlocAlpha_tf ℓ fam Mo x hN hS hR hsc TL hSerre hNoCM)
    ((2 : Localization.AtPrime 𝔭) ^ cE) ((katoELAtPrime_isUnit_two 𝔭).pow cE) hb eH2

-- The rewrites in the base-changed limit module take more than the default heartbeats (400000 fails, 600000
-- passes).
set_option maxHeartbeats 600000 in
/-- **The positive-lift field for `bΛ = bLam F w`**, from the image of `bΛ` at `x` (`hb₀`: twice the chain
sequence `aK` of Kato's family classes), lane (a)'s cone route `e9X3Mfull_eq_coneRoute`, and KC2 (`hKC2`, the
conclusion of `katoK16Ell_KC2` at `c = toR F · 2`). -/
theorem e9Hloc_hb (𝔭 : Ideal lamHalf) [𝔭.IsPrime] (cE : ℕ)
    (hB1 : ∀ N : DiscreteModCat (GS (k16S (ellFamilyM ℓ fam))),
      EtaleGaloisCqBij (ellFamilyM ℓ fam) (etaleGaloisExactE (ellFamilyM ℓ fam)) N 1)
    (F : Outer.LamGroupRing fam.b) (w : Mo.kerFamilies)
    {χ₀ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* ℤˣ}
    {ψ : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* Multiplicative (Fin fam.b → ZMod 2)}
    (hc : KatoContinuous (famTate fam.b (Ecurve ℓ)) (famRep χ₀ ψ))
    (heq : familyChar Qb fam x = χ₀ * (sgnChar x).comp ψ) (FL : E9FamLink Dl (Ecurve ℓ) χ₀ ψ)
    (hLF : ∀ k t, e9XPt L k (FL.φT k t) =
      katoRTLevelEquiv (Ecurve ℓ) _ (isOpen_ker_familyChar Qb fam x) (k + 1) (Submodule.Quotient.mk t))
    (aK : e9LocDom1 ℓ fam x L)
    (wK : ∀ k, katoKOLevel (ellFamilyM ℓ fam) 1
      (fun m => katoNATA (famTate fam.b (Ecurve ℓ)) (famRep χ₀ ψ) hc m) (k + 1) (k + 1))
    (ha : ∀ k, aK.1 k = e9ChainLev x hc FL hB1 k (wK k))
    (y : katoNAH (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) 1)
    (hy : ∀ k, ((katoNAHModAddEquiv (ellFamilyM ℓ fam) 1 (concτA (Ecurve ℓ) _ (isOpen_ker_familyChar Qb fam x))
        (katoGL_concA_tors (Ecurve ℓ) _ (isOpen_ker_familyChar Qb fam x))).symm y).1 (k + 1) (k + 1) =
      (katoKOKatoMap (ellFamilyM ℓ fam) 1 (k + 1) ((katoKOSheaf (ellFamilyM ℓ fam)).map
        (e9FamSpecAOf x hc heq (isOpen_ker_familyChar Qb fam x) (k + 1)))).hom (wK k))
    (hb₀ : e9LocF ℓ fam x Mo L hN hS hsc ⟨_, towLamX_mem_ker Mo x (Mo.kerLimEquiv.symm w)⟩ =
      (2 : cycIwasawaRing) • aK)
    (Y : (ellCone ℓ fam x 𝔭).Mj) (P : Localization.AtPrime 𝔭)
    (hKC2 : (ellCone ℓ fam x 𝔭).f₁ ((Outer.lamGroupToAtPrime lamHalf Outer.coeLam_mem_lamHalf x 𝔭 F * 2) •
        katoConeClass (katoELConeMj ℓ (NeZero.ne ℓ) fam x 𝔭) y) =
      (ellCone ℓ fam x 𝔭).f₁ ((Outer.lamGroupToAtPrime lamHalf Outer.coeLam_mem_lamHalf x 𝔭 F * 2 * P) • Y)) :
    ((2 : Localization.AtPrime 𝔭) ^ cE) • (e9ConeF₁Equiv (ellCone ℓ fam x 𝔭)).symm
        (e9HlocEps ℓ fam x L 𝔭 hB1 ((e9LocF ℓ fam x Mo L hN hS hsc).baseChange (Localization.AtPrime 𝔭)
          (e9LocPosH1 x 𝔭 Outer.coeLam_mem_lamHalf Mo (innerUnitH1 (Localization.AtPrime 𝔭)
            (Outer.lamGroupToAtPrime lamHalf Outer.coeLam_mem_lamHalf x 𝔭) (twoTermComplex Mo.DA)
            (bLam Mo F w))))) =
      ((2 : Localization.AtPrime 𝔭) ^ (cE + 1) *
        (Outer.lamGroupToAtPrime lamHalf Outer.coeLam_mem_lamHalf x 𝔭 F * P)) • Y := by
  have hI : innerUnitH1 (Localization.AtPrime 𝔭) (Outer.lamGroupToAtPrime lamHalf Outer.coeLam_mem_lamHalf x 𝔭)
      (twoTermComplex Mo.DA) (bLam Mo F w) =
      Outer.lamGroupToAtPrime lamHalf Outer.coeLam_mem_lamHalf x 𝔭 F •
        innerUnitH1 (Localization.AtPrime 𝔭) (Outer.lamGroupToAtPrime lamHalf Outer.coeLam_mem_lamHalf x 𝔭)
          (twoTermComplex Mo.DA)
          (twoTermHomologyOneEquiv (twoTermComplex Mo.DA) (twoTrH1Equiv Mo.DA (Mo.kerLimEquiv.symm w))) :=
    map_smulₛₗ (innerUnitH1 _ _ _) F _
  have h1 : (e9LocF ℓ fam x Mo L hN hS hsc).baseChange (Localization.AtPrime 𝔭)
      (e9LocPosH1 x 𝔭 Outer.coeLam_mem_lamHalf Mo (innerUnitH1 (Localization.AtPrime 𝔭)
        (Outer.lamGroupToAtPrime lamHalf Outer.coeLam_mem_lamHalf x 𝔭) (twoTermComplex Mo.DA) (bLam Mo F w))) =
      (Outer.lamGroupToAtPrime lamHalf Outer.coeLam_mem_lamHalf x 𝔭 F * 2) •
        ((1 : Localization.AtPrime 𝔭) ⊗ₜ[cycIwasawaRing] aK) := by
    rw [hI, LinearEquiv.map_smul, e9LocPosH1_innerUnit' x 𝔭 Outer.coeLam_mem_lamHalf Mo (Mo.kerLimEquiv.symm w),
      LinearMap.map_smul, LinearMap.baseChange_tmul, hb₀, two_smul, TensorProduct.tmul_add, mul_smul, two_smul]
  have hA := e9X3Mfull_eq_coneRoute ℓ fam x L hB1 hc heq FL 𝔭 hLF aK wK ha y hy
  have hB := e9_hb_of_cone (ellCone ℓ fam x 𝔭) cE (e9HlocEps ℓ fam x L 𝔭 hB1).toLinearMap
    ((1 : Localization.AtPrime 𝔭) ⊗ₜ[cycIwasawaRing] aK) (katoConeClass (katoELConeMj ℓ (NeZero.ne ℓ) fam x 𝔭) y) Y
    (Outer.lamGroupToAtPrime lamHalf Outer.coeLam_mem_lamHalf x 𝔭 F) P hA hKC2
  exact (congrArg (fun t => ((2 : Localization.AtPrime 𝔭) ^ cE) •
    (e9ConeF₁Equiv (ellCone ℓ fam x 𝔭)).symm (e9HlocEps ℓ fam x L 𝔭 hB1 t)) h1).trans hB

/-- **The degree-one comparison is onto after `⊗ A_𝔭`** (the six-term lane's `e9LocF_two_lift`). -/
theorem e9Hloc_hfs (𝔭 : Ideal lamHalf) [𝔭.IsPrime] :
    Function.Surjective ((e9LocF ℓ fam x Mo L hN hS hsc).baseChange (Localization.AtPrime 𝔭)) :=
  baseChange_surjective_of_two (Localization.AtPrime 𝔭) (isUnit_two_atPrime 𝔭) (e9LocF ℓ fam x Mo L hN hS hsc)
    (e9LocF_two_lift ℓ fam x Mo L hN hS hsc)

/-- **`eH2`**: `H2full ≃ Z²/d̄`, from the six-term lane's `e9X3H2full` and `e9LocH2`. -/
noncomputable def e9HlocEH2 (𝔭 : Ideal lamHalf) [𝔭.IsPrime]
    (hB2 : ∀ N : DiscreteModCat (GS (k16S (ellFamilyM ℓ fam))),
      EtaleGaloisCqBij (ellFamilyM ℓ fam) (etaleGaloisExactE (ellFamilyM ℓ fam)) N 2) :
    (ellCone ℓ fam x 𝔭).H2full ≃ₗ[Localization.AtPrime 𝔭]
      (twoTermZ2 (baseChangeComplex (Outer.lamGroupToAtPrime lamHalf Outer.coeLam_mem_lamHalf x 𝔭)
          (twoTermComplex Mo.DA)) ⧸
        LinearMap.range (twoTermDbar (baseChangeComplex
          (Outer.lamGroupToAtPrime lamHalf Outer.coeLam_mem_lamHalf x 𝔭) (twoTermComplex Mo.DA)))) :=
  (e9X3H2full ℓ (NeZero.ne ℓ) fam x 𝔭 L hB2).symm.trans
    (e9LocH2 ℓ fam x Mo L hN hS 𝔭 Outer.coeLam_mem_lamHalf).symm

end Tower

/-! ### `hloc` at `E_ℓ`, for any tower model of `ellTowerData` -/

section EllFinal

open ZInQ.Manuscript.RC.Even.Assembled ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.CloudB3RC53
  ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.GaloisPT ZInQ.Contrib.MilneII29Printed ZInQ.Contrib.K16KatoTwist
  ZInQ.Contrib.EtaleGaloisComparison ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.K16LocalCone
  ZInQ.Contrib.K16KatoModular

attribute [local instance] katoK16EllM_neZero katoK16Ell_isElliptic katoELAtPrimeAlgebra e9LevAddCommGroup
  e9ActModule

variable {N₀ : ℕ} (ℓ : ℕ) [NeZero ℓ] (fam : BinaryFamily N₀)
  (hM : MilneEC2Prop81C (Ecurve ℓ) (k16S (ellFamilyM ℓ fam))) (Wm : WeierstrassCurve ℤ)
  (hW : Wm.map (Int.castRingHom ℚ) = Ecurve ℓ)
  (hgood : ∀ p : ℕ, p.Prime → p ∉ k16S (ellFamilyM ℓ fam) → padicValRat p (Ecurve ℓ).Δ = 0)

/-- **`hloc` at `E_ℓ`** (the local half of `hE9`, PROVED from the named inputs): for any tower model `Mo` of
`ellTowerData`, with `aΛ = Mo.realA hR` and `bΛ = bLam Mo F w`, `LocalCmpPre` holds at every height-one
`(x, 𝔭)`.
* The image of `bΛ` at `x` (`aK`, `wK`, `ha`, `y`, `hy`, `hb₀`) and `hF` are discharged where `hE9` is assembled
  (lane (c)'s `kerFam_levelX`, lane (d)'s `e9FamTransport_towSpecZ` and `e9FamSpec_entry`).
* `hKC2` is the conclusion of `katoK16Ell_KC2` at `c = toR F · 2`.
* surjectivity (`e9Hloc_hfs`), degree two (`e9HlocEH2`) and SMUL-COEFF (`e9Hloc_smulCoeff`) come from the
  six-term lane's LocModel and lane (c)'s helper C. -/
theorem e9Ell_hloc (Mo : TowerModel (ellTowerData ℓ fam (NeZero.ne ℓ) hM Wm hW hgood))
    (hR : RealX2.RealSplit (ellTowerData ℓ fam (NeZero.ne ℓ) hM Wm hW hgood))
    (hN : NSW8610ii (k16S (ellFamilyM ℓ fam)))
    (hB1 : ∀ N : DiscreteModCat (GS (k16S (ellFamilyM ℓ fam))),
      EtaleGaloisCqBij (ellFamilyM ℓ fam) (etaleGaloisExactE (ellFamilyM ℓ fam)) N 1)
    (TL : RealX2.TateLink (ellTowerData ℓ fam (NeZero.ne ℓ) hM Wm hW hgood) (Ecurve ℓ))
    (hSerre : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 (Ecurve ℓ)) (hNoCM : EllNoCMQbar (Ecurve ℓ))
    (hM8 : MilneEC2Prop81C (Ecurve ℓ) (ellBadSet ℓ))
    (hK : ∀ x : Fin fam.b → ZMod 2, KatoNAProp1242 (ellFamilyM ℓ fam) (ellTate (ellTwCurve ℓ fam x) Qb)
      (katoTwInvRep (katoRTTwistRep (ellTwCurve ℓ fam x) 1)))
    (W : KatoNewformRep (Ecurve ℓ)) (Z : KatoZetaData W (ellFamilyM ℓ fam)) (F₂ Fbad : PowerSeries ℤ_[2])
    (cE : ℕ) (F : Outer.LamGroupRing fam.b) (w : Mo.kerFamilies)
    (hF : ∀ (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime],
      Outer.lamGroupToAtPrime lamHalf Outer.coeLam_mem_lamHalf x 𝔭 F =
        algebraMap lamHalf (Localization.AtPrime 𝔭) (lamOf F₂) *
          algebraMap lamHalf (Localization.AtPrime 𝔭) (lamOf Fbad))
    (aK : ∀ x : Fin fam.b → ZMod 2, e9LocDom1 ℓ fam x (e9EllXLink ℓ fam (NeZero.ne ℓ) hM Wm hW hgood x))
    (wK : ∀ k : ℕ, katoKOLevel (ellFamilyM ℓ fam) 1
      (fun m => katoNATA (famTate fam.b (Ecurve ℓ))
        (famRep ((ellTowerData ℓ fam (NeZero.ne ℓ) hM Wm hW hgood).χ₀.comp (resKS (k16S (ellFamilyM ℓ fam))))
          ((ellTowerData ℓ fam (NeZero.ne ℓ) hM Wm hW hgood).ψ.comp (resKS (k16S (ellFamilyM ℓ fam)))))
        (e9Ell_hc ℓ fam (NeZero.ne ℓ) hM Wm hW hgood) m) (k + 1) (k + 1))
    (ha : ∀ x k, (aK x).1 k = e9ChainLev x (e9Ell_hc ℓ fam (NeZero.ne ℓ) hM Wm hW hgood)
      (e9EllFamLink ℓ fam (NeZero.ne ℓ) hM Wm hW hgood) hB1 k (wK k))
    (y : ∀ x : Fin fam.b → ZMod 2,
      katoNAH (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) 1)
    (hy : ∀ x k, ((katoNAHModAddEquiv (ellFamilyM ℓ fam) 1 (concτA (Ecurve ℓ) _ (isOpen_ker_familyChar Qb fam x))
        (katoGL_concA_tors (Ecurve ℓ) _ (isOpen_ker_familyChar Qb fam x))).symm (y x)).1 (k + 1) (k + 1) =
      (katoKOKatoMap (ellFamilyM ℓ fam) 1 (k + 1) ((katoKOSheaf (ellFamilyM ℓ fam)).map
        (e9FamSpecAOf x (e9Ell_hc ℓ fam (NeZero.ne ℓ) hM Wm hW hgood)
          (e9EllChiF_eq ℓ fam (NeZero.ne ℓ) hM Wm hW hgood x).symm (isOpen_ker_familyChar Qb fam x) (k + 1)))).hom
        (wK k))
    (hb₀ : ∀ x, e9LocF ℓ fam x Mo (e9EllXLink ℓ fam (NeZero.ne ℓ) hM Wm hW hgood x) hN
      (AppE.two_mem_ellS ℓ fam (NeZero.ne ℓ)) (e9Hloc_smulCoeff ℓ fam x)
      ⟨_, towLamX_mem_ker Mo x (Mo.kerLimEquiv.symm w)⟩ = (2 : cycIwasawaRing) • aK x)
    (hKC2 : ∀ (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime],
      (katoK16EllConeData ℓ (NeZero.ne ℓ) fam x 𝔭).f₁
        ((Outer.lamGroupToAtPrime lamHalf Outer.coeLam_mem_lamHalf x 𝔭 F * 2) •
          katoConeClass (katoELConeMj ℓ (NeZero.ne ℓ) fam x 𝔭) (y x)) =
      (katoK16EllConeData ℓ (NeZero.ne ℓ) fam x 𝔭).f₁
        ((Outer.lamGroupToAtPrime lamHalf Outer.coeLam_mem_lamHalf x 𝔭 F * 2 *
          ∏ q ∈ @Finset.filter (ellCone ℓ fam x 𝔭).ι (fun q => katoK16EllType ℓ fam x q = .inactiveGood)
            (fun _ => instDecidableEqOddPrimeType _ _) Finset.univ, katoK16EllE ℓ fam x 𝔭 q) •
          katoK16EllY 𝔭 W Z (ellψ fam x) (ellψ₂ fam x) (ellψ_spec fam x)))
    (hB2 : ∀ N : DiscreteModCat (GS (k16S (ellFamilyM ℓ fam))),
      EtaleGaloisCqBij (ellFamilyM ℓ fam) (etaleGaloisExactE (ellFamilyM ℓ fam)) N 2) :
    ∀ (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime], 𝔭.height = 1 →
      Nonempty ((Mo.posModel Outer.coeLam_mem_lamHalf (TowerModel.realA hR Mo) (bLam Mo F w)).LocalCmpPre cE x
        (Localization.AtPrime 𝔭) (Outer.lamGroupToAtPrime lamHalf Outer.coeLam_mem_lamHalf x 𝔭)
        (ellCone ℓ fam x 𝔭).Mj (ellY ℓ W fam Z x 𝔭) (ellF ℓ F₂ Fbad fam x 𝔭) (ellCone ℓ fam x 𝔭).H2full) := by
  intro x 𝔭 _ _
  have hb := e9Hloc_hb ℓ fam Mo x hN (AppE.two_mem_ellS ℓ fam (NeZero.ne ℓ))
    (e9EllXLink ℓ fam (NeZero.ne ℓ) hM Wm hW hgood x) (e9Hloc_smulCoeff ℓ fam x) 𝔭 cE hB1 F w
    (e9Ell_hc ℓ fam (NeZero.ne ℓ) hM Wm hW hgood) (e9EllChiF_eq ℓ fam (NeZero.ne ℓ) hM Wm hW hgood x).symm
    (e9EllFamLink ℓ fam (NeZero.ne ℓ) hM Wm hW hgood) (e9Ell_hLF' ℓ fam (NeZero.ne ℓ) hM Wm hW hgood x)
    (aK x) wK (ha x) (y x) (hy x) (hb₀ x) (ellY ℓ W fam Z x 𝔭) _ (hKC2 x 𝔭)
  have hFx : (2 : Localization.AtPrime 𝔭) ^ (cE + 1) *
      (Outer.lamGroupToAtPrime lamHalf Outer.coeLam_mem_lamHalf x 𝔭 F *
        ∏ q ∈ @Finset.filter (ellCone ℓ fam x 𝔭).ι (fun q => katoK16EllType ℓ fam x q = .inactiveGood)
          (fun _ => instDecidableEqOddPrimeType _ _) Finset.univ, katoK16EllE ℓ fam x 𝔭 q) =
      (2 : Localization.AtPrime 𝔭) ^ (cE + 1) * ellF ℓ F₂ Fbad fam x 𝔭 := by
    rw [hF x 𝔭]
  exact e9Hloc_at ℓ fam Mo x hN (AppE.two_mem_ellS ℓ fam (NeZero.ne ℓ)) hR
    (e9EllXLink ℓ fam (NeZero.ne ℓ) hM Wm hW hgood x) (e9Hloc_smulCoeff ℓ fam x) 𝔭 cE hB1 TL hSerre hNoCM
    (bLam Mo F w)
    (ellY ℓ W fam Z x 𝔭) (ellF ℓ F₂ Fbad fam x 𝔭) (e9Ell_rankMj ℓ fam hM8 hK x 𝔭)
    (e9Hloc_hfs ℓ fam Mo x hN (AppE.two_mem_ellS ℓ fam (NeZero.ne ℓ))
      (e9EllXLink ℓ fam (NeZero.ne ℓ) hM Wm hW hgood x) (e9Hloc_smulCoeff ℓ fam x) 𝔭)
    (hb.trans (congrArg (· • ellY ℓ W fam Z x 𝔭) hFx))
    (e9HlocEH2 ℓ fam Mo x hN (AppE.two_mem_ellS ℓ fam (NeZero.ne ℓ))
      (e9EllXLink ℓ fam (NeZero.ne ℓ) hM Wm hW hgood x) 𝔭 hB2)

end EllFinal

end ZInQ.Manuscript.RC.Even.AppE
