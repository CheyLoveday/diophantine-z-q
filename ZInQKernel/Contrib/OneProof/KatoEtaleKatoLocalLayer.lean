import ZInQKernel.Contrib.OneProof.KatoEtaleLocalCoefficient
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoObjects

/-! # Kato's local objects at `2`: the layer `L'_{n+1} / L'_n`

Notation: `Ω₂ = katoLCOmega2`, `L'_n = ℚ₂(ζ_{2^{n+2}}) ⊆ Ω₂` (`katoLCLn n`), `ε_n : Spec L'_n ⟶ Spec ℚ₂`,
`G_n = Gal(K_n/ℚ)`, `q₂ = katoLCQ2 n : Gal(Ω₂/ℚ₂) ↠ G_n`, `E = etaleSheafEquiv ℚ₂ Ω₂`,
`I_n = katoLCPadicInducedIso n : ε_{n*} ε_n^{-1} E^{-1} N ≅ E^{-1}(N ⊗ ℤ[G_n])`.

* `katoKL_le`: `L'_n ≤ L'_{n+1}` inside `Ω₂`; `ρ_n = katoKLRho n : Spec L'_{n+1} ⟶ Spec L'_n` with
  `ρ_n ≫ ε_n = ε_{n+1}` (`katoKLRho_comp`); the geometric points are compatible
  (`katoKL_geomPt_rho`).
* `katoKL_res_q2`: `res ∘ q₂^{(n+1)} = q₂^{(n)}`, `katoKL_cover_rel`: `act δ ≫ ρ_n = ρ_n ≫ act (res δ)`
  for the covers `katoLCCover`. Unlike the global tower, the subfields `L'_n ⊆ Ω₂` are nested and
  `q₂` is defined through the cyclotomic character, so no translation (twist) appears.
* `katoKLProj n`: the coefficient projection `N ⊗ ℤ[G_{n+1}] ⟶ N ⊗ ℤ[G_n]` (fibre sums along `res`).
* `katoKLCorSheaf n F`: `ε_{n*}` of the trace of `ρ_n`, `(ρ_n ≫ ε_n)_*(ρ_n ≫ ε_n)^{-1} F ⟶ ε_{n*} ε_n^{-1} F`.
* **(local layer lemma, sheaf form)** `katoKL_cor_proj`: under `I_{n+1}` and `I_n`, the corestriction
  sheaf map is `E^{-1}` of the coefficient projection. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.KatoDeltaComponent

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb
  katoLCOmega2Separable katoLCLnFinite katoLCLnNormal katoLCLnSeparable katoLCOmega2SeparableLn
  katoLCPadicFiniteIndex katoLCLnEtale katoLCEpsSurjective

section Fields

variable (n : ℕ)

/-- **The local fields are nested**: `L'_n = ℚ₂(ζ_{2^{n+2}}) ≤ L'_{n+1} = ℚ₂(ζ_{2^{n+3}})`. -/
theorem katoKL_le : katoLCLn n ≤ katoLCLn (n + 1) := by
  rw [IntermediateField.adjoin_simple_le_iff]
  have h2 : IsPrimitiveRoot (katoLCZeta2 (n + 1) ^ 2) (2 ^ (n + 2)) :=
    (katoLCZeta2_spec (n + 1)).pow (by positivity) (by ring)
  obtain ⟨i, -, hi⟩ := h2.eq_pow_of_pow_eq_one (katoLCZeta2_spec n).pow_eq_one
  rw [← hi]
  exact pow_mem (pow_mem (IntermediateField.mem_adjoin_simple_self ℚ_[2] _) _) _

/-- `L'_n ⟶ L'_{n+1}`, the inclusion (local instance). -/
local instance katoKLAlgebraLn : Algebra (katoLCLn n) (katoLCLn (n + 1)) :=
  (IntermediateField.inclusion (katoKL_le n)).toRingHom.toAlgebra

/-- `L'_{n+1}` as an `L'_n`-module (local instance). -/
local instance katoKLModuleLn : Module (katoLCLn n) (katoLCLn (n + 1)) :=
  (katoKLAlgebraLn n).toModule

/-- The tower `ℚ₂ ⟶ L'_n ⟶ L'_{n+1}` (local instance). -/
local instance katoKLTowerQ2 : IsScalarTower ℚ_[2] (katoLCLn n) (katoLCLn (n + 1)) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- The tower `L'_n ⟶ L'_{n+1} ⟶ Ω₂` (local instance). -/
local instance katoKLTowerOmega : IsScalarTower (katoLCLn n) (katoLCLn (n + 1)) katoLCOmega2 :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- `L'_{n+1} / L'_n` is finite (local instance). -/
local instance katoKLFinite : FiniteDimensional (katoLCLn n) (katoLCLn (n + 1)) :=
  FiniteDimensional.right ℚ_[2] (katoLCLn n) (katoLCLn (n + 1))

/-- `L'_{n+1} / L'_n` is separable (local instance). -/
local instance katoKLSeparable : Algebra.IsSeparable (katoLCLn n) (katoLCLn (n + 1)) :=
  Algebra.isSeparable_tower_top_of_isSeparable ℚ_[2] (katoLCLn n) (katoLCLn (n + 1))

/-- `L'_{n+1} / L'_n` is étale (local instance). -/
local instance katoKLEtale : Algebra.Etale (katoLCLn n) (katoLCLn (n + 1)) where
  formallyEtale := Algebra.FormallyEtale.of_isSeparable (katoLCLn n) (katoLCLn (n + 1))
  finitePresentation := Algebra.FinitePresentation.of_finiteType.mp inferInstance

/-- `Spec` of an étale algebra map is étale (local instance). -/
local instance katoKLSpecMapEtale {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.Etale A B] : Etale (Spec.map (CommRingCat.ofHom (algebraMap A B))) :=
  (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)

/-- `ρ_n : Spec L'_{n+1} ⟶ Spec L'_n`. -/
abbrev katoKLRho : Spec (CommRingCat.of (katoLCLn (n + 1))) ⟶ Spec (CommRingCat.of (katoLCLn n)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (katoLCLn n) (katoLCLn (n + 1))))

theorem katoKLRho_comp :
    katoKLRho n ≫ katoLCEps ℚ_[2] (katoLCLn n) = katoLCEps ℚ_[2] (katoLCLn (n + 1)) := by
  rw [katoKLRho, katoLCEps, katoLCEps, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← IsScalarTower.algebraMap_eq]

theorem katoKL_geomPt_rho :
    geomPt (katoLCLn (n + 1)) katoLCOmega2 ≫ katoKLRho n = geomPt (katoLCLn n) katoLCOmega2 := by
  unfold geomPt
  rw [katoKLRho, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

theorem katoKLRho_shriek : IsIso (etaleR1ShriekToStar (katoKLRho n)) :=
  katoC2ShriekToStar_isIso (R := katoLCLn n) (S := katoLCLn (n + 1))

theorem katoKLRho_exact :
    (etaleDirectImage (katoKLRho n) AddCommGrpCat.{0}).PreservesEpimorphisms :=
  katoLCDirectImage_preservesEpi (katoLCLn n) (katoLCLn (n + 1))

theorem katoKLEps_exact :
    (etaleDirectImage (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).PreservesEpimorphisms :=
  katoLCDirectImage_preservesEpi ℚ_[2] (katoLCLn n)

end Fields

section Groups

attribute [local instance] katoLCAlgebraQbar katoLCScalarTowerQbar

variable (n : ℕ)

/-- **Restriction is compatible with `q₂`**: `res (q₂^{(n+1)} σ) = q₂^{(n)} σ`. -/
theorem katoKL_res_q2 (σ : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) :
    katoTowRes n (katoLCQ2 (n + 1) σ) = katoLCQ2 n σ := by
  rw [← katoLCQ2_eq_comp, ← katoLCQ2_eq_comp, ← MonoidHom.comp_apply, katoKOB_res_comp_q]

theorem katoKL_res_q2_comp : (katoTowRes n).comp (katoLCQ2 (n + 1)) = katoLCQ2 n :=
  MonoidHom.ext (katoKL_res_q2 n)

end Groups

section Cover

attribute [local instance] katoKLAlgebraLn katoKLModuleLn katoKLTowerQ2 katoKLTowerOmega katoKLFinite
  katoKLSeparable katoKLEtale katoKLSpecMapEtale

variable (n : ℕ)

/-- **The covers are compatible with the layer**: `act δ ≫ ρ_n = ρ_n ≫ act (res δ)`. -/
theorem katoKL_cover_rel (δ : katoTowG (n + 1)) :
    (katoLCCover (n + 1)).act δ ≫ katoKLRho n = katoKLRho n ≫ (katoLCCover n).act (katoTowRes n δ) := by
  obtain ⟨σ, rfl⟩ := katoLCQ2_surjective (n + 1) δ
  rw [katoKL_res_q2, katoLCCover_act, katoLCCover_act, katoKLRho, ← Spec.map_comp, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2
  refine RingHom.ext fun x => (algebraMap (katoLCLn (n + 1)) katoLCOmega2).injective ?_
  have h1 := AlgEquiv.restrictNormal_commutes σ⁻¹ (katoLCLn (n + 1))
    (algebraMap (katoLCLn n) (katoLCLn (n + 1)) x)
  have h2 := AlgEquiv.restrictNormal_commutes σ⁻¹ (katoLCLn n) x
  rw [katoLCTau_Q2, katoLCTau_Q2]
  simp only [RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe]
  rw [h1, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, h2]

/-- Decidable equality on `G_n` (local instance). -/
local instance katoKLDecEq (n : ℕ) : DecidableEq (katoTowG n) := Classical.decEq _

/-- **The coefficient projection** `N ⊗ ℤ[G_{n+1}] ⟶ N ⊗ ℤ[G_n]` for `q₂`,
`f ↦ (γ ↦ ∑_{res δ = γ} f δ)`. -/
def katoKLProj :
    galCoindTensor (katoLCQ2 (n + 1)) (katoLCQ2_continuous (n + 1)) ⟶
      galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n) where
  app N := ObjectProperty.homMk
    { hom := AddCommGrpCat.ofHom (deltaCFibSumHom (katoTowRes n) N.obj)
      comm := fun σ => by
        ext f
        have h := deltaCFibSumHom_shift (katoLCQ2 (n + 1)) (katoTowRes n) N.obj σ f
        rw [katoKL_res_q2_comp] at h
        exact h }
  naturality N N' α := by
    ext f
    funext y
    change (∑ᶠ x, if katoTowRes n x = y then α.hom.hom.hom (f x) else 0) =
      α.hom.hom.hom (∑ᶠ x, if katoTowRes n x = y then f x else 0)
    rw [α.hom.hom.hom.map_finsum (Set.toFinite _)]
    refine finsum_congr fun x => ?_
    split_ifs
    · rfl
    · rw [map_zero]

theorem katoKLProj_app_apply (N : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2))
    (f : katoTowG (n + 1) → N.obj.V) (γ : katoTowG n) :
    ((katoKLProj n).app N).hom.hom.hom f γ = ∑ᶠ δ, if katoTowRes n δ = γ then f δ else 0 :=
  rfl

/-- `q₂^{(n)}` kills `Gal(Ω₂/L'_{n+1})`. -/
theorem katoKL_q2_phi (σ : katoLCOmega2 ≃ₐ[katoLCLn (n + 1)] katoLCOmega2) :
    katoLCQ2 n (katoLCPhi ℚ_[2] (katoLCLn (n + 1)) katoLCOmega2 σ) = 1 := by
  rw [← katoKL_res_q2, galCoind_q_phi (katoLCPhi ℚ_[2] (katoLCLn (n + 1)) katoLCOmega2)
    (katoLCQ2 (n + 1)) (katoLCQ2_ker (n + 1)) σ, map_one]

/-- Evaluation at `x ∈ G_n`, `Res_{L'_{n+1}} (N ⊗ ℤ[G_n]) ⟶ Res_{L'_{n+1}} N`, `f ↦ f x`. -/
def katoKLEval (x : katoTowG n) (N : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) :
    (katoLCRes ℚ_[2] (katoLCLn (n + 1)) katoLCOmega2).obj
        ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj N) ⟶
      (katoLCRes ℚ_[2] (katoLCLn (n + 1)) katoLCOmega2).obj N :=
  ObjectProperty.homMk
    { hom := AddCommGrpCat.ofHom (Pi.evalAddMonoidHom (fun _ : katoTowG n => N.obj.V) x)
      comm := fun τ => by
        ext f
        change (N.obj.ρ (katoLCPhi ℚ_[2] (katoLCLn (n + 1)) katoLCOmega2 τ)).asHom.hom
            (f (x * katoLCQ2 n (katoLCPhi ℚ_[2] (katoLCLn (n + 1)) katoLCOmega2 τ))) =
          (N.obj.ρ (katoLCPhi ℚ_[2] (katoLCLn (n + 1)) katoLCOmega2 τ)).asHom.hom (f x)
        rw [katoKL_q2_phi, mul_one] }

/-- The mixed components for the layer `Spec L'_{n+1} ⟶ Spec L'_n`. -/
abbrev katoKLComp (γ : katoTowG n) (F : EtaleAb (Spec (CommRingCat.of ℚ_[2]))) :=
  katoKOLAComponent (katoKLRho n) (katoLCEps ℚ_[2] (katoLCLn n)) (katoLCEps ℚ_[2] (katoLCLn (n + 1)))
    (katoKLRho_comp n) (katoLCCover n) γ F

/-- **The mixed point identity**: `σ⁻¹ • (σ • t, x̄'_n) = (t, act (q₂ σ) (ρ_n t))`. -/
theorem katoKL_mixedPt (V : (Spec (.of (katoLCLn (n + 1)))).Etale)
    (t : Fib (katoLCLn (n + 1)) katoLCOmega2 V) (σ : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) :
    (galAction ℚ_[2] katoLCOmega2).smul σ⁻¹
        (etaleFRι _ (katoGBCLift (K' := katoLCLn n) _
          ((galAction ℚ_[2] katoLCOmega2).smul σ (etaleFRι V t)))) =
      (point ℚ_[2] katoLCOmega2).fiber.map ((katoKOLAGraph (katoKLRho n)
        (katoLCEps ℚ_[2] (katoLCLn n)) (katoLCEps ℚ_[2] (katoLCLn (n + 1))) (katoKLRho_comp n)
          (katoLCCover n) (katoLCQ2 n σ)).app V) (etaleFRι V t) := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · refine ((Category.assoc _ _ _).trans (congrArg (fun k => (galOver σ⁻¹).left ≫ k)
      (pullback.lift_fst _ _ _))).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (fun k => _ ≫ k)
      (katoKOLAGraphLeft_fst (katoKLRho n) (katoLCEps ℚ_[2] (katoLCLn n))
        (katoLCEps ℚ_[2] (katoLCLn (n + 1))) (katoKLRho_comp n) (katoLCCover n)
          (katoLCQ2 n σ) V)).trans (Category.comp_id _))).symm
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (katoGBC_galOver_inv_mul σ))).trans
      (Category.id_comp _)
  · refine ((Category.assoc _ _ _).trans (congrArg (fun k => (galOver σ⁻¹).left ≫ k)
      (pullback.lift_snd _ _ _))).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (fun k => _ ≫ k)
      (katoKOLAGraphLeft_snd (katoKLRho n) (katoLCEps ℚ_[2] (katoLCLn n))
        (katoLCEps ℚ_[2] (katoLCLn (n + 1))) (katoKLRho_comp n) (katoLCCover n)
          (katoLCQ2 n σ) V)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (Over.w t)).trans
          ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ _) (katoKL_geomPt_rho n))))))).symm
    exact katoLCPadic_key n σ

/-- **Mixed level, componentwise.** After `ε_{n+1}^{-1}` and the pullback isomorphism, evaluation at
`x ∈ G_n` of `I_n` is the mixed component of index `x`. -/
theorem katoKL_component (N : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) (x : katoTowG n) :
    (etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn (n + 1))) AddCommGrpCat.{0}).map
        ((katoLCPadicInducedIso n).hom.app N) ≫
      (katoLCPullbackIso ℚ_[2] (katoLCLn (n + 1)) katoLCOmega2).hom.app
        ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj N) ≫
        (etaleSheafEquiv (katoLCLn (n + 1)) katoLCOmega2).inverse.map (katoKLEval n x N) =
    katoKLComp n x ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj N) ≫
      (katoLCPullbackIso ℚ_[2] (katoLCLn (n + 1)) katoLCOmega2).hom.app N := by
  ext1
  refine NatTrans.ext (funext fun V => ?_)
  induction V with | op V => ?_
  ext s
  apply Subtype.ext
  funext t
  refine (katoLCPadicInducedIso_apply n N _ s (etaleFRι V t) x).trans ?_
  refine ((s : (galAction ℚ_[2] katoLCOmega2).equivariantMaps N.obj _).2 _ _).symm.trans ?_
  exact congrArg (s : (galAction ℚ_[2] katoLCOmega2).equivariantMaps N.obj _).1
    ((katoKL_mixedPt n V t _).trans (congrArg (fun γ => (point ℚ_[2] katoLCOmega2).fiber.map
      ((katoKOLAGraph (katoKLRho n) (katoLCEps ℚ_[2] (katoLCLn n))
        (katoLCEps ℚ_[2] (katoLCLn (n + 1))) (katoKLRho_comp n) (katoLCCover n) γ).app V)
          (etaleFRι V t))
        (Function.surjInv_eq (katoLCQ2_surjective n) x)))

/-- Maps into `E_{L'_{n+1}}^{-1}(Res (N ⊗ ℤ[G_n]))` are determined by their composites with the
evaluations at all `x ∈ G_n`. -/
theorem katoKL_ev_ext (N : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2))
    {Z : EtaleAb (Spec (CommRingCat.of (katoLCLn (n + 1))))}
    (f g : Z ⟶ (etaleSheafEquiv (katoLCLn (n + 1)) katoLCOmega2).inverse.obj
      ((katoLCRes ℚ_[2] (katoLCLn (n + 1)) katoLCOmega2).obj
        ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj N)))
    (h : ∀ x, f ≫ (etaleSheafEquiv (katoLCLn (n + 1)) katoLCOmega2).inverse.map (katoKLEval n x N) =
      g ≫ (etaleSheafEquiv (katoLCLn (n + 1)) katoLCOmega2).inverse.map (katoKLEval n x N)) :
    f = g := by
  ext1
  refine NatTrans.ext (funext fun V => ?_)
  induction V with | op V => ?_
  ext a
  apply Subtype.ext
  funext t
  funext x
  exact congrArg (fun φ : Z ⟶ (etaleSheafEquiv (katoLCLn (n + 1)) katoLCOmega2).inverse.obj
      ((katoLCRes ℚ_[2] (katoLCLn (n + 1)) katoLCOmega2).obj N) =>
    (((φ.hom.app (op V)).hom a : (galAction (katoLCLn (n + 1)) katoLCOmega2).equivariantMaps
      ((katoLCRes ℚ_[2] (katoLCLn (n + 1)) katoLCOmega2).obj N).obj _).1 t)) (h x)

/-- `E_{L'_{n+1}}^{-1}` of (projection, evaluation at `x`) is the sum of the evaluations at the
`δ ∈ G_{n+1}` with `res δ = x`. -/
theorem katoKL_sum_eq (N : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) (x : katoTowG n) :
    (etaleSheafEquiv (katoLCLn (n + 1)) katoLCOmega2).inverse.map
        ((katoLCRes ℚ_[2] (katoLCLn (n + 1)) katoLCOmega2).map ((katoKLProj n).app N) ≫
          katoKLEval n x N) =
      ∑ δ ∈ Finset.univ.filter (fun δ => katoTowRes n δ = x),
        (etaleSheafEquiv (katoLCLn (n + 1)) katoLCOmega2).inverse.map (katoLCEval (n + 1) δ N) := by
  ext1
  refine NatTrans.ext (funext fun V => ?_)
  induction V with | op V => ?_
  ext a
  refine Eq.trans ?_ (map_sum (katoGBCEvalAt V a)
    (fun δ => (etaleSheafEquiv (katoLCLn (n + 1)) katoLCOmega2).inverse.map
      (katoLCEval (n + 1) δ N)) _).symm
  apply Subtype.ext
  funext t
  refine (finsum_eq_sum_of_fintype _).trans ?_
  erw [AddSubgroup.val_finsetSum, Finset.sum_apply]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun δ _ => ?_
  split_ifs <;> rfl

/-- **Corestriction along the layer, on `Spec ℚ₂`**: `ε_{n*}` of the trace of `ρ_n`, from
`(ρ_n ≫ ε_n)_* (ρ_n ≫ ε_n)^{-1} F` to `ε_{n*} ε_n^{-1} F`. -/
def katoKLCorSheaf (F : EtaleAb (Spec (CommRingCat.of ℚ_[2]))) :
    (etaleDirectImage (katoKLRho n ≫ katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).obj
        ((etaleOrdinaryRestriction (katoKLRho n ≫ katoLCEps ℚ_[2] (katoLCLn n))
          AddCommGrpCat.{0}).obj F) ⟶
      (etaleDirectImage (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).obj
        ((etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).obj F) :=
  (etaleTrCompDirectImageIso (katoKLRho n) (katoLCEps ℚ_[2] (katoLCLn n)) F).hom ≫
    (etaleDirectImage (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).map
      ((etaleR1Trace (katoKLRho n) (katoKLRho_shriek n)).app
        ((etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).obj F))

/-- `katoKOLA_tower_component` for the layer `Spec L'_{n+1} ⟶ Spec L'_n`. -/
theorem katoKL_cor_component (γ : katoTowG n) (F : EtaleAb (Spec (CommRingCat.of ℚ_[2]))) :
    (etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn (n + 1))) AddCommGrpCat.{0}).map
        ((katoKOBPushPullCongr (katoKLRho_comp n).symm F).hom ≫ katoKLCorSheaf n F) ≫
      katoKLComp n γ F =
    ∑ δ ∈ Finset.univ.filter (fun δ => katoTowRes n δ = γ),
      etaleGalComponent (katoLCCover (n + 1)) δ F :=
  katoKOLA_tower_component (katoKLRho n) (katoLCEps ℚ_[2] (katoLCLn n))
    (katoLCEps ℚ_[2] (katoLCLn (n + 1))) (katoKLRho_comp n) (katoLCCover n) (katoLCCover (n + 1))
    (katoTowRes n) (katoKL_cover_rel n) (katoKLRho_shriek n) γ F

/-- The left side of the local layer lemma, evaluated at `x`. -/
theorem katoKL_cor_proj_left (N : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2))
    (x : katoTowG n) :
    ((etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn (n + 1))) AddCommGrpCat.{0}).map
        ((katoKOBPushPullCongr (katoKLRho_comp n).symm
          ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj N)).hom ≫
        katoKLCorSheaf n ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj N) ≫
          (katoLCPadicInducedIso n).hom.app N) ≫
        (katoLCPullbackIso ℚ_[2] (katoLCLn (n + 1)) katoLCOmega2).hom.app
          ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj N)) ≫
        (etaleSheafEquiv (katoLCLn (n + 1)) katoLCOmega2).inverse.map (katoKLEval n x N) =
      (∑ δ ∈ Finset.univ.filter (fun δ => katoTowRes n δ = x),
        etaleGalComponent (katoLCCover (n + 1)) δ
          ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj N)) ≫
        (katoLCPullbackIso ℚ_[2] (katoLCLn (n + 1)) katoLCOmega2).hom.app N := by
  have hc := katoKL_cor_component n x ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj N)
  rw [Functor.map_comp, Category.assoc] at hc
  simp only [Functor.map_comp, Category.assoc]
  rw [katoKL_component, reassoc_of% hc]

/-- The summands of the right side of the local layer lemma. -/
theorem katoKL_cor_proj_summand (N : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2))
    (δ : katoTowG (n + 1)) :
    (etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn (n + 1))) AddCommGrpCat.{0}).map
        ((katoLCPadicInducedIso (n + 1)).hom.app N) ≫
      (katoLCPullbackIso ℚ_[2] (katoLCLn (n + 1)) katoLCOmega2).hom.app
        ((galCoindTensor (katoLCQ2 (n + 1)) (katoLCQ2_continuous (n + 1))).obj N) ≫
        (etaleSheafEquiv (katoLCLn (n + 1)) katoLCOmega2).inverse.map (katoLCEval (n + 1) δ N) =
    etaleGalComponent (katoLCCover (n + 1)) δ ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj N) ≫
      (katoLCPullbackIso ℚ_[2] (katoLCLn (n + 1)) katoLCOmega2).hom.app N :=
  katoLCPadic_component (n + 1) N δ

/-- The right side of the local layer lemma, evaluated at `x`. -/
theorem katoKL_cor_proj_right (N : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2))
    (x : katoTowG n) :
    ((etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn (n + 1))) AddCommGrpCat.{0}).map
        ((katoLCPadicInducedIso (n + 1)).hom.app N ≫
          (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map ((katoKLProj n).app N)) ≫
        (katoLCPullbackIso ℚ_[2] (katoLCLn (n + 1)) katoLCOmega2).hom.app
          ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj N)) ≫
        (etaleSheafEquiv (katoLCLn (n + 1)) katoLCOmega2).inverse.map (katoKLEval n x N) =
      (∑ δ ∈ Finset.univ.filter (fun δ => katoTowRes n δ = x),
        etaleGalComponent (katoLCCover (n + 1)) δ
          ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj N)) ≫
        (katoLCPullbackIso ℚ_[2] (katoLCLn (n + 1)) katoLCOmega2).hom.app N := by
  have nat : (etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn (n + 1))) AddCommGrpCat.{0}).map
        ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map ((katoKLProj n).app N)) ≫
        (katoLCPullbackIso ℚ_[2] (katoLCLn (n + 1)) katoLCOmega2).hom.app
          ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj N) =
      (katoLCPullbackIso ℚ_[2] (katoLCLn (n + 1)) katoLCOmega2).hom.app
          ((galCoindTensor (katoLCQ2 (n + 1)) (katoLCQ2_continuous (n + 1))).obj N) ≫
        (etaleSheafEquiv (katoLCLn (n + 1)) katoLCOmega2).inverse.map
          ((katoLCRes ℚ_[2] (katoLCLn (n + 1)) katoLCOmega2).map ((katoKLProj n).app N)) :=
    (katoLCPullbackIso ℚ_[2] (katoLCLn (n + 1)) katoLCOmega2).hom.naturality _
  rw [Functor.map_comp, Category.assoc, Category.assoc, reassoc_of% nat,
    ← (etaleSheafEquiv (katoLCLn (n + 1)) katoLCOmega2).inverse.map_comp, katoKL_sum_eq,
    Preadditive.comp_sum, Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun δ _ => ?_
  exact katoKL_cor_proj_summand n N δ

/-- **The local layer lemma (sheaf form).** Under `I_{n+1}` and `I_n`, the corestriction sheaf map
`ε_{n+1,*} ε_{n+1}^{-1} E^{-1} N ⟶ ε_{n*} ε_n^{-1} E^{-1} N` is `E^{-1}` of the coefficient projection
`N ⊗ ℤ[G_{n+1}] ⟶ N ⊗ ℤ[G_n]` (no translation is needed). -/
theorem katoKL_cor_proj (N : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) :
    (katoKOBPushPullCongr (katoKLRho_comp n).symm
        ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj N)).hom ≫
      katoKLCorSheaf n ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj N) ≫
        (katoLCPadicInducedIso n).hom.app N =
    (katoLCPadicInducedIso (n + 1)).hom.app N ≫
      (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map ((katoKLProj n).app N) := by
  apply etaleGal_restriction_faithful (katoLCEps ℚ_[2] (katoLCLn (n + 1)))
  have katoKLMono : Mono ((katoLCPullbackIso ℚ_[2] (katoLCLn (n + 1)) katoLCOmega2).hom.app
      ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj N)) :=
    inferInstanceAs (Mono ((katoLCPullbackIso ℚ_[2] (katoLCLn (n + 1)) katoLCOmega2).app
      ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj N)).hom)
  rw [← cancel_mono ((katoLCPullbackIso ℚ_[2] (katoLCLn (n + 1)) katoLCOmega2).hom.app
    ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj N))]
  apply katoKL_ev_ext n N
  intro x
  rw [katoKL_cor_proj_left, katoKL_cor_proj_right]

end Cover

end ZInQ.Manuscript.RC.KatoSupport
