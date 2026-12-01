import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9LocLim
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9TwoIso
import ZInQKernel.Contrib.OneProof.RC.Even.AppECommonModelNative
import ZInQKernel.Contrib.OneProof.KatoEtaleEllCone

/-! # E9 local model comparison: the posC-level isomorphism at `(x, 𝔭)` (degree one)

With `R = A_𝔭` (a `Λ`-algebra through `katoELAtPrimeAlgebra 𝔭`), `toR = lamGroupToAtPrime lamHalf _ x 𝔭`
and `P = twoTermComplex Mo.DA`:
* `lamGroupToAtPrime_eq_cyc`: `toR = cycToLocalization 𝔭 ∘ towLamX x`;
* `e9KerBc`: `ker (bcMat toR DA) ≃ₗ[R] ker d̄(P ⊗_{toR} R)`, with `e9KerBc_innerUnit` (base-changed cycles);
* **`e9LocPosH1 Mo x 𝔭 : ker d̄(P ⊗_{toR} R) ≃ₗ[R] R ⊗[Λ] ker DΛ`** (flatness of `Λ → A_𝔭`), with
  `e9LocPosH1_innerUnit`: the base-changed class of a `Λ[G]`-cycle `w` goes to `1 ⊗ (towLamX x ∘ w)`.
Composed with `e9LocKerLim` this is the posC-level comparison `ker d̄_R ≃ R ⊗ lim_k H¹(C⁺(X_{x,k}))`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory CategoryTheory.Limits ZInQ.Contrib.GaloisPT ZInQ.Contrib.TopDegreeDescent IwasawaLimit
  TensorProduct ZInQ.Manuscript.RC.KatoSupport

attribute [local instance] katoELAtPrimeAlgebra

variable {nb : ℕ} (x : Fin nb → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime]
  (hΛ : ∀ l : PowerSeries ℤ_[2], Outer.coeLam l ∈ lamHalf)

/-- **The factorization of `toR` through `Λ`** (PROVED). -/
theorem lamGroupToAtPrime_eq_cyc :
    Outer.lamGroupToAtPrime lamHalf hΛ x 𝔭 =
      (algebraMap cycIwasawaRing (Localization.AtPrime 𝔭)).comp (towLamX x) := by
  rw [katoELAtPrimeAlgebra_eq_cyc]
  refine RingHom.ext fun f => ?_
  change algebraMap lamHalf (Localization.AtPrime 𝔭) _ =
    algebraMap lamHalf (Localization.AtPrime 𝔭) (cycToLamHalf (K16Shapiro.iwasawaEquiv _))
  congr 1
  apply Subtype.ext
  change Outer.coeLam _ = lamToQ (K16Shapiro.iwasawaEquiv.symm (K16Shapiro.iwasawaEquiv _))
  rw [RingEquiv.symm_apply_apply]
  rfl

variable {S : Finset ℕ} {D : PosTowerData S nb} (Mo : TowerModel D)

/-- The base-change ring map `toR`. -/
abbrev e9ToR : Outer.LamGroupRing nb →+* Localization.AtPrime 𝔭 :=
  Outer.lamGroupToAtPrime lamHalf hΛ x 𝔭

theorem bcMat_toR_eq :
    bcMat (e9ToR x 𝔭 hΛ) Mo.DA = (e9DLam Mo x).map (algebraMap cycIwasawaRing (Localization.AtPrime 𝔭)) := by
  rw [e9DLam, bcMat_eq, bcMat_eq, Matrix.map_map, ← RingHom.coe_comp, ← lamGroupToAtPrime_eq_cyc x 𝔭 hΛ]

/-- The class map of the base-changed two-term complex (an isomorphism of complexes). -/
def e9KerBc : LinearMap.ker (bcMat (e9ToR x 𝔭 hΛ) Mo.DA).mulVecLin ≃ₗ[Localization.AtPrime 𝔭]
    LinearMap.ker (twoTermDbar (baseChangeComplex (e9ToR x 𝔭 hΛ) (twoTermComplex Mo.DA))) :=
  LinearEquiv.ofBijective (twoTermH1ClassMap (bcMat (e9ToR x 𝔭 hΛ) Mo.DA) (bcTwoTermHom (e9ToR x 𝔭 hΛ) Mo.DA))
    (bijective_twoTermH1ClassMap _ _ (by
      have := isIso_bcTwoTermHom (e9ToR x 𝔭 hΛ) Mo.DA
      infer_instance))

/-- **The posC-level isomorphism in degree one** (PROVED):
`ker d̄(P ⊗_{toR} A_𝔭) ≃ A_𝔭 ⊗_Λ ker DΛ`. -/
def e9LocPosH1 :
    LinearMap.ker (twoTermDbar (baseChangeComplex (e9ToR x 𝔭 hΛ) (twoTermComplex Mo.DA))) ≃ₗ[Localization.AtPrime 𝔭]
      Localization.AtPrime 𝔭 ⊗[cycIwasawaRing] LinearMap.ker (e9DLam Mo x).mulVecLin :=
  have := katoELAtPrime_flat 𝔭
  (e9KerBc x 𝔭 hΛ Mo).symm.trans
    ((LinearEquiv.ofEq _ _ (by rw [bcMat_toR_eq])).trans
      (matKerBaseChange (Localization.AtPrime 𝔭) (e9DLam Mo x)).symm)

/-- **`e9KerBc` on the base change of a `Λ[G]`-cycle** (PROVED): the reduced vector `toR ∘ w` goes to the
base-changed class `innerUnitH1 R toR P [w]`. -/
theorem e9KerBc_toR (w : LinearMap.ker Mo.DA.mulVecLin) :
    e9KerBc x 𝔭 hΛ Mo ⟨fun i => e9ToR x 𝔭 hΛ ((w : Fin Mo.n₁ → Outer.LamGroupRing nb) i),
        twoTr_ker_map _ _ w⟩ =
      innerUnitH1 (Localization.AtPrime 𝔭) (e9ToR x 𝔭 hΛ) (twoTermComplex Mo.DA)
        (twoTermH1ClassMap Mo.DA (𝟙 _) w) := by
  apply Subtype.ext
  change Submodule.Quotient.mk _ = _
  rw [innerUnitH1, bcUnitH1]
  erw [twoTermH1Map_coe_mk]
  congr 1
  refine (bcTwoTermHom_f_one (e9ToR x 𝔭 hΛ) Mo.DA
    (fun i => e9ToR x 𝔭 hΛ ((w : Fin Mo.n₁ → Outer.LamGroupRing nb) i))).trans ?_
  have h1 : (bcFinFunEquiv (e9ToR x 𝔭 hΛ) (Fin Mo.n₁))
      (fun i => e9ToR x 𝔭 hΛ ((w : Fin Mo.n₁ → Outer.LamGroupRing nb) i)) =
      bcUnitMap (e9ToR x 𝔭 hΛ) (ModuleCat.of _ (Fin Mo.n₁ → Outer.LamGroupRing nb)) w :=
    ((LinearEquiv.eq_symm_apply _).mp (bcFinFunEquiv_symm_bcUnitMap (e9ToR x 𝔭 hΛ) (Fin Mo.n₁)
      (w : Fin Mo.n₁ → Outer.LamGroupRing nb)).symm)
  exact (congrArg _ h1).trans rfl

/-- **The posC-level isomorphism on base-changed cycles** (PROVED):
`e9LocPosH1 (innerUnitH1 R toR P [w]) = 1 ⊗ (towLamX x ∘ w)`. -/
theorem e9LocPosH1_innerUnit (w : LinearMap.ker Mo.DA.mulVecLin) :
    e9LocPosH1 x 𝔭 hΛ Mo (innerUnitH1 (Localization.AtPrime 𝔭) (e9ToR x 𝔭 hΛ) (twoTermComplex Mo.DA)
        (twoTermH1ClassMap Mo.DA (𝟙 _) w)) =
      (1 : Localization.AtPrime 𝔭) ⊗ₜ[cycIwasawaRing]
        (⟨fun i => towLamX x ((w : Fin Mo.n₁ → Outer.LamGroupRing nb) i), twoTr_ker_map _ _ w⟩ :
          LinearMap.ker (e9DLam Mo x).mulVecLin) := by
  have := katoELAtPrime_flat 𝔭
  refine (congrArg (e9LocPosH1 x 𝔭 hΛ Mo) (e9KerBc_toR x 𝔭 hΛ Mo w).symm).trans ?_
  have e1 : e9LocPosH1 x 𝔭 hΛ Mo (e9KerBc x 𝔭 hΛ Mo ⟨fun i => e9ToR x 𝔭 hΛ
      ((w : Fin Mo.n₁ → Outer.LamGroupRing nb) i), twoTr_ker_map _ _ w⟩) =
      (matKerBaseChange (Localization.AtPrime 𝔭) (e9DLam Mo x)).symm
        (LinearEquiv.ofEq _ _ (by rw [bcMat_toR_eq]) ⟨fun i => e9ToR x 𝔭 hΛ
          ((w : Fin Mo.n₁ → Outer.LamGroupRing nb) i), twoTr_ker_map _ _ w⟩) :=
    congrArg (fun y => (matKerBaseChange (Localization.AtPrime 𝔭) (e9DLam Mo x)).symm
      (LinearEquiv.ofEq _ _ (by rw [bcMat_toR_eq]) y)) ((e9KerBc x 𝔭 hΛ Mo).symm_apply_apply _)
  refine e1.trans ((LinearEquiv.symm_apply_eq _).mpr (Subtype.ext ?_))
  refine Eq.trans ?_ (matKerBaseChange_tmul (Localization.AtPrime 𝔭) (e9DLam Mo x) 1 _).symm
  funext i
  refine Eq.trans ?_ (one_mul _).symm
  exact RingHom.congr_fun (lamGroupToAtPrime_eq_cyc x 𝔭 hΛ) _

/-- The class map of the identity is `twoTermHomologyOneEquiv ∘ twoTrH1Equiv` (PROVED). -/
theorem twoTermH1ClassMap_id_eq {n₁ n₂ : ℕ} {R₀ : Type} [CommRing R₀] (Dm : Matrix (Fin n₂) (Fin n₁) R₀)
    (v : LinearMap.ker Dm.mulVecLin) :
    twoTermH1ClassMap Dm (𝟙 _) v = twoTermHomologyOneEquiv (twoTermComplex Dm) (twoTrH1Equiv Dm v) :=
  ((twoTermHomologyOneEquiv (twoTermComplex Dm)).apply_symm_apply _).symm

/-- **`e9LocPosH1` on base-changed `Λ[G]`-classes**, in the `twoTrH1Equiv` form (PROVED). -/
theorem e9LocPosH1_innerUnit' (w : LinearMap.ker Mo.DA.mulVecLin) :
    e9LocPosH1 x 𝔭 hΛ Mo (innerUnitH1 (Localization.AtPrime 𝔭) (e9ToR x 𝔭 hΛ) (twoTermComplex Mo.DA)
        (twoTermHomologyOneEquiv (twoTermComplex Mo.DA) (twoTrH1Equiv Mo.DA w))) =
      (1 : Localization.AtPrime 𝔭) ⊗ₜ[cycIwasawaRing] (⟨_, towLamX_mem_ker Mo x w⟩ :
          LinearMap.ker (e9DLam Mo x).mulVecLin) := by
  rw [← twoTermH1ClassMap_id_eq]
  exact e9LocPosH1_innerUnit x 𝔭 hΛ Mo w

end ZInQ.Manuscript.RC.Even.AppE
