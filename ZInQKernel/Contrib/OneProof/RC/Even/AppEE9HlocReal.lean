import Mathlib.CategoryTheory.CofilteredSystem
import Mathlib.CategoryTheory.Functor.OfSequence
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosCohToPosNat
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosTowTrans
import ZInQKernel.Contrib.OneProof.RC.Even.AppEX2Global

/-!
# E9 hloc: compatible lifts along a tower (compactness)

`e9_lift_compatible`: in a tower of maps `c_k : B_k → C_k` with finite `B_k`, a compatible family `z` with every
`z_k` in the image of `c_k` lifts to a compatible family `b` (sections of an inverse system of finite nonempty sets
are nonempty). `e9_lift_compatible_zero`: in particular, a compatible family that is levelwise in the image of
`r_k : A_k → B_k` (finite `A_k`) comes from a compatible family of `A`.
-/

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory

universe u

/-- **Compatible lifts** through a compatible system of maps with finite sources. -/
theorem e9_lift_compatible {B C : ℕ → Type u} [∀ k, Finite (B k)] (tB : ∀ k, B (k + 1) → B k)
    (tC : ∀ k, C (k + 1) → C k) (c : ∀ k, B k → C k) (hc : ∀ k b, c k (tB k b) = tC k (c (k + 1) b))
    (z : ∀ k, C k) (hz : ∀ k, tC k (z (k + 1)) = z k) (hr : ∀ k, ∃ b, c k b = z k) :
    ∃ b : ∀ k, B k, (∀ k, tB k (b (k + 1)) = b k) ∧ ∀ k, c k (b k) = z k := by
  let X : ℕ → Type u := fun k => {b : B k // c k b = z k}
  let f : ∀ k, X (k + 1) ⟶ X k := fun k =>
    TypeCat.ofHom (fun b : X (k + 1) => (⟨tB k b.1, by rw [hc, b.2, hz]⟩ : X k))
  let F : ℕᵒᵖ ⥤ Type u := Functor.ofOpSequence f
  have hfin : ∀ j : ℕᵒᵖ, Finite (F.obj j) := fun j => Subtype.finite
  have hne : ∀ j : ℕᵒᵖ, Nonempty (F.obj j) := fun j =>
    let ⟨b, hb⟩ := hr j.unop
    ⟨(⟨b, hb⟩ : X j.unop)⟩
  obtain ⟨s, hs⟩ := nonempty_sections_of_finite_inverse_system F
  refine ⟨fun k => (s (Opposite.op k) : X k).1, fun k => ?_, fun k => (s (Opposite.op k) : X k).2⟩
  have h := hs (homOfLE (Nat.le_succ k)).op
  rw [Functor.ofOpSequence_map_homOfLE_succ] at h
  exact congrArg Subtype.val h

/-! ### `cohomologyToPos` in degree zero, on invariant vectors -/

section C2P

variable {R : Type} [Ring R] [TopologicalSpace R] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (H : Subgroup G)

/-- `H⁰ ≃ invariants`, read in `ModuleCat R`. -/
noncomputable abbrev e9ZeroEquiv {G' : Type} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
    (A : TopRep R G') :=
  ((forget₂ (TopModuleCat R) (ModuleCat R)).mapIso (ContinuousCohomology.zeroIso A)).toLinearEquiv

/-- **`cohomologyToPos` in degree zero, on `H`-invariant vectors.** -/
noncomputable def e9C2P (X : TopRep R G) (v : (TopRep.res (subgroupInclusion H : H →* G) X).ρ.invariants) :
    (posComplex X H).homology 1 :=
  (cohomologyToPos X H 0).hom ((e9ZeroEquiv (TopRep.res (subgroupInclusion H : H →* G) X)).symm v)

/-- **The kernel of `posToCohomology` is the image of the invariants.** -/
theorem e9C2P_of_posToCoh (X : TopRep R G) (z : (posComplex X H).homology 1)
    (hz : (posToCohomology X H 1).hom z = 0) : ∃ v, e9C2P H X v = z := by
  have hex := (ShortComplex.moduleCat_exact_iff_ker_sub_range _).mp
    (exact_cohomologyToPos_posToCohomology X H 0)
  have hz' : z ∈ LinearMap.ker (posToCohomology X H (0 + 1)).hom := hz
  obtain ⟨c, hc⟩ := hex hz'
  refine ⟨e9ZeroEquiv (TopRep.res (subgroupInclusion H : H →* G) X) c, ?_⟩
  rw [e9C2P, LinearEquiv.symm_apply_apply]
  exact hc

/-- **Naturality of `e9C2P` in the coefficients.** -/
theorem e9C2P_natural {X Y : TopRep R G} (f : X ⟶ Y)
    (v : (TopRep.res (subgroupInclusion H : H →* G) X).ρ.invariants) :
    (HomologicalComplex.homologyMap (posCoeffMap H f) 1).hom (e9C2P H X v) =
      e9C2P H Y ((subgroupResHom f H).hom.mapInvariants v) := by
  have h1 := congrArg (fun φ => φ.hom ((e9ZeroEquiv (TopRep.res (subgroupInclusion H : H →* G) X)).symm v))
    (cohomologyToPos_naturality f H 0)
  have h2 := congrArg (fun φ => ((forget₂ (TopModuleCat R) (ModuleCat R)).map φ).hom
      ((e9ZeroEquiv (TopRep.res (subgroupInclusion H : H →* G) X)).symm v))
    (TauCeti.ContinuousCohomology.coeffMap_comp_zeroIso_hom (subgroupResHom f H))
  simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at h1 h2
  rw [e9C2P]
  refine Eq.trans h1.symm ?_
  change (cohomologyToPos Y H 0).hom _ = (cohomologyToPos Y H 0).hom
    ((e9ZeroEquiv (TopRep.res (subgroupInclusion H : H →* G) Y)).symm _)
  congr 1
  apply (e9ZeroEquiv (TopRep.res (subgroupInclusion H : H →* G) Y)).injective
  rw [LinearEquiv.apply_symm_apply]
  refine h2.trans ?_
  have h3 : (ModuleCat.Hom.hom ((forget₂ (TopModuleCat R) (ModuleCat R)).map
      (ContinuousCohomology.zeroIso (TopRep.res (subgroupInclusion H : H →* G) X)).hom))
      ((e9ZeroEquiv (TopRep.res (subgroupInclusion H : H →* G) X)).symm v) = v :=
    (e9ZeroEquiv (TopRep.res (subgroupInclusion H : H →* G) X)).apply_symm_apply v
  rw [h3]
  rfl

/-- **The kernel of `e9C2P` consists of `G`-invariant vectors.** -/
theorem e9C2P_eq_zero (X : TopRep R G) (v : (TopRep.res (subgroupInclusion H : H →* G) X).ρ.invariants)
    (hv : e9C2P H X v = 0) : ∃ w : X.ρ.invariants, (w : X) = (v : X) := by
  have hex := (ShortComplex.moduleCat_exact_iff_ker_sub_range _).mp
    (exact_resCohomology_cohomologyToPos X H 0)
  have hv' : (e9ZeroEquiv (TopRep.res (subgroupInclusion H : H →* G) X)).symm v ∈
      LinearMap.ker (cohomologyToPos X H 0).hom := hv
  obtain ⟨c, hc⟩ := hex hv'
  refine ⟨e9ZeroEquiv X c, ?_⟩
  have h2 := congrArg (fun φ => ((forget₂ (TopModuleCat R) (ModuleCat R)).map φ).hom c)
    (TauCeti.ContinuousCohomology.map_comp_zeroIso_hom (subgroupInclusion H)
      (𝟙 (TopRep.res (subgroupInclusion H : H →* G) X)))
  simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at h2
  have h3 : (ModuleCat.Hom.hom ((forget₂ (TopModuleCat R) (ModuleCat R)).map
      (ContinuousCohomology.zeroIso (TopRep.res (subgroupInclusion H : H →* G) X)).hom))
      ((resCohomology X H 0).hom c) = v := by
    rw [hc]
    exact (e9ZeroEquiv (TopRep.res (subgroupInclusion H : H →* G) X)).apply_symm_apply v
  have h4 := h3.symm.trans h2
  exact (congrArg Subtype.val h4).symm

end C2P

/-! ### The real tower -/

section Tower

open ZInQ.Contrib.GaloisPT ZInQ.Manuscript.RC.IwasawaLimit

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

variable {S : Finset ℕ} {nb : ℕ} (D : PosTowerData S nb) (x : Fin nb → ZMod 2)

theorem e9R_mem_invH (k : ℕ) (v : towMx D x k) :
    v ∈ (TopRep.res (subgroupInclusion (HrealS S) : HrealS S →* GS S)
      (TauCeti.ofDiscreteModule ℤ (GS S) (towMx D x k))).ρ.invariants ↔
      v ∈ (RealX2.towRepR D x k).ρ.invariants :=
  Iff.rfl

theorem e9R_mem_invG (k : ℕ) (v : towMx D x k) :
    v ∈ (TauCeti.ofDiscreteModule ℤ (GS S) (towMx D x k)).ρ.invariants ↔
      v ∈ (RealX2.towRep D x k).ρ.invariants :=
  Iff.rfl

/-- **`H_ℝ` has two elements** once `2 ∈ S` (complex conjugation acts nontrivially on `K_S`). -/
theorem e9_card_hrealS (hS : 2 ∈ S) [Fintype (HrealS S)] : Fintype.card (HrealS S) = 2 := by
  rw [Fintype.card_eq_nat_card, ← ZInQ.Contrib.GaloisPT.natCard_GR]
  exact (Nat.card_congr (MonoidHom.ofInjective (ZInQ.Contrib.GaloisPT.locMapR_injective S hS)).toEquiv).symm

/-- The `ℤ`-form coefficient representation at level `k`. -/
noncomputable abbrev e9RT (k : ℕ) : TopRep ℤ (GS S) := TauCeti.ofDiscreteModule ℤ (GS S) (towMx D x k)

/-- The transition `towMxMu` as a morphism of `ℤ`-form representations. -/
noncomputable abbrev e9RMu (k : ℕ) : e9RT D x (k + 1) ⟶ e9RT D x k :=
  posTrCoeffZ (RealX2.towMxMu D x k) (RealX2.towMxMu_gsmul D x k)

/-- The `H_ℝ`-invariants at level `k`. -/
noncomputable abbrev e9RInv (k : ℕ) := (TopRep.res (subgroupInclusion (HrealS S) : HrealS S →* GS S) (e9RT D x k)).ρ.invariants

theorem e9RInv_finite (k : ℕ) : Finite (e9RInv D x k) :=
  Finite.of_injective (β := towMx D x k) (fun w => w.1) Subtype.val_injective

/-- **Compatible kernel families are real.** A compatible family in the kernels of `posToCohomology` on the
`ℤ`-form positive complexes of the tower is levelwise `cohomologyToPos` of `a_k • realGen_k`, for a compatible
family `a` of the cyclotomic levels. -/
theorem e9Real_ker_family (hR : RealX2.RealSplit D)
    (z : ∀ k, (posComplex (e9RT D x k) (HrealS S)).homology 1)
    (hz : ∀ k, (HomologicalComplex.homologyMap (posCoeffMap (HrealS S) (e9RMu D x k)) 1).hom (z (k + 1)) = z k)
    (h0 : ∀ k, (posToCohomology (e9RT D x k) (HrealS S) 1).hom (z k) = 0) :
    ∃ a : ∀ k, cycLevel (k + 1), (∀ k, cycTransition (k + 1) (a (k + 1)) = a k) ∧
      ∀ k, ∃ w : e9RInv D x k, (w.1 : towMx D x k) = a k • RealX2.realGen x hR k ∧
        e9C2P (HrealS S) (e9RT D x k) w = z k := by
  have hfin : ∀ k, Finite (e9RInv D x k) := e9RInv_finite D x
  obtain ⟨b, hbc, hbz⟩ := e9_lift_compatible (B := fun k => e9RInv D x k)
    (C := fun k => (posComplex (e9RT D x k) (HrealS S)).homology 1)
    (fun k => (subgroupResHom (e9RMu D x k) (HrealS S)).hom.mapInvariants)
    (fun k => (HomologicalComplex.homologyMap (posCoeffMap (HrealS S) (e9RMu D x k)) 1).hom)
    (fun k => e9C2P (HrealS S) (e9RT D x k))
    (fun k b => (e9C2P_natural (HrealS S) (e9RMu D x k) b).symm) z hz
    (fun k => e9C2P_of_posToCoh (HrealS S) (e9RT D x k) (z k) (h0 k))
  have hcomp : ∀ k, RealX2.towMxMu D x k ((b (k + 1)).1 : towMx D x (k + 1)) = ((b k).1 : towMx D x k) :=
    fun k => congrArg Subtype.val (hbc k)
  obtain ⟨a, ha, hav⟩ := (RealX2.real_family_iff x hR (fun k => ((b k).1 : towMx D x k))).mp
    ⟨fun k => (b k).2, hcomp⟩
  exact ⟨a, ha, fun k => ⟨b k, hav k, hbz k⟩⟩

/-- **Torsion-freeness of the real family.** If `cohomologyToPos` kills `a_k • realGen_k` at every level for a
compatible family `a`, then `a = 0`. -/
theorem e9Real_tf {E : WeierstrassCurve ℚ} [E.IsElliptic] (L : RealX2.TateLink D E)
    (hSerre : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 E) (hNoCM : ZInQ.Contrib.K16KatoTwist.EllNoCMQbar E)
    (hR : RealX2.RealSplit D) (a : ∀ k, cycLevel (k + 1))
    (ha : ∀ k, cycTransition (k + 1) (a (k + 1)) = a k) (w : ∀ k, e9RInv D x k)
    (hw : ∀ k, ((w k).1 : towMx D x k) = a k • RealX2.realGen x hR k)
    (h0 : ∀ k, e9C2P (HrealS S) (e9RT D x k) (w k) = 0) : a = 0 := by
  have hG : ∀ k, a k • RealX2.realGen x hR k ∈ (RealX2.towRep D x k).ρ.invariants := fun k => by
    obtain ⟨u, hu⟩ := e9C2P_eq_zero (HrealS S) (e9RT D x k) (w k) (h0 k)
    rw [← hw k]
    have hu' : ((w k).1 : towMx D x k) = (u.1 : towMx D x k) := hu.symm
    rw [hu']
    exact u.2
  have hc : ∀ k, RealX2.towMxMu D x k (a (k + 1) • RealX2.realGen x hR (k + 1)) =
      a k • RealX2.realGen x hR k := fun k => by
    rw [RealX2.towMxMu_smul, RealX2.towMxMu_realGen, ha]
  have h := RealX2.global_family_zero x L hSerre hNoCM (fun k => a k • RealX2.realGen x hR k) hG hc
  exact RealX2.real_family_unique x hR a 0 (fun k => by rw [h k, Pi.zero_apply, zero_smul])

/-! ### Levels of a module over the cyclotomic Iwasawa ring -/

/-- The real generator at level `k`, as an `H_ℝ`-invariant vector of the `ℤ`-form representation. -/
noncomputable def e9RRealGen (hR : RealX2.RealSplit D) (k : ℕ) (a : cycLevel (k + 1)) : e9RInv D x k :=
  ⟨a • RealX2.realGen x hR k, (e9R_mem_invH D x k _).mpr (RealX2.smul_realGen_mem x hR k a)⟩

/-- `e9C2P` at the real generator, in the explicit `zeroIso` form. -/
theorem e9C2P_realGen_one (hR : RealX2.RealSplit D) (k : ℕ) :
    e9C2P (HrealS S) (e9RT D x k) (e9RRealGen D x hR k 1) =
      (cohomologyToPos (TauCeti.ofDiscreteModule ℤ (GS S) (towMx D x k)) (HrealS S) 0).hom
        (((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).mapIso (ContinuousCohomology.zeroIso
          (TopRep.res (subgroupInclusion (HrealS S) : HrealS S →* GS S)
            (TauCeti.ofDiscreteModule ℤ (GS S) (towMx D x k))))).toLinearEquiv.symm
          ⟨RealX2.realGen x hR k, (e9R_mem_invH D x k _).mpr (RealX2.realGen_mem x hR k)⟩) := by
  unfold e9C2P
  congr 2
  exact Subtype.ext (show (1 : cycLevel (k + 1)) • RealX2.realGen x hR k = RealX2.realGen x hR k from one_smul _ _)

/-- Multiplication by `r ∈ cycLevel (k + 1)` on `towMx`, as a morphism of `ℤ`-form representations. -/
noncomputable abbrev e9RMul (k : ℕ) (r : cycLevel (k + 1)) : e9RT D x k ⟶ e9RT D x k :=
  posTrCoeffZ (DistribSMul.toAddMonoidHom (towMx D x k) r) (fun σ v => (smul_comm σ r v).symm)

theorem e9RMul_c2p (hR : RealX2.RealSplit D) (k : ℕ) (r a : cycLevel (k + 1)) :
    (HomologicalComplex.homologyMap (posCoeffMap (HrealS S) (e9RMul D x k r)) 1).hom
        (e9C2P (HrealS S) (e9RT D x k) (e9RRealGen D x hR k a)) =
      e9C2P (HrealS S) (e9RT D x k) (e9RRealGen D x hR k (r * a)) := by
  rw [e9C2P_natural]
  congr 1
  apply Subtype.ext
  rw [ContIntertwiningMap.mapInvariants_apply]
  change r • (a • RealX2.realGen x hR k) = (r * a) • RealX2.realGen x hR k
  rw [mul_smul]

/-- A compatible family of the cyclotomic levels is a point of the Iwasawa ring. -/
noncomputable def e9RLamOf (a : ∀ k, cycLevel (k + 1)) (ha : ∀ k, cycTransition (k + 1) (a (k + 1)) = a k) :
    cycIwasawaRing :=
  ⟨fun n => Nat.casesOn (motive := fun n => cycLevel n) n (cycTransition 0 (a 0)) (fun m => a m), by
    intro n
    cases n with
    | zero => rfl
    | succ m => exact ha m⟩

theorem e9RLamOf_proj (a : ∀ k, cycLevel (k + 1)) (ha : ∀ k, cycTransition (k + 1) (a (k + 1)) = a k)
    (k : ℕ) : seqRingLimProj cycTransition (k + 1) (e9RLamOf a ha) = a k := rfl

theorem e9RLam_eq_zero (l : cycIwasawaRing) (h : ∀ k, seqRingLimProj cycTransition (k + 1) l = 0) : l = 0 := by
  apply Subtype.ext
  funext n
  cases n with
  | zero =>
    have h0 := seqRingLimProj_compat cycTransition 0 l
    rw [h 0, map_zero] at h0
    exact h0.symm
  | succ m => exact h m

variable {K : Type} {T : Type*} [AddCommGroup K] [Module cycIwasawaRing K] [AddCommGroup T] [Module cycIwasawaRing T]

/-- **The kernel of the degree-one comparison is spanned by the real class.** Here `lev` reads an element of `K`
through its levels in `H¹` of the `ℤ`-form positive complexes, and `f` vanishes exactly on the elements whose levels
are killed by `posToCohomology`. -/
theorem e9Real_ker_eq_span (hR : RealX2.RealSplit D)
    (lev : K →+ ∀ k, (posComplex (e9RT D x k) (HrealS S)).homology 1) (hinj : Function.Injective lev)
    (hcomp : ∀ v k, (HomologicalComplex.homologyMap (posCoeffMap (HrealS S) (e9RMu D x k)) 1).hom
      (lev v (k + 1)) = lev v k)
    (hsmul : ∀ (l : cycIwasawaRing) v k, lev (l • v) k =
      (HomologicalComplex.homologyMap (posCoeffMap (HrealS S)
        (e9RMul D x k (seqRingLimProj cycTransition (k + 1) l))) 1).hom (lev v k))
    (α : K) (hα : ∀ k, lev α k = e9C2P (HrealS S) (e9RT D x k) (e9RRealGen D x hR k 1))
    (f : K →ₗ[cycIwasawaRing] T)
    (hf : ∀ v, f v = 0 ↔ ∀ k, (posToCohomology (e9RT D x k) (HrealS S) 1).hom (lev v k) = 0) :
    LinearMap.ker f = cycIwasawaRing ∙ α := by
  have hlevα : ∀ (l : cycIwasawaRing) k, lev (l • α) k =
      e9C2P (HrealS S) (e9RT D x k) (e9RRealGen D x hR k (seqRingLimProj cycTransition (k + 1) l)) := by
    intro l k
    rw [hsmul, hα, e9RMul_c2p, mul_one]
  ext v
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro hv
    obtain ⟨a, ha, hw⟩ := e9Real_ker_family D x hR (fun k => lev v k) (hcomp v) ((hf v).mp hv)
    refine ⟨e9RLamOf a ha, hinj (funext fun k => ?_)⟩
    obtain ⟨w, hwv, hwz⟩ := hw k
    rw [hlevα, e9RLamOf_proj, ← hwz]
    congr 1
    exact Subtype.ext hwv.symm
  · rintro ⟨l, rfl⟩
    rw [LinearMap.map_smul]
    have h0 : f α = 0 := (hf α).mpr fun k => by
      rw [hα]
      exact congrArg (fun φ => φ.hom ((e9ZeroEquiv _).symm (e9RRealGen D x hR k 1)))
        (cohomologyToPos_comp_posToCohomology (e9RT D x k) (HrealS S) 0)
    rw [h0, smul_zero]

/-- **The real class is torsion-free over the Iwasawa ring.** -/
theorem e9Real_tf_lam {E : WeierstrassCurve ℚ} [E.IsElliptic] (L : RealX2.TateLink D E)
    (hSerre : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 E) (hNoCM : ZInQ.Contrib.K16KatoTwist.EllNoCMQbar E)
    (hR : RealX2.RealSplit D) (lev : K →+ ∀ k, (posComplex (e9RT D x k) (HrealS S)).homology 1)
    (hsmul : ∀ (l : cycIwasawaRing) v k, lev (l • v) k =
      (HomologicalComplex.homologyMap (posCoeffMap (HrealS S)
        (e9RMul D x k (seqRingLimProj cycTransition (k + 1) l))) 1).hom (lev v k))
    (α : K) (hα : ∀ k, lev α k = e9C2P (HrealS S) (e9RT D x k) (e9RRealGen D x hR k 1)) :
    ∀ l : cycIwasawaRing, l • α = 0 → l = 0 := by
  intro l hl
  have hz : ∀ k, e9C2P (HrealS S) (e9RT D x k)
      (e9RRealGen D x hR k (seqRingLimProj cycTransition (k + 1) l)) = 0 := by
    intro k
    rw [← mul_one (seqRingLimProj cycTransition (k + 1) l), ← e9RMul_c2p, ← hα, ← hsmul, hl, map_zero,
      Pi.zero_apply]
  have ha := e9Real_tf D x L hSerre hNoCM hR (fun k => seqRingLimProj cycTransition (k + 1) l)
    (fun k => seqRingLimProj_compat cycTransition (k + 1) l)
    (fun k => e9RRealGen D x hR k (seqRingLimProj cycTransition (k + 1) l)) (fun k => rfl) hz
  exact e9RLam_eq_zero l fun k => congrFun ha k

end Tower

/-! ### Base change along a flat algebra -/

section Flat

variable {Λ R K : Type} {T : Type*} [CommRing Λ] [CommRing R] [Algebra Λ R] [Module.Flat Λ R] [AddCommGroup K]
  [Module Λ K] [AddCommGroup T] [Module Λ T]

open TensorProduct

/-- **Kernels commute with flat base change**, for a kernel spanned by one element. -/
theorem e9_flat_ker_span (f : K →ₗ[Λ] T) (α : K) (hk : LinearMap.ker f = Λ ∙ α) :
    LinearMap.ker (f.baseChange R) = R ∙ ((1 : R) ⊗ₜ[Λ] α) := by
  have hex := Module.Flat.lTensor_exact R (LinearMap.exact_subtype_ker_map f)
  have hfα : f α = 0 := by
    rw [← LinearMap.mem_ker, hk]
    exact Submodule.mem_span_singleton_self α
  have key : ∀ t : R ⊗[Λ] ↥(LinearMap.ker f),
      ∃ c : R, c • ((1 : R) ⊗ₜ[Λ] α) = LinearMap.lTensor R (LinearMap.ker f).subtype t := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul r m =>
      have hm : (m : K) ∈ Λ ∙ α := hk ▸ m.2
      obtain ⟨l, hl⟩ := Submodule.mem_span_singleton.mp hm
      refine ⟨r * algebraMap Λ R l, ?_⟩
      rw [LinearMap.lTensor_tmul, Submodule.subtype_apply, ← hl, TensorProduct.smul_tmul', smul_eq_mul,
        mul_one, mul_comm, ← Algebra.smul_def, TensorProduct.smul_tmul]
    | add a b ha hb =>
      obtain ⟨c, hc⟩ := ha
      obtain ⟨d, hd⟩ := hb
      exact ⟨c + d, by rw [add_smul, hc, hd, map_add]⟩
  ext y
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro hy
    have hy' : LinearMap.lTensor R f y = 0 := by rw [← LinearMap.baseChange_eq_lTensor]; exact hy
    obtain ⟨t, rfl⟩ := (hex y).mp hy'
    exact key t
  · rintro ⟨r, rfl⟩
    rw [LinearMap.map_smul, LinearMap.baseChange_tmul, hfα, TensorProduct.tmul_zero, smul_zero]

/-- **Torsion-freeness survives flat base change.** -/
theorem e9_flat_tf (α : K) (htf : ∀ l : Λ, l • α = 0 → l = 0) :
    ∀ r : R, r • ((1 : R) ⊗ₜ[Λ] α) = 0 → r = 0 := by
  intro r hr
  have hg : Function.Injective (LinearMap.toSpanSingleton Λ K α) := by
    intro a b hab
    have h : (a - b) • α = 0 := by
      rw [sub_smul]
      exact sub_eq_zero.mpr hab
    exact sub_eq_zero.mp (htf _ h)
  have hinj := Module.Flat.lTensor_preserves_injective_linearMap (M := R) _ hg
  have h1 : LinearMap.lTensor R (LinearMap.toSpanSingleton Λ K α) (r ⊗ₜ[Λ] (1 : Λ)) = r • ((1 : R) ⊗ₜ[Λ] α) := by
    rw [LinearMap.lTensor_tmul, LinearMap.toSpanSingleton_apply, one_smul, TensorProduct.smul_tmul', smul_eq_mul,
      mul_one]
  have h2 : r ⊗ₜ[Λ] (1 : Λ) = 0 := hinj (by rw [h1, hr, map_zero])
  have h3 := congrArg (TensorProduct.rid Λ R) h2
  rwa [TensorProduct.rid_tmul, one_smul, map_zero] at h3

end Flat

end ZInQ.Manuscript.RC.Even.AppE
