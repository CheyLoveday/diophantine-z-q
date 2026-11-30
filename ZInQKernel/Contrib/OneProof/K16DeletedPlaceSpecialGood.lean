import ZInQKernel.Contrib.OneProof.K16BadPlaceApproxSpecial
import ZInQKernel.Contrib.OneProof.K16CurveInputs

/-!
# K16 deleted odd places, special case S1: good inactive places

The uniform deleted-place construction uses, at an odd place `q` with inertia `I` (odd part `N`,
tame generator `F`, `HasTwoAdicFrobenius N F`) and `I`-module `T` (`ℤ₂`-linear action), the
`ℤ₂`-module

  `W = invNSub N T ⧸ frobRangeSub N F T = coker (F - 1 | T^N)`

with the Frobenius `qinv • FrW`, where `FrW` is induced by a Frobenius lift `FrT` on `T`
(`badLevelCohZ2Equiv_frob`). At a good inactive place inertia acts trivially on `T = T(χ)`
(Néron–Ogg–Shafarevich, and `χ` unramified). This file proves:

## Generic algebra (any group `G`, any `N`, `F`, trivial action)
* `invNSub_eq_top_of_triv`, `frobRangeSub_eq_bot_of_triv`: `T^N = T` and `(F - 1) T^N = 0`.
* **`goodWEquiv htriv : W ≃ₗ[ℤ₂] T`** (`goodWEquiv_mk`), and the additive form
  `goodCokerEquiv htriv : badCoker N F T ≃+ T`.
* **`goodWEquiv_frob`**: for `FrW` induced by a `ℤ₂`-linear `FrT` (`IsInducedFrob`),
  `goodWEquiv (FrW w) = FrT (goodWEquiv w)`; `isInducedFrob_of_bridge` derives `IsInducedFrob`
  from the hypotheses `hFrW'`, `hFrW` of `badLevelCohZ2Equiv_frob`.
* **`goodW_torsionFree`**: `badTors W = ⊥` when `T` is free; hence `torsExp W = 0`
  (`goodW_torsExp`), and **`goodFreeEquiv : W̄ ≃ₗ[ℤ₂] T`** with `goodFreeEquiv_frob`.
* `cycCone_det_conj`: the cone determinant `det (1 - σ⁻¹ Fr | Λ ⊗ W)` is invariant under
  `Fr`-equivariant `ℤ₂`-linear isomorphisms; `badConeDet_eq_of_equiv` (torsion-free `W`).
* **`badConeDet_good`**: `badConeDet W (c • FrW) σ = det (cycCone (c • FrT) σ)`;
  **`badConeDet_good_inactiveFr`**: with `FrT = χq • Fr₀` and `c = qinv`,
  `badConeDet W (qinv • FrW) σ = det (cycCone (inactiveFr Fr₀ χq qinv) σ)`.

## The curve inputs
* `eq_zero_of_forall_mem_twoPowSub`: in a finite free `ℤ₂`-module, `⋂ₙ 2ⁿT = 0`.
* **`K16CurveInputs.inertia_fix`**: at a good place, `ρT σ x = x` for `σ ∈ I` (from `nos`).
* **`K16CurveInputs.badConeDet_good_eulerFactor`**: for an action of `I` on `T` of the form
  `σ • t = χ(σ) ρT(σ) t` with `χ` trivial on `I`, and `FrW` induced by `χq • Fr₀`,
  `badConeDet W (qinv • FrW) σ = 1 - (a χq qinv) σ⁻¹ + qinv σ⁻²`, the expression of
  `inactive_cycCone_det_ofCurve` (`E_q(χ)`).
-/

universe u

noncomputable section

open Polynomial ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.TwoAdicCohomology

namespace ZInQ.Contrib.K16LocalCone

/-! ### Cone determinants are invariant under equivariant isomorphisms -/

section Conj

variable {X Y : Type} [AddCommGroup X] [Module ℤ_[2] X] [AddCommGroup Y] [Module ℤ_[2] Y]

theorem cycCone_conj (e : X ≃ₗ[ℤ_[2]] Y) (f : X →ₗ[ℤ_[2]] X) (g : Y →ₗ[ℤ_[2]] Y)
    (he : ∀ x, e (f x) = g (e x)) (σ : cycIwasawaRingˣ) :
    cycCone g σ = ((e.baseChange ℤ_[2] cycIwasawaRing X Y : _ ≃ₗ[cycIwasawaRing] _) :
        TensorProduct ℤ_[2] cycIwasawaRing X →ₗ[cycIwasawaRing] TensorProduct ℤ_[2] cycIwasawaRing Y) ∘ₗ
      cycCone f σ ∘ₗ
      ((e.baseChange ℤ_[2] cycIwasawaRing X Y).symm : TensorProduct ℤ_[2] cycIwasawaRing Y →ₗ[cycIwasawaRing]
        TensorProduct ℤ_[2] cycIwasawaRing X) := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro a y
  obtain ⟨x, rfl⟩ := e.surjective y
  simp only [cycCone, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.baseChange_symm_tmul, LinearEquiv.symm_apply_apply, LinearMap.sub_apply,
    Module.End.one_apply, LinearMap.smul_apply, LinearMap.baseChange_tmul, map_sub, map_smul,
    LinearEquiv.baseChange_tmul, he]

/-- **The cone determinant is invariant under `Fr`-equivariant isomorphisms.** -/
theorem cycCone_det_conj (e : X ≃ₗ[ℤ_[2]] Y) (f : X →ₗ[ℤ_[2]] X) (g : Y →ₗ[ℤ_[2]] Y)
    (he : ∀ x, e (f x) = g (e x)) (σ : cycIwasawaRingˣ) :
    LinearMap.det (cycCone f σ) = LinearMap.det (cycCone g σ) := by
  rw [cycCone_conj e f g he σ, LinearMap.det_conj]

end Conj

/-! ### Torsion-free `W` -/

section TorsionFree

variable {W : Type} [AddCommGroup W] [Module ℤ_[2] W]

/-- For torsion-free `W`, the projection `W → W̄` is an isomorphism. -/
def badFreeEquivOfTorsionFree (h : badTors W = ⊥) : badFree W ≃ₗ[ℤ_[2]] W :=
  Submodule.quotEquivOfEqBot _ h

theorem badFreeEquivOfTorsionFree_mk (h : badTors W = ⊥) (w : W) :
    badFreeEquivOfTorsionFree h (Submodule.Quotient.mk w) = w := rfl

theorem badFreeEquivOfTorsionFree_frob (h : badTors W = ⊥) (Fr : W →ₗ[ℤ_[2]] W) (x : badFree W) :
    badFreeEquivOfTorsionFree h (badFreeFr W Fr x) = Fr (badFreeEquivOfTorsionFree h x) := by
  obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ x
  rfl

/-- **Old bad places, torsion-free case** (S3): `badConeDet W Fr σ = det (cycCone Fr σ)`. -/
theorem badConeDet_eq_cycCone_det_of_torsionFree (h : badTors W = ⊥) (Fr : W →ₗ[ℤ_[2]] W)
    (σ : cycIwasawaRingˣ) : badConeDet W Fr σ = LinearMap.det (cycCone Fr σ) :=
  cycCone_det_conj (badFreeEquivOfTorsionFree h) _ _ (badFreeEquivOfTorsionFree_frob h Fr) σ

/-- For torsion-free `W` and an `Fr`-equivariant isomorphism `W ≃ V`, the local factor is the
cone determinant on `V`. -/
theorem badConeDet_eq_of_equiv {V : Type} [AddCommGroup V] [Module ℤ_[2] V] (h : badTors W = ⊥)
    (e : W ≃ₗ[ℤ_[2]] V) (Fr : W →ₗ[ℤ_[2]] W) (Fr' : V →ₗ[ℤ_[2]] V) (he : ∀ w, e (Fr w) = Fr' (e w))
    (σ : cycIwasawaRingˣ) : badConeDet W Fr σ = LinearMap.det (cycCone Fr' σ) := by
  rw [badConeDet_eq_cycCone_det_of_torsionFree h]
  exact cycCone_det_conj e Fr Fr' he σ

/-- Torsion freeness transports along linear isomorphisms. -/
theorem badTors_eq_bot_of_equiv {V : Type} [AddCommGroup V] [Module ℤ_[2] V]
    (e : W ≃ₗ[ℤ_[2]] V) (hV : badTors V = ⊥) : badTors W = ⊥ := by
  rw [eq_bot_iff]
  intro w hw
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff w).mp hw
  have hv : e w ∈ badTors V := by
    refine (Submodule.mem_torsion_iff _).mpr ⟨a, ?_⟩
    rw [Submonoid.smul_def] at ha ⊢
    rw [← map_smul, ha, map_zero]
  rw [hV, Submodule.mem_bot] at hv
  rw [Submodule.mem_bot]
  exact e.injective (hv.trans e.map_zero.symm)

/-- A free `ℤ₂`-module is torsion free. -/
theorem badTors_eq_bot_of_free [Module.Free ℤ_[2] W] : badTors W = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x).mp hx
  rw [Submonoid.smul_def] at ha
  rw [Submodule.mem_bot]
  set b := Module.Free.chooseBasis ℤ_[2] W
  apply b.repr.injective
  rw [map_zero]
  refine Finsupp.ext fun i => ?_
  have h1 := congrArg (fun y => b.repr y i) ha
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, map_zero, Finsupp.zero_apply] at h1
  rw [Finsupp.zero_apply]
  exact (mul_eq_zero.mp h1).resolve_left (nonZeroDivisors.ne_zero a.2)

end TorsionFree

/-! ### Trivial inertia action: `W = T` -/

section Good

variable {G : Type u} [Group G] (N : Subgroup G) (F : G)
  (T : Type) [AddCommGroup T] [Module ℤ_[2] T] [DistribMulAction G T] [SMulCommClass G ℤ_[2] T]

variable {N F T}

theorem invNSub_eq_top_of_triv (htriv : ∀ (g : G) (t : T), g • t = t) : invNSub N T = ⊤ := by
  rw [eq_top_iff]
  intro t _ n _
  exact htriv n t

theorem frobRangeSub_eq_bot_of_triv (htriv : ∀ (g : G) (t : T), g • t = t) :
    frobRangeSub N F T = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨y, hy⟩
  rw [Submodule.mem_bot]
  apply Subtype.ext
  rw [hy, htriv, sub_self]
  rfl

/-- **`W = coker (F - 1 | T^N) ≃ₗ[ℤ₂] T`** for a trivial inertia action. -/
def goodWEquiv (htriv : ∀ (g : G) (t : T), g • t = t) :
    (invNSub N T ⧸ frobRangeSub N F T) ≃ₗ[ℤ_[2]] T :=
  (Submodule.quotEquivOfEqBot _ (frobRangeSub_eq_bot_of_triv htriv)).trans
    ((LinearEquiv.ofEq _ _ (invNSub_eq_top_of_triv htriv)).trans Submodule.topEquiv)

theorem goodWEquiv_mk (htriv : ∀ (g : G) (t : T), g • t = t) (x : invNSub N T) :
    goodWEquiv (F := F) htriv (Submodule.Quotient.mk (p := frobRangeSub N F T) x) = (x : T) :=
  rfl

/-- The additive form: `badCoker N F T ≃+ T`. -/
def goodCokerEquiv (htriv : ∀ (g : G) (t : T), g • t = t) : badCoker N F T ≃+ T :=
  (badCokerZ2Equiv N F T).trans (goodWEquiv htriv).toAddEquiv

theorem goodCokerEquiv_mk (htriv : ∀ (g : G) (t : T), g • t = t) (x : invN N T) :
    goodCokerEquiv (F := F) htriv (QuotientAddGroup.mk (s := frobRange N F T) x) = (x : T) :=
  rfl

/-- `FrW` on `W` is induced by `FrT` on `T`. -/
def IsInducedFrob (FrT : T →ₗ[ℤ_[2]] T)
    (FrW : (invNSub N T ⧸ frobRangeSub N F T) →ₗ[ℤ_[2]] (invNSub N T ⧸ frobRangeSub N F T)) :
    Prop :=
  ∀ (x : invNSub N T) (hx : FrT x ∈ invNSub N T),
    FrW (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨FrT x, hx⟩

/-- The hypotheses `hFrW'`, `hFrW` of `badLevelCohZ2Equiv_frob` (with `FrT` `ℤ₂`-linear) say that
`FrW` is induced by `FrT`. -/
theorem isInducedFrob_of_bridge (FrT : T →ₗ[ℤ_[2]] T) (hFrT : ∀ x ∈ invN N T, FrT x ∈ invN N T)
    (FrW' : badCoker N F T →+ badCoker N F T)
    (hFrW' : ∀ x : invN N T, FrW' (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk ⟨FrT x, hFrT x x.2⟩)
    (FrW : (invNSub N T ⧸ frobRangeSub N F T) →ₗ[ℤ_[2]] (invNSub N T ⧸ frobRangeSub N F T))
    (hFrW : ∀ x, badCokerZ2Equiv N F T (FrW' x) = FrW (badCokerZ2Equiv N F T x)) :
    IsInducedFrob FrT FrW := by
  intro x hx
  have h := hFrW (QuotientAddGroup.mk ⟨x.1, x.2⟩)
  rw [hFrW', badCokerZ2Equiv_mk, badCokerZ2Equiv_mk] at h
  exact h.symm

theorem goodWEquiv_frob (htriv : ∀ (g : G) (t : T), g • t = t) (FrT : T →ₗ[ℤ_[2]] T)
    (FrW : (invNSub N T ⧸ frobRangeSub N F T) →ₗ[ℤ_[2]] (invNSub N T ⧸ frobRangeSub N F T))
    (hFr : IsInducedFrob FrT FrW) (w : invNSub N T ⧸ frobRangeSub N F T) :
    goodWEquiv htriv (FrW w) = FrT (goodWEquiv htriv w) := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ w
  have hx : FrT x ∈ invNSub N T := fun n _ => htriv n (FrT x)
  rw [Submodule.mkQ_apply, hFr x hx, goodWEquiv_mk, goodWEquiv_mk]

theorem goodWEquiv_smul_frob (htriv : ∀ (g : G) (t : T), g • t = t) (FrT : T →ₗ[ℤ_[2]] T)
    (FrW : (invNSub N T ⧸ frobRangeSub N F T) →ₗ[ℤ_[2]] (invNSub N T ⧸ frobRangeSub N F T))
    (hFr : IsInducedFrob FrT FrW) (c : ℤ_[2]) (w : invNSub N T ⧸ frobRangeSub N F T) :
    goodWEquiv htriv ((c • FrW) w) = (c • FrT) (goodWEquiv htriv w) := by
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, goodWEquiv_frob htriv FrT FrW hFr]

/-- **`W` is torsion free** at a good inactive place (`T` free). -/
theorem goodW_torsionFree [Module.Free ℤ_[2] T] (htriv : ∀ (g : G) (t : T), g • t = t) :
    badTors (invNSub N T ⧸ frobRangeSub N F T) = ⊥ :=
  badTors_eq_bot_of_equiv (goodWEquiv htriv) badTors_eq_bot_of_free

theorem goodW_torsExp [Module.Free ℤ_[2] T] [Module.Finite ℤ_[2] T]
    (htriv : ∀ (g : G) (t : T), g • t = t) :
    torsExp (invNSub N T ⧸ frobRangeSub N F T) = 0 :=
  torsExp_eq_zero_of_torsionFree _ (goodW_torsionFree htriv)

/-- **`W̄ ≃ₗ[ℤ₂] T`** at a good inactive place. -/
def goodFreeEquiv [Module.Free ℤ_[2] T] (htriv : ∀ (g : G) (t : T), g • t = t) :
    badFree (invNSub N T ⧸ frobRangeSub N F T) ≃ₗ[ℤ_[2]] T :=
  (badFreeEquivOfTorsionFree (goodW_torsionFree htriv)).trans (goodWEquiv htriv)

theorem goodFreeEquiv_frob [Module.Free ℤ_[2] T] (htriv : ∀ (g : G) (t : T), g • t = t)
    (FrT : T →ₗ[ℤ_[2]] T)
    (FrW : (invNSub N T ⧸ frobRangeSub N F T) →ₗ[ℤ_[2]] (invNSub N T ⧸ frobRangeSub N F T))
    (hFr : IsInducedFrob FrT FrW) (x : badFree (invNSub N T ⧸ frobRangeSub N F T)) :
    goodFreeEquiv htriv (badFreeFr _ FrW x) = FrT (goodFreeEquiv htriv x) := by
  simp only [goodFreeEquiv, LinearEquiv.trans_apply, badFreeEquivOfTorsionFree_frob]
  exact goodWEquiv_frob htriv FrT FrW hFr _

/-- **S1, cone determinant**: `badConeDet W (c • FrW) σ = det (cycCone (c • FrT) σ)`. -/
theorem badConeDet_good [Module.Free ℤ_[2] T] (htriv : ∀ (g : G) (t : T), g • t = t)
    (FrT : T →ₗ[ℤ_[2]] T)
    (FrW : (invNSub N T ⧸ frobRangeSub N F T) →ₗ[ℤ_[2]] (invNSub N T ⧸ frobRangeSub N F T))
    (hFr : IsInducedFrob FrT FrW) (c : ℤ_[2]) (σ : cycIwasawaRingˣ) :
    badConeDet _ (c • FrW) σ = LinearMap.det (cycCone (c • FrT) σ) :=
  badConeDet_eq_of_equiv (goodW_torsionFree htriv) (goodWEquiv htriv) _ _
    (goodWEquiv_smul_frob htriv FrT FrW hFr c) σ

/-- **S1, cone determinant, `inactiveFr` form**: with `FrW` induced by `χq • Fr₀` (the Frobenius
of `T(χ)`), `badConeDet W (qinv • FrW) σ = det (cycCone (inactiveFr Fr₀ χq qinv) σ)`. -/
theorem badConeDet_good_inactiveFr [Module.Free ℤ_[2] T] (htriv : ∀ (g : G) (t : T), g • t = t)
    (Fr₀ : T →ₗ[ℤ_[2]] T) (χq qinv : ℤ_[2])
    (FrW : (invNSub N T ⧸ frobRangeSub N F T) →ₗ[ℤ_[2]] (invNSub N T ⧸ frobRangeSub N F T))
    (hFr : IsInducedFrob (χq • Fr₀) FrW) (σ : cycIwasawaRingˣ) :
    badConeDet _ (qinv • FrW) σ = LinearMap.det (cycCone (inactiveFr Fr₀ χq qinv) σ) := by
  rw [badConeDet_good htriv _ FrW hFr qinv σ, inactiveFr, smul_smul, mul_comm]

end Good

/-! ### `⋂ₙ 2ⁿT = 0` for finite free `T` -/

section Krull

theorem padicInt_eq_zero_of_forall_dvd {x : ℤ_[2]} (h : ∀ n : ℕ, ∃ c : ℤ_[2], x = 2 ^ n * c) :
    x = 0 := by
  by_contra hx
  have hmem : x ∈ Ideal.span {((2 : ℕ) : ℤ_[2]) ^ (x.valuation + 1)} := by
    obtain ⟨c, hc⟩ := h (x.valuation + 1)
    rw [Ideal.mem_span_singleton]
    exact ⟨c, by rw [Nat.cast_ofNat]; exact hc⟩
  have hle := (PadicInt.mem_span_pow_iff_le_valuation x hx (x.valuation + 1)).mp hmem
  omega

/-- In a finite free `ℤ₂`-module, an element of every `2ⁿT` is zero. -/
theorem eq_zero_of_forall_mem_twoPowSub {T : Type} [AddCommGroup T] [Module ℤ_[2] T]
    [Module.Free ℤ_[2] T] {x : T} (h : ∀ n : ℕ, x ∈ twoPowSub T n) : x = 0 := by
  set b := Module.Free.chooseBasis ℤ_[2] T
  apply b.repr.injective
  rw [map_zero]
  refine Finsupp.ext fun i => ?_
  rw [Finsupp.zero_apply]
  apply padicInt_eq_zero_of_forall_dvd
  intro n
  obtain ⟨y, hy⟩ := mem_twoPowSub.mp (h n)
  refine ⟨b.repr y i, ?_⟩
  rw [← hy, map_nsmul, Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

end Krull

/-! ### The curve inputs -/

section Place

open CategoryTheory NumberField IsLocalRing
open ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Contrib.TwoAdicInertia

variable {K : Type} [Field K] [NumberField K] {M : ℕ} [NeZero M]
variable {v : oddClosedSupport K M}

variable {Ω : Type} [Field Ω] [Algebra (katoOddPlaceLocalRing K v) Ω]
  [Algebra (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) Ω]

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra

variable {Ω' : Type} [Field Ω'] [Algebra (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (FractionRing (katoOddPlaceLocalRing K v)) Ω']
  [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (katoOddPlaceStrict K v Ω) Ω']
  [IsScalarTower (katoOddPlaceStrict K v Ω) (FractionRing (katoOddPlaceStrict K v Ω)) Ω']

variable [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsSepClosure (FractionRing (katoOddPlaceStrict K v Ω)) Ω']

namespace K16CurveInputs

variable {T : Type} [AddCommGroup T] [Module ℤ_[2] T] [Module.Free ℤ_[2] T] [Module.Finite ℤ_[2] T]
  {ρT : katoOddPlaceD K v Ω Ω' →* AddMonoid.End T} {Fr₀ : T →ₗ[ℤ_[2]] T} {a : ℤ} {q : ℕ}
  {Φ : katoOddPlaceD K v Ω Ω'} {good active : Prop} {ε : katoOddPlaceD K v Ω Ω' →* ℤˣ}

omit [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
  (FractionRing (katoOddPlaceStrict K v Ω)) Ω'] in
/-- **Inertia fixes `T` exactly** at a good place (from `nos` and `⋂ₙ 2ⁿT = 0`). -/
theorem inertia_fix (h : K16CurveInputs K v Ω Ω' ρT Fr₀ a q Φ good active ε) (hg : good) :
    ∀ σ ∈ katoOddPlaceI K v Ω Ω', ∀ x : T, ρT σ x = x := by
  intro σ hσ x
  rw [← sub_eq_zero]
  exact eq_zero_of_forall_mem_twoPowSub fun n => h.nos hg n σ hσ x

omit [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
  (FractionRing (katoOddPlaceStrict K v Ω)) Ω'] in
/-- The action `σ • t = χ(σ) ρT(σ) t` of inertia on `T(χ)`, for `χ` trivial on inertia, is
trivial. -/
theorem twist_triv (h : K16CurveInputs K v Ω Ω' ρT Fr₀ a q Φ good active ε) (hg : good)
    (χ : katoOddPlaceD K v Ω Ω' →* ℤ_[2]ˣ) (hχI : ∀ σ ∈ katoOddPlaceI K v Ω Ω', χ σ = 1)
    [DistribMulAction (katoOddPlaceI K v Ω Ω') T]
    (hact : ∀ (g : katoOddPlaceI K v Ω Ω') (t : T),
      g • t = ((χ (g : katoOddPlaceD K v Ω Ω') : ℤ_[2]ˣ) : ℤ_[2]) • ρT g t) :
    ∀ (g : katoOddPlaceI K v Ω Ω') (t : T), g • t = t := by
  intro g t
  rw [hact, hχI _ g.2, h.inertia_fix hg _ g.2, Units.val_one, one_smul]

omit [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
  (FractionRing (katoOddPlaceStrict K v Ω)) Ω'] in
/-- **S1 with the curve inputs**: at a good inactive place, for the inertia module `T(χ)`
(`σ • t = χ(σ) ρT(σ) t`, `χ` unramified), any `N`, `F`, and `FrW` induced by `χq • Fr₀`,
`badConeDet W (qinv • FrW) σ = 1 - (a χq qinv) σ⁻¹ + qinv σ⁻² = E_q(χ)`. -/
theorem badConeDet_good_eulerFactor (h : K16CurveInputs K v Ω Ω' ρT Fr₀ a q Φ good active ε)
    (hg : good) (b : Module.Basis (Fin 2) ℤ_[2] T)
    (χ : katoOddPlaceD K v Ω Ω' →* ℤ_[2]ˣ) (hχI : ∀ σ ∈ katoOddPlaceI K v Ω Ω', χ σ = 1)
    [DistribMulAction (katoOddPlaceI K v Ω Ω') T] [SMulCommClass (katoOddPlaceI K v Ω Ω') ℤ_[2] T]
    (hact : ∀ (g : katoOddPlaceI K v Ω Ω') (t : T),
      g • t = ((χ (g : katoOddPlaceD K v Ω Ω') : ℤ_[2]ˣ) : ℤ_[2]) • ρT g t)
    (N : Subgroup (katoOddPlaceI K v Ω Ω')) (F : katoOddPlaceI K v Ω Ω')
    (χq qinv : ℤ_[2]) (hχ : χq ^ 2 = 1) (hqinv : (q : ℤ_[2]) * qinv = 1)
    (FrW : (invNSub N T ⧸ frobRangeSub N F T) →ₗ[ℤ_[2]] (invNSub N T ⧸ frobRangeSub N F T))
    (hFr : IsInducedFrob (χq • Fr₀) FrW) (σ : cycIwasawaRingˣ) :
    badConeDet _ (qinv • FrW) σ =
      1 - algebraMap ℤ_[2] cycIwasawaRing (((a : ℤ) : ℤ_[2]) * χq * qinv) *
          ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) +
        algebraMap ℤ_[2] cycIwasawaRing qinv * ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) ^ 2 := by
  rw [badConeDet_good_inactiveFr (h.twist_triv hg χ hχI hact) Fr₀ χq qinv FrW hFr σ]
  exact inactive_cycCone_det_ofCurve h hg b χq qinv hχ hqinv σ

end K16CurveInputs

end Place

end ZInQ.Contrib.K16LocalCone
