import ZInQKernel.Contrib.OneProof.RC.Even.AppEMuDisc
import ZInQKernel.Contrib.OneProof.TopDegreeDescentFinite
import ZInQKernel.Contrib.OneProof.HochschildSerreDiscrete
import ZInQKernel.Contrib.OneProof.KatoEtaleGlueBridge
import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlCoeff
import ZInQKernel.Contrib.OneProof.GaloisKummerLocal
import ZInQKernel.Contrib.OneProof.RC.Even.AppEBoundsGlobal
import ZInQKernel.Contrib.OneProof.RC.Even.EllMilne81All
import ZInQKernel.Contrib.OneProof.RC.Even.EllMilneEcurve
import ZInQKernel.Contrib.OneProof.GaloisMaxUnramified
import ZInQKernel.Contrib.OneProof.RC.Even.FamilyCharConductor
import ZInQKernel.Contrib.OneProof.RC.Even.ConstituentOutputEll
import ZInQKernel.Contrib.OneProof.K16KatoArtinDdRInst
import ZInQKernel.Contrib.OneProof.K16EllDet
import ZInQKernel.Contrib.OneProof.RC.Even.K16CoeffActions
import ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllV26

/-!
# Appendix E, local duality at `2`: bounded invariant homomorphisms into `μ`

Write `Ω` for the algebraic closure `katoLCOmega2` of `ℚ₂`, `G₂ = Gal(Ω/ℚ₂)`, and, for a family point `x`,
`A_k` for the local coefficient module `katoLCResDecomp.obj (concA (Ecurve ℓ) χ hχ k)`: the points
`E_ℓ[2^k](Q̄)` with the action `σ · P = χ(σ) σ(P)` of the quadratic character `χ = familyChar Qb fam x`,
restricted to `G₂` along `Q̄ → Ω`. The main result `katoLocHomInv_bounded` bounds the number of
`G₂`-homomorphisms `A_k → μ` uniformly in `k`.

The route:

* **Invariants.** A bijective pairing `e : A → Hom(A, μ)` with `e (g x) (g y) = g (e x y)` injects
  `Hom_{G₂}(A, μ)` into the invariants `A^{G₂}` (`WeilTors.exists_injective_fixed_of_weilPairing`).
* **The local pairing.** The Weil pairing data on `E_ℓ[2^k](K_S)` with values in `μ_{2^∞}(K_S)`
  (`S = prime(2M)`, a headline hypothesis for `k ≥ 2`) is transported to `A_k`
  (`WeilTors.weilPairing_katoLocTors`): along `G₂ → Gal(Q̄/ℚ) → Gal(K_S/ℚ)`; by the identification
  `E_ℓ[2^k](K_S) = E_ℓ[2^k](Q̄)` (the image of `ℚ(E_ℓ[2^n])` lies in `K_S`, from `MilneEC2Prop81All`); by the
  twist (the square of a sign is `1`); and into `μ(Ω)`, where every `2^k`-th root of unity of `Ω` is the image
  of one in `K_S` (`ℚ(μ_{2^∞})` is unramified outside `2 ∈ S`).
* **Descent.** The twist isomorphism takes `A_k^{G₂}` into the `G₂`-fixed points of `E^h[2^k](Q̄)`
  (`h = fam.h x`); their images over `Ω` are fixed by `Gal(Ω/ℚ₂)`, so their coordinates lie in `ℚ₂`, and they
  are torsion points of `E^h(ℚ₂)` (`WeilTors.exists_injective_fixed_qp2Torsion`).
* **Finiteness.** `MilneADT_I_3_3 2` gives a finite-index subgroup of `E^h(ℚ₂)` isomorphic to `R^d` for a
  domain `R` of characteristic zero, so `E^h(ℚ₂)_tors` is finite. Its order, plus the orders at the levels
  `k = 0, 1` (not covered by the pairing hypothesis), is the bound.

PROVED: every declaration below. The hypotheses of `katoLocHomInv_bounded` are the headline's
`MilneEC2Prop81All`, `MilneADT_I_3_3 2` and Weil pairing binders, verbatim.
-/

namespace ZInQ.Manuscript.RC.Even.LocDual

open ZInQ.Contrib.HochschildSerre ZInQ.Contrib.TopDegreeDescent

namespace WeilTors

section Generic

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The action of `g` on a discrete module, as an additive map. -/
abbrev discAct (A : DiscMod G) (g : G) : A.obj.V →+ A.obj.V :=
  AddCommGrpCat.Hom.hom (A.obj.ρ g).asHom

theorem discAct_mul (A : DiscMod G) (g h : G) (y : A.obj.V) :
    discAct A (g * h) y = discAct A g (discAct A h y) := by
  simp only [discAct, map_mul, CategoryTheory.End.mul_asHom, AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply]

theorem discAct_one (A : DiscMod G) (y : A.obj.V) : discAct A 1 y = y := by
  simp [discAct]

theorem discAct_self_inv (A : DiscMod G) (g : G) (y : A.obj.V) : discAct A g (discAct A g⁻¹ y) = y := by
  rw [← discAct_mul, mul_inv_cancel, discAct_one]

/-- Morphisms of discrete modules commute with the actions. -/
theorem discHom_comm {A B : DiscMod G} (f : A ⟶ B) (g : G) (y : A.obj.V) :
    AddCommGrpCat.Hom.hom f.hom.hom (discAct A g y) = discAct B g (AddCommGrpCat.Hom.hom f.hom.hom y) := by
  have h := congrArg (fun t => AddCommGrpCat.Hom.hom t y) (f.hom.comm g)
  simpa using h

/-- **A perfect equivariant pairing classifies homomorphisms into `μ` by invariants**: if `e : A → Hom(A, μ)`
is bijective and `e (g x) (g y) = g (e x y)`, then `f ↦ e⁻¹ f` injects `Hom_G(A, μ)` into `A^G`. -/
theorem exists_injective_fixed_of_weilPairing {A μ : DiscMod G} (hW : WeilPairing A μ) :
    ∃ Φ : (A ⟶ μ) → {x : A.obj.V // ∀ g : G, discAct A g x = x}, Function.Injective Φ := by
  obtain ⟨e, he, heq⟩ := hW
  have hfix : ∀ (f : A ⟶ μ) (g : G),
      discAct A g (Function.surjInv he.2 (AddCommGrpCat.Hom.hom f.hom.hom)) =
        Function.surjInv he.2 (AddCommGrpCat.Hom.hom f.hom.hom) := by
    intro f g
    have hQ : e (Function.surjInv he.2 (AddCommGrpCat.Hom.hom f.hom.hom)) = AddCommGrpCat.Hom.hom f.hom.hom :=
      Function.surjInv_eq he.2 _
    apply he.1
    ext y
    have h1 := heq g (Function.surjInv he.2 (AddCommGrpCat.Hom.hom f.hom.hom)) (discAct A g⁻¹ y)
    rw [discAct_self_inv] at h1
    rw [h1, hQ, ← discHom_comm, discAct_self_inv]
  refine ⟨fun f => ⟨Function.surjInv he.2 (AddCommGrpCat.Hom.hom f.hom.hom), hfix f⟩, ?_⟩
  intro f₁ f₂ h
  have h' : Function.surjInv he.2 (AddCommGrpCat.Hom.hom f₁.hom.hom) =
      Function.surjInv he.2 (AddCommGrpCat.Hom.hom f₂.hom.hom) := congrArg Subtype.val h
  have h'' : AddCommGrpCat.Hom.hom f₁.hom.hom = AddCommGrpCat.Hom.hom f₂.hom.hom := by
    rw [← Function.surjInv_eq he.2 (AddCommGrpCat.Hom.hom f₁.hom.hom), h', Function.surjInv_eq he.2]
  exact DiscMod.hom_ext_iff.2 (fun x => congrArg (fun t => t x) h'')

/-- **Transport of a perfect equivariant pairing** along a group map `φ : G' → G`, a sign twist `χ`, an
additive identification `α` of the modules (`α (g x) = χ(g) • φ(g) (α x)`), and an injective equivariant map `j` of
the pairing targets through which every homomorphism from `A'` factors. -/
theorem weilPairing_transport {G' : Type v} [Group G'] [TopologicalSpace G']
    {A μ : DiscMod G} {A' μ' : DiscMod G'} (hW : WeilPairing A μ) (φ : G' →* G) (χ : G' → ℤˣ)
    (α : A'.obj.V ≃+ A.obj.V)
    (hα : ∀ (g : G') (x : A'.obj.V), α (discAct A' g x) = ((χ g : ℤˣ) : ℤ) • discAct A (φ g) (α x))
    (j : μ.obj.V →+ μ'.obj.V) (hj : Function.Injective j)
    (hjeq : ∀ (g : G') (z : μ.obj.V), j (discAct μ (φ g) z) = discAct μ' g (j z))
    (hfac : ∀ (f : A'.obj.V →+ μ'.obj.V) (y : A'.obj.V), ∃ z, j z = f y) :
    WeilPairing A' μ' := by
  obtain ⟨e, he, heq⟩ := hW
  let e' : A'.obj.V →+ A'.obj.V →+ μ'.obj.V :=
    { toFun := fun x => j.comp ((e (α x)).comp α.toAddMonoidHom)
      map_zero' := by ext y; simp
      map_add' := by intro a b; ext y; simp }
  have he' : ∀ x y, e' x y = j (e (α x) (α y)) := fun x y => rfl
  refine ⟨e', ⟨?_, ?_⟩, ?_⟩
  · intro x₁ x₂ h
    apply α.injective
    apply he.1
    ext w
    have h1 := congrArg (fun t : A'.obj.V →+ μ'.obj.V => t (α.symm w)) h
    simp only [he', AddEquiv.apply_symm_apply] at h1
    exact hj h1
  · intro f
    choose c hc using hfac f
    let f₀ : A'.obj.V →+ μ.obj.V :=
      { toFun := c
        map_zero' := hj (by rw [hc, map_zero, map_zero])
        map_add' := fun a b => hj (by rw [map_add, hc, hc, hc, map_add]) }
    obtain ⟨z, hz⟩ := he.2 (f₀.comp α.symm.toAddMonoidHom)
    refine ⟨α.symm z, ?_⟩
    ext y
    rw [he', AddEquiv.apply_symm_apply, hz]
    simp [f₀, hc]
  · intro g x y
    rw [he', he', hα, hα, map_zsmul e, AddMonoidHom.coe_smul, Pi.smul_apply,
      map_zsmul (e (discAct A (φ g) (α x))), smul_smul,
      ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul, heq, hjeq]

end Generic

section Specific

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.GaloisPT ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.CloudB3RC53
  ZInQ.Contrib.MilneII29Printed

/-- The embedding `K_S → Ω` (through `Q̄ → Ω`). -/
noncomputable def ksEmb (S : Finset ℕ) : ↥(KS S) →+* katoLCOmega2 :=
  (katoLEEmb.comp (KS S).val).toRingHom

theorem ksEmb_apply (S : Finset ℕ) (v : ↥(KS S)) : ksEmb S v = katoLEEmb (v : Qbar) := rfl

/-- `2`-power roots of unity of `K_S`, as roots of unity of `Ω`. -/
noncomputable def jMuMul (S : Finset ℕ) :
    ↥(twoPowUnits ↥(KS S)) →* ↥(CommGroup.torsion katoLCOmega2ˣ) where
  toFun u := ⟨Units.map (ksEmb S).toMonoidHom (u : (↥(KS S))ˣ), by
    obtain ⟨m, hm⟩ := (mem_twoPowUnits (u : (↥(KS S))ˣ)).1 u.2
    exact (CommGroup.mem_torsion _).2 (isOfFinOrder_iff_pow_eq_one.2
      ⟨2 ^ m, pow_pos two_pos m, by rw [← map_pow, hm, map_one]⟩)⟩
  map_one' := by ext; simp
  map_mul' := by intro a b; ext; simp

/-- The comparison map `μ_{2^∞}(K_S) → μ(Ω)` of discrete-module carriers. -/
noncomputable def jMu (S : Finset ℕ) :
    Additive ↥(twoPowUnits ↥(KS S)) →+ Additive ↥(CommGroup.torsion katoLCOmega2ˣ) :=
  MonoidHom.toAdditive (jMuMul S)

theorem muVal_jMu (S : Finset ℕ) (z : Additive ↥(twoPowUnits ↥(KS S))) :
    muVal (jMu S z) =
      ksEmb S (((Additive.toMul z : ↥(twoPowUnits ↥(KS S))) : (↥(KS S))ˣ) : ↥(KS S)) := rfl

theorem jMu_injective (S : Finset ℕ) : Function.Injective (jMu S) := by
  intro z w h
  have h' := congrArg muVal h
  rw [muVal_jMu, muVal_jMu] at h'
  exact Additive.toMul.injective (Subtype.ext (Units.ext ((ksEmb S).injective h')))

theorem jMu_equivariant (S : Finset ℕ) (g : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) (z : (μS S).obj.V) :
    jMu S (discAct (μS S) (((resKS S).comp katoLCIota) g) z) = discAct muDisc g (jMu S z) := by
  apply muVal_injective
  have h1 : muVal (discAct muDisc g (jMu S z)) = g (muVal (jMu S z)) := muDisc_smul g (jMu S z)
  rw [h1]
  show ksEmb S ((resKS S (katoLCIota g)) (((Additive.toMul (z : Additive ↥(twoPowUnits ↥(KS S))) :
      ↥(twoPowUnits ↥(KS S))) : (↥(KS S))ˣ) : ↥(KS S))) =
    g (ksEmb S (((Additive.toMul (z : Additive ↥(twoPowUnits ↥(KS S))) :
      ↥(twoPowUnits ↥(KS S))) : (↥(KS S))ˣ) : ↥(KS S)))
  rw [ksEmb_apply, ksEmb_apply, coe_resKS_apply, katoLEEmb_katoLCIota]

/-- Every `2^k`-th root of unity of `Ω` comes from a `2`-power root of unity of `K_S` (`2 ∈ S`). -/
theorem exists_jMu_eq (S : Finset ℕ) (h2 : 2 ∈ S) (k : ℕ) (w : muDisc.obj.V) (hw : muVal w ^ (2 ^ k) = 1) :
    ∃ z, jMu S z = w := by
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot_qbar (Qbar := Qbar) (2 ^ k) (pow_pos two_pos k)
  have hζ' : IsPrimitiveRoot (katoLEEmb ζ) (2 ^ k) :=
    hζ.map_of_injective (f := katoLEEmb) katoLEEmb.toRingHom.injective
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k two_ne_zero⟩
  obtain ⟨i, -, hi⟩ := hζ'.eq_pow_of_pow_eq_one hw
  have hz : (ζ ^ i) ^ (2 ^ k) = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hmem : ζ ^ i ∈ KS S := rootOfUnity_two_pow_mem_KS S h2 k hz
  have hne : (⟨ζ ^ i, hmem⟩ : ↥(KS S)) ≠ 0 := by
    intro h0
    have h0' : ζ ^ i = 0 := congrArg Subtype.val h0
    rw [h0', zero_pow (pow_ne_zero k two_ne_zero)] at hz
    exact zero_ne_one hz
  let u : (↥(KS S))ˣ := Units.mk0 ⟨ζ ^ i, hmem⟩ hne
  have hu : u ∈ twoPowUnits ↥(KS S) :=
    (mem_twoPowUnits u).2 ⟨k, Units.ext (Subtype.ext (by simpa [u] using hz))⟩
  refine ⟨Additive.ofMul ⟨u, hu⟩, muVal_injective ?_⟩
  rw [muVal_jMu]
  show katoLEEmb (ζ ^ i) = muVal w
  rw [map_pow, hi]

attribute [local instance] katoK16Ell_isElliptic katoK16EllM_neZero

attribute [local instance high] ZInQ.Contrib.GaloisPT.ksDecEq

variable (ℓ : ℕ) [NeZero ℓ] {N : ℕ}

/-- The discriminant of `E_ℓ` is a unit outside `S = prime(2M)`. -/
theorem ecurve_hgood_k16S (fam : BinaryFamily N) (p : ℕ) (hp : Nat.Prime p)
    (hpS : p ∉ k16S (ellFamilyM ℓ fam)) : padicValRat p (Ecurve ℓ).Δ = 0 := by
  apply AssembledV2.ellBadSet_padicValRat_Δ ℓ p hp
  intro hmem
  apply hpS
  have hM' : ellFamilyM ℓ fam = 3 * ℓ * familyF fam := rfl
  have hM : 2 * ellFamilyM ℓ fam ≠ 0 := mul_ne_zero two_ne_zero (NeZero.ne _)
  rw [k16S, Nat.mem_primeFactors]
  refine ⟨hp, ?_, hM⟩
  rw [hM']
  simp only [ellBadSet, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Nat.mem_primeFactors] at hmem
  rcases hmem with (rfl | rfl) | ⟨-, hdvd, -⟩
  · exact dvd_mul_right 2 _
  · exact ((dvd_mul_right 3 ℓ).mul_right _).mul_left 2
  · exact ((hdvd.mul_left 3).mul_right _).mul_left 2

/-- **The local Weil pairing on the twisted local torsion module**: the global pairing on `E_ℓ[2^k](K_S)`,
restricted to `G₂ = Gal(Ω/ℚ₂)` along `Q̄ → Ω`, compared with `E_ℓ[2^k](Q̄)` by `K_S ⊆ Q̄`, and twisted by the
quadratic character (whose square is trivial), into `μ(Ω)`. -/
theorem weilPairing_katoLocTors (hM81 : MilneEC2Prop81All) (fam : BinaryFamily N) (k : ℕ)
    (ep : WeilPairingData (k16S (ellFamilyM ℓ fam)) (Ecurve ℓ) k)
    (χ : Gal(Qb/ℚ) →* ℤˣ) (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ))) :
    WeilPairing (katoLCResDecomp.obj (concA (Ecurve ℓ) χ hχ k)) muDisc := by
  have h2 : 2 ∈ k16S (ellFamilyM ℓ fam) := AssembledV2.two_mem_k16S _
  let κ := ksTorsEquiv (k16S (ellFamilyM ℓ fam)) (Ecurve ℓ) (hM81 (Ecurve ℓ) _) (ecurveZ ℓ) (ecurveZ_map ℓ) h2
    (ecurve_hgood_k16S ℓ fam) k
  refine weilPairing_transport ep.weilPairing ((resKS (k16S (ellFamilyM ℓ fam))).comp katoLCIota)
    (fun g => χ (katoLCIota g)) κ.symm ?_ (jMu _) (jMu_injective _) (jMu_equivariant _) ?_
  · intro g P
    let P' : ↥(ellTorsion (Ecurve ℓ) Qb k) := P
    let Pt : ellTorsionTwist (Ecurve ℓ) Qb k χ := P
    have hP : (@id ↥(ellTorsion (Ecurve ℓ) Qb k)
        (discAct (katoLCResDecomp.obj (concA (Ecurve ℓ) χ hχ k)) g P)) =
        ((χ (katoLCIota g) : ℤˣ) : ℤ) • ((katoLCIota g) • P') := by
      apply Subtype.ext
      rw [Submodule.coe_smul]
      exact coe_smul_ellTorsionTwist (E := Ecurve ℓ) (Qbar := Qb) k χ (katoLCIota g) Pt
    have hQ' : κ.symm ((katoLCIota g) • P') = discAct (towerA (k16S (ellFamilyM ℓ fam)) (Ecurve ℓ) k)
        (((resKS (k16S (ellFamilyM ℓ fam))).comp katoLCIota) g) (κ.symm P') := by
      apply κ.injective
      rw [AddEquiv.apply_symm_apply]
      show (katoLCIota g) • P' = ksTorsMap _ _ k (ksGalTors _ _ k (resKS _ (katoLCIota g)) (κ.symm P'))
      rw [ExpStar.ksTorsMap_resKS_smul]
      exact congrArg ((katoLCIota g) • ·) (κ.apply_symm_apply P').symm
    exact (congrArg κ.symm hP).trans ((map_zsmul κ.symm _ _).trans
      (congrArg (fun t => ((χ (katoLCIota g) : ℤˣ) : ℤ) • t) hQ'))
  · intro f y
    apply exists_jMu_eq _ h2 k
    have ht : (2 ^ k : ℕ) • y = 0 := katoGL_concA_tors (Ecurve ℓ) χ hχ k y
    rw [← muVal_nsmul, ← map_nsmul, ht, map_zero, muVal_zero]

/-- **Descent of `G₂`-fixed points**: a point over `Ω = Q̄₂` of a curve over `ℚ` fixed by every
`g ∈ Gal(Ω/ℚ₂)` comes from a point over `ℚ₂` (its coordinates are fixed, hence in `ℚ₂`). -/
theorem exists_qp2Point_of_fixed [DecidableEq ℚ_[2]] [DecidableEq katoLCOmega2] (W' : WeierstrassCurve ℚ)
    (P : (W'.toAffine.baseChange katoLCOmega2).Point)
    (hP : ∀ g : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2,
      WeierstrassCurve.Affine.Point.map (g : katoLCOmega2 →+* katoLCOmega2).toRatAlgHom P = P) :
    ∃ P₂ : (W'.toAffine.baseChange ℚ_[2]).Point,
      WeierstrassCurve.Affine.Point.map (algebraMap ℚ_[2] katoLCOmega2).toRatAlgHom P₂ = P := by
  cases P with
  | zero => exact ⟨0, WeierstrassCurve.Affine.Point.map_zero _⟩
  | some x y h =>
    have hfix : ∀ g : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2, g x = x ∧ g y = y := by
      intro g
      have hg := hP g
      rw [WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.some.injEq] at hg
      simp only [RingHom.toRatAlgHom_apply] at hg
      exact hg
    obtain ⟨c₁, hc₁⟩ := ZInQ.Contrib.LocalTwoDescent.exists_of_fixed (fun g => (hfix g).1)
    obtain ⟨c₂, hc₂⟩ := ZInQ.Contrib.LocalTwoDescent.exists_of_fixed (fun g => (hfix g).2)
    have hinj : Function.Injective (algebraMap ℚ_[2] katoLCOmega2).toRatAlgHom :=
      (algebraMap ℚ_[2] katoLCOmega2).injective
    have h' : (W'.toAffine.baseChange katoLCOmega2).Nonsingular
        ((algebraMap ℚ_[2] katoLCOmega2).toRatAlgHom c₁) ((algebraMap ℚ_[2] katoLCOmega2).toRatAlgHom c₂) := by
      rw [RingHom.toRatAlgHom_apply, RingHom.toRatAlgHom_apply, hc₁, hc₂]
      exact h
    have hns : (W'.toAffine.baseChange ℚ_[2]).Nonsingular c₁ c₂ :=
      (WeierstrassCurve.Affine.baseChange_nonsingular W'.toAffine hinj c₁ c₂).1 h'
    refine ⟨WeierstrassCurve.Affine.Point.some c₁ c₂ hns, ?_⟩
    rw [WeierstrassCurve.Affine.Point.map_some]
    simp only [RingHom.toRatAlgHom_apply, hc₁, hc₂]

omit [NeZero ℓ] in
/-- **Invariants of the twisted local torsion module inject into `E^h(ℚ₂)_tors`**: a `G₂`-fixed point of
`E_ℓ[2^k](Q̄)` with the twisted action is, by the twist isomorphism, a `G₂`-fixed point of `E^h[2^k](Q̄)`
(`h = fam.h x`), whose image over `Ω` is fixed by `Gal(Ω/ℚ₂)` and so descends to a torsion point over `ℚ₂`. -/
theorem exists_injective_fixed_qp2Torsion [DecidableEq ℚ_[2]] (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2)
    (hχ : IsOpen ((familyChar Qb fam x).ker : Set Gal(Qb/ℚ))) (k : ℕ) :
    ∃ Φ : {Q : (katoLCResDecomp.obj (concA (Ecurve ℓ) (familyChar Qb fam x) hχ k)).obj.V //
        ∀ g, discAct (katoLCResDecomp.obj (concA (Ecurve ℓ) (familyChar Qb fam x) hχ k)) g Q = Q} →
      ↥(AddCommGroup.torsion ((qtwist (Ecurve ℓ) ((fam.h x : ℤ) : ℚ)).baseChange ℚ_[2]).toAffine.Point),
      Function.Injective Φ := by
  classical
  have hs : familySqrt Qb fam x ^ 2 = (((fam.h x : ℤ) : ℚ) : Qb) := familySqrt_sq Qb fam x
  have hs0 : familySqrt Qb fam x ≠ 0 := familySqrt_ne_zero Qb fam x
  let ψ := ExpStar.qtwistTwistEquiv (F := Qb) (Ecurve ℓ) rfl rfl (familySqrt Qb fam x) hs hs0 k
  let R : {Q : (katoLCResDecomp.obj (concA (Ecurve ℓ) (familyChar Qb fam x) hχ k)).obj.V //
        ∀ g, discAct (katoLCResDecomp.obj (concA (Ecurve ℓ) (familyChar Qb fam x) hχ k)) g Q = Q} →
      ellPoints (qtwist (Ecurve ℓ) ((fam.h x : ℤ) : ℚ)) Qb :=
    fun Q => ((ψ Q.1 : ↥(ellTorsion (qtwist (Ecurve ℓ) ((fam.h x : ℤ) : ℚ)) Qb k)) :
      ellPoints (qtwist (Ecurve ℓ) ((fam.h x : ℤ) : ℚ)) Qb)
  have hRfix : ∀ Q (g : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2),
      WeierstrassCurve.Affine.Point.map ((katoLCIota g : Qb ≃ₐ[ℚ] Qb) : Qb →ₐ[ℚ] Qb) (R Q) = R Q := by
    intro Q g
    let Qt : ellTorsionTwist (Ecurve ℓ) Qb k (familyChar Qb fam x) := Q.1
    have h1 : (katoLCIota g) • Qt = Qt := Q.2 g
    have h2 := ExpStar.qtwistTwistEquiv_smul (F := Qb) (Ecurve ℓ) rfl rfl (familySqrt Qb fam x) hs hs0 k
      (katoLCIota g) Qt
    have h3 : (katoLCIota g) • ψ Q.1 = ψ Q.1 := h2.symm.trans (congrArg ψ h1)
    show ellPointMap _ Qb (katoLCIota g) (R Q) = R Q
    rw [ellPointMap_apply]
    exact congrArg Subtype.val h3
  have hfix : ∀ Q (g : katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2),
      WeierstrassCurve.Affine.Point.map (g : katoLCOmega2 →+* katoLCOmega2).toRatAlgHom
        (WeierstrassCurve.Affine.Point.map katoLEEmb (R Q)) =
      WeierstrassCurve.Affine.Point.map katoLEEmb (R Q) := by
    intro Q g
    have hcomp : (g : katoLCOmega2 →+* katoLCOmega2).toRatAlgHom.comp katoLEEmb =
        katoLEEmb.comp ((katoLCIota g : Qb ≃ₐ[ℚ] Qb) : Qb →ₐ[ℚ] Qb) := by
      ext y
      simp only [AlgHom.comp_apply, RingHom.toRatAlgHom_apply, AlgEquiv.coe_toAlgHom]
      exact (katoLEEmb_katoLCIota g y).symm
    rw [WeierstrassCurve.Affine.Point.map_map, hcomp, ← WeierstrassCurve.Affine.Point.map_map, hRfix Q g]
  choose P₂ hP₂ using fun Q => exists_qp2Point_of_fixed (qtwist (Ecurve ℓ) ((fam.h x : ℤ) : ℚ))
    (WeierstrassCurve.Affine.Point.map katoLEEmb (R Q)) (hfix Q)
  have hRtors : ∀ Q, (2 ^ k : ℕ) • R Q = 0 := by
    intro Q
    have hmem : (((2 ^ k : ℕ) : ℤ)) • R Q = 0 := (Submodule.mem_torsionBy_iff _ _).1 (ψ Q.1).2
    rwa [natCast_zsmul] at hmem
  refine ⟨fun Q => ⟨P₂ Q, (AddCommGroup.mem_torsion _).2
    (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨2 ^ k, pow_pos two_pos k, ?_⟩)⟩, ?_⟩
  · apply WeierstrassCurve.Affine.Point.map_injective (algebraMap ℚ_[2] katoLCOmega2).toRatAlgHom
    rw [map_nsmul, hP₂, map_zero, ← map_nsmul, hRtors Q, map_zero]
  · intro Q₁ Q₂ h
    have h1 : P₂ Q₁ = P₂ Q₂ := congrArg Subtype.val h
    have h2 : WeierstrassCurve.Affine.Point.map katoLEEmb (R Q₁) =
        WeierstrassCurve.Affine.Point.map katoLEEmb (R Q₂) := by
      rw [← hP₂ Q₁, ← hP₂ Q₂, h1]
    have h3 : R Q₁ = R Q₂ := WeierstrassCurve.Affine.Point.map_injective katoLEEmb h2
    exact Subtype.ext (ψ.injective (Subtype.ext h3))

end Specific

end WeilTors

section Main

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.GaloisPT ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.CloudB3RC53
  ZInQ.Contrib.MilneII29Printed WeilTors

attribute [local instance] katoK16Ell_isElliptic katoK16EllM_neZero

variable (ℓ : ℕ) [NeZero ℓ] {N : ℕ}

/-- **The `G₂`-equivariant homomorphisms from the twisted local torsion modules into `μ` are bounded
uniformly in the level** (Weil pairing, `K_S` comparison, quadratic twist, `ℚ₂`-descent, and the finiteness of
`E^h(ℚ₂)_tors` from `MilneADT_I_3_3 2`). -/
theorem katoLocHomInv_bounded (hM81 : MilneEC2Prop81All) (hM2 : MilneADT_I_3_3 2)
    (hWP : ∀ (fam : BinaryFamily N) (n : ℕ), 2 ≤ n → WeilPairingData (k16S (ellFamilyM ℓ fam)) (Ecurve ℓ) n)
    (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2)
    (hχ : IsOpen ((familyChar Qb fam x).ker : Set Gal(Qb/ℚ))) :
    ∃ B : ℕ, ∀ k, Nat.card ((katoLCResDecomp.obj (concA (Ecurve ℓ) (familyChar Qb fam x) hχ k)) ⟶ muDisc) ≤ B := by
  classical
  have hh : fam.h x ≠ 0 := by
    intro h0
    obtain ⟨m, hm⟩ := fam.odd x
    omega
  have hE : (qtwist (Ecurve ℓ) ((fam.h x : ℤ) : ℚ)).IsElliptic := qtwist_ecurve_isElliptic (NeZero.ne ℓ) hh
  have hW : ((qtwist (Ecurve ℓ) ((fam.h x : ℤ) : ℚ)).baseChange ℚ_[2]).IsElliptic := inferInstance
  have hfin : Finite ↥(AddCommGroup.torsion
      ((qtwist (Ecurve ℓ) ((fam.h x : ℤ) : ℚ)).baseChange ℚ_[2]).toAffine.Point) :=
    MilneLattice.torsion_finite (hM2 _ hW)
  refine ⟨Nat.card ↥(AddCommGroup.torsion
      ((qtwist (Ecurve ℓ) ((fam.h x : ℤ) : ℚ)).baseChange ℚ_[2]).toAffine.Point) +
    Nat.card ((katoLCResDecomp.obj (concA (Ecurve ℓ) (familyChar Qb fam x) hχ 0)) ⟶ muDisc) +
    Nat.card ((katoLCResDecomp.obj (concA (Ecurve ℓ) (familyChar Qb fam x) hχ 1)) ⟶ muDisc), fun k => ?_⟩
  rcases Nat.lt_or_ge k 2 with hk | hk
  · interval_cases k <;> omega
  · obtain ⟨Φ₁, hΦ₁⟩ := exists_injective_fixed_of_weilPairing
      (weilPairing_katoLocTors ℓ hM81 fam k (hWP fam k hk) (familyChar Qb fam x) hχ)
    obtain ⟨Φ₂, hΦ₂⟩ := exists_injective_fixed_qp2Torsion ℓ fam x hχ k
    have hcard := Nat.card_le_card_of_injective (Φ₂ ∘ Φ₁) (hΦ₂.comp hΦ₁)
    exact le_trans hcard (by omega)

end Main

end ZInQ.Manuscript.RC.Even.LocDual
