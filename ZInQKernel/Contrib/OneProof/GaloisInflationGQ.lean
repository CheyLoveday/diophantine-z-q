import ZInQKernel.Contrib.OneProof.GaloisConcreteGS
import ZInQKernel.Contrib.OneProof.DiscModTau
import ZInQKernel.Contrib.OneProof.SelmerTwoPower
import ZInQKernel.Contrib.TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Unramified
import ZInQKernel.Contrib.TauCeti.NumberTheory.LocalField.Padic
import ZInQKernel.Contrib.TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField

/-! # Inflation from `G_S` to `G_ℚ` on `E[2ⁿ]`

Let `S` be a finite set of primes, `K_S ⊆ ℚ̄` the maximal subextension unramified outside `S`,
`G_S = Gal(K_S/ℚ)` and `G_ℚ = Gal(ℚˢ/ℚ)` the absolute Galois group on the separable closure
(the group at which the Selmer groups `selmerAt E n` are stated).

* **Restriction.** In characteristic zero `ℚˢ = ℚ̄` (every algebraic element is separable), and
  `Gal(ℚ̄/ℚ) ≃ₜ* Gal(ℚˢ/ℚ)` by restriction. Composing its inverse with restriction to `K_S` gives a
  continuous surjective homomorphism `resGQ S : G_ℚ →ₜ* G_S`, characterised by
  `ι (resGQ S σ x) = σ (ι x)` for the inclusion `ι : K_S → ℚˢ` (`ksSep_resGQ`). Its kernel
  `NS S` is the subgroup fixing `K_S` pointwise.
* **Coefficients.** Under the hypotheses of Milne's Proposition 8.1 (constrained form), the
  inclusion `E(K_S) → E(ℚˢ)` restricts to an isomorphism `E[2ⁿ](K_S) ≃ E[2ⁿ](ℚˢ)`, equivariant
  along `resGQ S` (`torsCoeffEquiv`): it is injective, and both groups have `4ⁿ` elements.
  In particular the kernel `NS S` acts trivially on `E[2ⁿ](ℚˢ)`.
* **Inflation.** `inflGQ n : H¹(G_S, E[2ⁿ](K_S)) → H¹(G_ℚ, E[2ⁿ](ℚˢ))` is the explicit
  pullback along `resGQ S` with the inclusion of coefficients `torsCoeffMap` (bijective under the
  same hypotheses). It is injective (`inflGQ_injective`),
  and its range is the kernel of restriction to `NS S` (`range_inflGQ`): a cocycle on `G_ℚ` whose
  restriction to `NS S` is a coboundary vanishes on `NS S` (which acts trivially), so it is
  constant on the cosets of `NS S` and descends to `G_ℚ ⧸ NS S ≃ G_S`; continuity of the descended
  cochain holds because `resGQ S`, a continuous surjection from a compact space onto a Hausdorff
  space, is a quotient map.
* **Selmer classes are inflated** (`selmerAt_subset_range_inflGQ`): `Sel_{2ⁿ}(E/ℚ) ⊆ im(inflGQ n)`.
  A Selmer class is unramified at every `p ∉ S` (good reduction, `p` odd). Its cocycle vanishes on
  the inertia group at `p` (`cocycle_eq_zero_on_inertia`): the inertia group maps into `N`, which
  acts trivially, and the local torsion map is injective. It then vanishes on all of `N`
  (`cocycle_eq_zero_on_NS`): the elements of `N` killed by the cocycle form a closed normal subgroup
  `H` containing all inertia groups at `p ∉ S`; the normal closure of `ℚ(x)`, for `x` fixed by `H`,
  is finite Galois and unramified outside `S`, hence inside `K_S`; so `N ⊆ H`.
* **The local–global link.** For a finite Galois subextension `F` of `ℚ̄/ℚ` and a prime `p`, with
  the embedding `j_p : ℚ̄ → ℚ̄_p` along `embFin p`: the image of local inertia fixes `F` exactly
  when every prime of `𝓞_F` over `p` has ramification index `1`. Unramified direction
  (`inertiaFixesOfUnram`): on a finite normal extension `L ⊇ j_p(F)` of `ℚ_p`, inertia acts in the
  inertia group `G₀` of `L/ℚ_p`, so its restriction to `F` lies in the inertia group of the prime
  `P₀ = j_p⁻¹(𝔪_L) ∩ 𝓞_F`, whose order is `e(P₀/p) = 1`. Ramified direction
  (`unramOfInertiaFixes`): if inertia fixes `F`, it fixes `M = ℚ_p(j_p F)`, so `M/ℚ_p` is unramified
  and `𝔪_M = (p)`; then `p ∈ P₀²` would make `p ∈ (p²)` in `𝒪_M`, i.e. `p` a unit; so
  `e(P₀/p) = 1`, and in a Galois extension all ramification indices over `p` agree.
-/

open CategoryTheory WeierstrassCurve TauCeti TauCeti.ContCohomology ZInQ.Manuscript.RC.Even
  ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.HochschildSerre ZInQ.Contrib.EtaleFieldGalois

noncomputable section

namespace ZInQ.Contrib.GaloisPT

/-! ## `ℚˢ = ℚ̄` and the restriction `G_ℚ → G_S` -/

/-- Every element of `ℚ̄` is separable over `ℚ` (characteristic zero), so it lies in the
separable closure `ℚˢ ⊆ ℚ̄`. -/
theorem mem_separableClosure_qbar (x : Qbar) : x ∈ separableClosure ℚ Qbar :=
  mem_separableClosure_iff.2 (Algebra.IsSeparable.isSeparable ℚ x)

/-- `K_S ⊆ ℚˢ` inside `ℚ̄`. -/
theorem KS_le_separableClosure (S : Finset ℕ) : KS S ≤ separableClosure ℚ Qbar :=
  fun x _ => mem_separableClosure_qbar x

/-- The inclusion `ι : K_S → ℚˢ`. -/
def ksSep (S : Finset ℕ) : KS S →ₐ[ℚ] SeparableClosure ℚ :=
  IntermediateField.inclusion (KS_le_separableClosure S)

@[simp]
theorem coe_ksSep (S : Finset ℕ) (x : KS S) : ((ksSep S x : SeparableClosure ℚ) : Qbar) = x :=
  rfl

theorem ksSep_injective (S : Finset ℕ) : Function.Injective (ksSep S) :=
  (ksSep S).injective

/-- **Restriction** `resGQ S : G_ℚ = Gal(ℚˢ/ℚ) →ₜ* G_S`: extend `σ` to `ℚ̄ = ℚˢ` (the comparison
`Gal(ℚ̄/ℚ) ≃ₜ* Gal(ℚˢ/ℚ)` is restriction) and restrict to `K_S`. -/
def resGQ (S : Finset ℕ) : AbsoluteGaloisGroup ℚ →ₜ* GS S where
  toFun σ := resKS S ((absoluteGaloisGroupRestrictEquiv ℚ).symm σ)
  map_one' := by
    rw [map_one]
    exact map_one (resKS S)
  map_mul' σ τ := by
    rw [map_mul]
    exact map_mul (resKS S) _ _
  continuous_toFun :=
    (continuous_resKS S).comp (absoluteGaloisGroupRestrictEquiv ℚ).symm.continuous

theorem resGQ_apply (S : Finset ℕ) (σ : AbsoluteGaloisGroup ℚ) :
    resGQ S σ = resKS S ((absoluteGaloisGroupRestrictEquiv ℚ).symm σ) := rfl

/-- **Characterisation of `resGQ`**: `σ|_{K_S}` agrees with `σ` on `K_S`. -/
theorem coe_resGQ_apply (S : Finset ℕ) (σ : AbsoluteGaloisGroup ℚ) (x : KS S) :
    ((resGQ S σ x : KS S) : Qbar) = (σ (ksSep S x) : Qbar) := by
  exact (coe_resKS_apply S ((absoluteGaloisGroupRestrictEquiv ℚ).symm σ : Gal(Qbar/ℚ)) x).trans
    (absoluteGaloisGroupRestrictEquiv_symm_apply_coe ℚ σ (ksSep S x))

theorem ksSep_resGQ (S : Finset ℕ) (σ : AbsoluteGaloisGroup ℚ) (x : KS S) :
    ksSep S (resGQ S σ x) = σ (ksSep S x) :=
  Subtype.ext (coe_resGQ_apply S σ x)

/-- `resGQ S` is surjective. -/
theorem resGQ_surjective (S : Finset ℕ) : Function.Surjective (resGQ S) :=
  (surjective_resKS S).comp (absoluteGaloisGroupRestrictEquiv ℚ).symm.surjective

/-- **The kernel `N = Gal(ℚˢ/K_S)`** of `resGQ S`. -/
def NS (S : Finset ℕ) : Subgroup (AbsoluteGaloisGroup ℚ) :=
  (resGQ S : AbsoluteGaloisGroup ℚ →* GS S).ker

instance NS_normal (S : Finset ℕ) : (NS S).Normal := MonoidHom.normal_ker _

/-- `σ ∈ N` exactly when `σ` fixes `K_S` pointwise. -/
theorem mem_NS_iff (S : Finset ℕ) {σ : AbsoluteGaloisGroup ℚ} :
    σ ∈ NS S ↔ ∀ x : KS S, σ (ksSep S x) = ksSep S x := by
  rw [NS, MonoidHom.mem_ker]
  constructor
  · intro h x
    rw [← ksSep_resGQ]
    exact congrArg (ksSep S) (DFunLike.congr_fun (show resGQ S σ = 1 from h) x)
  · intro h
    refine AlgEquiv.ext fun x => ksSep_injective S ?_
    change ksSep S (resGQ S σ x) = ksSep S x
    rw [ksSep_resGQ, h]

/-- `G_S` is Hausdorff. -/
instance GS_t2Space_inst (S : Finset ℕ) : T2Space (GS S) := GS_t2Space S

/-- **`resGQ S` is a quotient map**: a continuous surjection from a compact space onto a
Hausdorff space. -/
theorem resGQ_isQuotientMap (S : Finset ℕ) : Topology.IsQuotientMap (resGQ S) :=
  (resGQ S).continuous.isClosedMap.isQuotientMap (resGQ S).continuous (resGQ_surjective S)

/-! ## The coefficient isomorphism `E[2ⁿ](ℚˢ) ≃ E[2ⁿ](K_S)` -/

/-- Decidable equality on `ℚ̄` by classical logic: the choice made by the coefficient modules of
the Galois cohomology of `E` (used only locally, so that the group laws agree syntactically). -/
@[instance_reducible]
def qbarClassicalDecEq : DecidableEq Qbar := fun a b => Classical.propDecidable (a = b)

section Coeff

attribute [local instance high] qbarClassicalDecEq ksDecEq

variable (S : Finset ℕ) (E : WeierstrassCurve ℚ)

/-- The inclusion `E(K_S) → E(ℚˢ)`, with values in the coefficient module `E.PointCoeff`. -/
def ksPointCoeff : ellPoints E (KS S) →+ E.PointCoeff :=
  E.pointCoeffEquiv.toAddMonoidHom.comp (Affine.Point.map (W' := E) (ksSep S))

theorem ksPointCoeff_apply (P : ellPoints E (KS S)) :
    ksPointCoeff S E P = E.pointCoeffEquiv (Affine.Point.map (W' := E) (ksSep S) P) := rfl

theorem ksPointCoeff_injective : Function.Injective (ksPointCoeff S E) :=
  E.pointCoeffEquiv.injective.comp (Affine.Point.map_injective (ksSep S))

/-- **Equivariance on points**: `ι (resGQ σ • P) = σ • ι P`. -/
theorem ksPointCoeff_smul (σ : AbsoluteGaloisGroup ℚ) (P : ellPoints E (KS S)) :
    ksPointCoeff S E (resGQ S σ • P) = σ • ksPointCoeff S E P := by
  rw [ksPointCoeff_apply, ksPointCoeff_apply, smul_pointCoeffEquiv]
  congr 1
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · change Affine.Point.map (W' := E) (ksSep S)
        (Affine.Point.map (W' := E) (resGQ S σ).toAlgHom (Affine.Point.some x y h)) =
      Affine.Point.map (W' := E) σ.toAlgHom
        (Affine.Point.map (W' := E) (ksSep S) (Affine.Point.some x y h))
    simp only [Affine.Point.map_some, AlgEquiv.coe_toAlgHom, ksSep_resGQ]

lemma ksPointCoeff_mem_torsion (n : ℕ) (P : ellTorsion E (KS S) n) :
    ksPointCoeff S E (P : ellPoints E (KS S)) ∈
      AddSubgroup.torsionBy E.PointCoeff ((2 ^ n : ℕ) : ℤ) := by
  rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul, ← natCast_zsmul,
    (Submodule.mem_torsionBy_iff _ _).mp P.2, map_zero]

/-- **The coefficient map** `E[2ⁿ](K_S) → E[2ⁿ](ℚˢ)` (inclusion of points). -/
def torsCoeffMap (n : ℕ) : DiscMod.tauV (towerA S E n) →+ E.TorsionCoeff (2 ^ n) where
  toFun P := ⟨ksPointCoeff S E ((show ellTorsion E (KS S) n from P) : ellPoints E (KS S)),
    ksPointCoeff_mem_torsion S E n _⟩
  map_zero' := Subtype.ext (map_zero (ksPointCoeff S E))
  map_add' P Q := Subtype.ext (map_add (ksPointCoeff S E)
    ((show ellTorsion E (KS S) n from P) : ellPoints E (KS S))
    ((show ellTorsion E (KS S) n from Q) : ellPoints E (KS S)))

theorem coe_torsCoeffMap (n : ℕ) (P : DiscMod.tauV (towerA S E n)) :
    (torsCoeffMap S E n P : E.PointCoeff) =
      ksPointCoeff S E ((show ellTorsion E (KS S) n from P) : ellPoints E (KS S)) := rfl

/-- **`torsCoeffMap` is equivariant along `resGQ S`.** -/
theorem torsCoeffMap_smul (n : ℕ) (σ : AbsoluteGaloisGroup ℚ) (P : DiscMod.tauV (towerA S E n)) :
    torsCoeffMap S E n (resGQ S σ • P) = σ • torsCoeffMap S E n P := by
  apply Subtype.ext
  rw [coe_smul_torsionCoeff, coe_torsCoeffMap, coe_torsCoeffMap, ← ksPointCoeff_smul]
  rfl

theorem torsCoeffMap_injective (n : ℕ) : Function.Injective (torsCoeffMap S E n) := by
  intro P Q h
  have h' := ksPointCoeff_injective S E (congrArg Subtype.val h)
  exact Subtype.ext h'

variable [E.IsElliptic]

/-- **`torsCoeffMap` is bijective** under the hypotheses of Milne's Proposition 8.1: it is
injective, and both groups have `4ⁿ` elements. -/
theorem torsCoeffMap_bijective (hM : MilneEC2Prop81C E S) (W : WeierstrassCurve ℤ)
    (hW : W.map (Int.castRingHom ℚ) = E) (h2 : 2 ∈ S)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0) (n : ℕ) :
    Function.Bijective (torsCoeffMap S E n) := by
  have : Finite (E.TorsionCoeff (2 ^ n)) := inferInstance
  refine (torsCoeffMap_injective S E n).bijective_of_nat_card_le ?_
  have h2u : IsUnit ((2 ^ n : ℕ) : ℚ) := by
    rw [isUnit_iff_ne_zero]
    positivity
  rw [E.natCard_torsionCoeff h2u, show Nat.card (DiscMod.tauV (towerA S E n)) = 4 ^ n from
    natCard_towerA S E hM W hW h2 hgood n, ← pow_mul, mul_comm, pow_mul]
  norm_num

/-- **The coefficient isomorphism** `E[2ⁿ](ℚˢ) ≃+ E[2ⁿ](K_S)`, the inverse of the inclusion
(all `2ⁿ`-torsion of `E` over `ℚˢ` is defined over `K_S`). -/
def torsCoeffEquiv (hM : MilneEC2Prop81C E S) (W : WeierstrassCurve ℤ)
    (hW : W.map (Int.castRingHom ℚ) = E) (h2 : 2 ∈ S)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0) (n : ℕ) :
    E.TorsionCoeff (2 ^ n) ≃+ DiscMod.tauV (towerA S E n) :=
  (AddEquiv.ofBijective (torsCoeffMap S E n) (torsCoeffMap_bijective S E hM W hW h2 hgood n)).symm

end Coeff

/-! ## Inflation `H¹(G_S, E[2ⁿ](K_S)) → H¹(G_ℚ, E[2ⁿ](ℚˢ))` -/

section Infl

variable (S : Finset ℕ) (E : WeierstrassCurve ℚ)

/-- **Inflation** `H¹(G_S, E[2ⁿ](K_S)) → H¹(G_ℚ, E[2ⁿ](ℚˢ))`: the explicit pullback of cocycles
along `resGQ S : G_ℚ → G_S`, composed with the inclusion of coefficients `torsCoeffMap`
(an isomorphism under the hypotheses of `torsCoeffMap_bijective`); a cocycle `c` goes to
`σ ↦ ι (c (σ|_{K_S}))`. -/
def inflGQ (n : ℕ) :
    DiscMod.H1 (towerA S E n) →+ H1 (AbsoluteGaloisGroup ℚ) (E.TorsionCoeff (2 ^ n)) :=
  explicitMap1 (GS S) (DiscMod.tauV (towerA S E n)) (AbsoluteGaloisGroup ℚ)
    (E.TorsionCoeff (2 ^ n)) (resGQ S) (torsCoeffMap S E n) continuous_of_discreteTopology
    (torsCoeffMap_smul S E n)

theorem inflGQ_mk (n : ℕ) (c : Z1 (GS S) (DiscMod.tauV (towerA S E n))) :
    inflGQ S E n (c : DiscMod.H1 (towerA S E n)) =
      (cocyclesMap1 (GS S) (DiscMod.tauV (towerA S E n)) (AbsoluteGaloisGroup ℚ)
        (E.TorsionCoeff (2 ^ n)) (resGQ S) (torsCoeffMap S E n) continuous_of_discreteTopology
        (torsCoeffMap_smul S E n) c : H1 (AbsoluteGaloisGroup ℚ) (E.TorsionCoeff (2 ^ n))) :=
  explicitMap1_mk _ _ _ _ _ _ _ _ c

variable [E.IsElliptic] (hM : MilneEC2Prop81C E S) (W : WeierstrassCurve ℤ)
  (hW : W.map (Int.castRingHom ℚ) = E) (h2 : 2 ∈ S)
  (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0)
include hM hW h2 hgood

/-- **`N = Gal(ℚˢ/K_S)` acts trivially on `E[2ⁿ](ℚˢ)`**: every `2ⁿ`-torsion point is defined
over `K_S`. -/
theorem smul_torsionCoeff_of_mem_NS (n : ℕ) {σ : AbsoluteGaloisGroup ℚ} (hσ : σ ∈ NS S)
    (t : E.TorsionCoeff (2 ^ n)) : σ • t = t := by
  obtain ⟨a, rfl⟩ := (torsCoeffMap_bijective S E hM W hW h2 hgood n).2 t
  rw [← torsCoeffMap_smul, show resGQ S σ = 1 from hσ, one_smul]

/-- **Inflation is injective.** If `σ ↦ ι (c (σ|_{K_S}))` is the coboundary of `m`, then
`m = ι a` and `c` is the coboundary of `a` (as `resGQ S` is surjective and `ι` injective). -/
theorem inflGQ_injective (n : ℕ) : Function.Injective (inflGQ S E n) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    rw [inflGQ_mk, H1pi_eq_zero_iff, mem_B1_iff] at hx
    obtain ⟨m, hm⟩ := hx
    obtain ⟨a, rfl⟩ := (torsCoeffMap_bijective S E hM W hW h2 hgood n).2 m
    rw [H1pi_eq_zero_iff, mem_B1_iff]
    refine ⟨a, fun s => ?_⟩
    obtain ⟨σ, rfl⟩ := resGQ_surjective S s
    apply torsCoeffMap_injective S E n
    have h := hm σ
    rw [cocyclesMap1_apply] at h
    rw [map_sub, torsCoeffMap_smul, h]

/-- A continuous cocycle on `G_ℚ` whose restriction to `N` is a coboundary vanishes on `N`
(`N` acts trivially on the coefficients). -/
theorem apply_eq_zero_of_explicitRes1_eq_zero (n : ℕ)
    (z : Z1 (AbsoluteGaloisGroup ℚ) (E.TorsionCoeff (2 ^ n)))
    (hz : explicitRes1 (AbsoluteGaloisGroup ℚ) (E.TorsionCoeff (2 ^ n)) (NS S)
      (z : H1 (AbsoluteGaloisGroup ℚ) (E.TorsionCoeff (2 ^ n))) = 0)
    (ν : AbsoluteGaloisGroup ℚ) (hν : ν ∈ NS S) :
    (z : AbsoluteGaloisGroup ℚ → E.TorsionCoeff (2 ^ n)) ν = 0 := by
  rw [explicitRes1_mk, H1pi_eq_zero_iff, mem_B1_iff] at hz
  obtain ⟨m, hm⟩ := hz
  have h := hm ⟨ν, hν⟩
  rw [cocyclesMap1_apply] at h
  simp only [ContinuousMonoidHom.subgroupSubtype_apply, AddMonoidHom.id_apply] at h
  rw [← h]
  change ν • m - m = 0
  rw [smul_torsionCoeff_of_mem_NS S E hM W hW h2 hgood n hν, sub_self]

/-- **The range of inflation is the kernel of restriction to `N = Gal(ℚˢ/K_S)`.** Inflated
classes restrict to zero since `c (1) = 0`. Conversely a cocycle `z` whose restriction to `N` is
a coboundary vanishes on `N`, hence is constant on the cosets `σ N` (cocycle identity), and
`c (s) = ι⁻¹ (z σ)` for any lift `σ` of `s` is a continuous cocycle on `G_S` (continuity because
`resGQ S` is a quotient map) inflating to `z`. -/
theorem range_inflGQ (n : ℕ) :
    (inflGQ S E n).range =
      (explicitRes1 (AbsoluteGaloisGroup ℚ) (E.TorsionCoeff (2 ^ n)) (NS S)).ker := by
  have hbij := torsCoeffMap_bijective S E hM W hW h2 hgood n
  set φ := AddEquiv.ofBijective (torsCoeffMap S E n) hbij with hφ
  have hφapply : ∀ a, φ a = torsCoeffMap S E n a := fun _ => rfl
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    induction x using QuotientAddGroup.induction_on with
    | _ c =>
      rw [AddMonoidHom.mem_ker, inflGQ_mk, explicitRes1_mk, H1pi_eq_zero_iff, mem_B1_iff]
      refine ⟨0, fun ν => ?_⟩
      rw [cocyclesMap1_apply, cocyclesMap1_apply]
      simp only [ContinuousMonoidHom.subgroupSubtype_apply, AddMonoidHom.id_apply, smul_zero,
        sub_zero]
      rw [show resGQ S (ν : AbsoluteGaloisGroup ℚ) = 1 from ν.2, map_one_of_mem_Z1 c.2, map_zero]
  · intro x hx
    induction x using QuotientAddGroup.induction_on with
    | _ z =>
      have hzN := apply_eq_zero_of_explicitRes1_eq_zero S E hM W hW h2 hgood n z hx
      have hcoc := (mem_Z1_iff.1 z.2).2
      -- `z` is constant on the cosets of `N`.
      have hconst : ∀ σ τ : AbsoluteGaloisGroup ℚ, resGQ S σ = resGQ S τ →
          (z : AbsoluteGaloisGroup ℚ → E.TorsionCoeff (2 ^ n)) σ =
            (z : AbsoluteGaloisGroup ℚ → E.TorsionCoeff (2 ^ n)) τ := by
        intro σ τ hστ
        have hmem : σ⁻¹ * τ ∈ NS S := by
          change resGQ S (σ⁻¹ * τ) = 1
          rw [map_mul, map_inv, hστ, inv_mul_cancel]
        have h := hcoc σ (σ⁻¹ * τ)
        rw [mul_inv_cancel_left, hzN _ hmem, smul_zero, zero_add] at h
        exact h.symm
      set sec := Function.surjInv (resGQ_surjective S) with hsec
      have hsec_spec : ∀ s, resGQ S (sec s) = s := Function.surjInv_eq (resGQ_surjective S)
      set c : GS S → DiscMod.tauV (towerA S E n) :=
        fun s => φ.symm ((z : AbsoluteGaloisGroup ℚ → E.TorsionCoeff (2 ^ n)) (sec s)) with hc
      have hc_res : ∀ σ, c (resGQ S σ) =
          φ.symm ((z : AbsoluteGaloisGroup ℚ → E.TorsionCoeff (2 ^ n)) σ) := by
        intro σ
        rw [hc]
        exact congrArg φ.symm (hconst _ _ (hsec_spec _))
      have hc_cont : Continuous c := by
        rw [(resGQ_isQuotientMap S).continuous_iff]
        have : c ∘ resGQ S = φ.symm ∘ (z : AbsoluteGaloisGroup ℚ → E.TorsionCoeff (2 ^ n)) :=
          funext hc_res
        rw [this]
        exact continuous_of_discreteTopology.comp (mem_Z1_iff.1 z.2).1
      have hc_coc : groupCohomology.IsCocycle₁ c := by
        intro s t
        obtain ⟨σ, rfl⟩ := resGQ_surjective S s
        obtain ⟨τ, rfl⟩ := resGQ_surjective S t
        rw [← map_mul, hc_res, hc_res, hc_res, hcoc, map_add]
        congr 1
        apply φ.injective
        rw [AddEquiv.apply_symm_apply, hφapply, torsCoeffMap_smul, ← hφapply,
          AddEquiv.apply_symm_apply]
      refine ⟨((⟨c, mem_Z1_iff.2 ⟨hc_cont, hc_coc⟩⟩ : Z1 (GS S) (DiscMod.tauV (towerA S E n))) :
        DiscMod.H1 (towerA S E n)), ?_⟩
      rw [inflGQ_mk]
      congr 1
      apply Subtype.ext
      funext σ
      rw [cocyclesMap1_apply]
      change torsCoeffMap S E n (c (resGQ S σ)) = _
      rw [hc_res, ← hφapply, AddEquiv.apply_symm_apply]

end Infl

/-! ## Selmer classes are inflated -/

section Selmer

open ValuativeRel

/-- **The inertia group at `p` in `Gal(ℚ̄/ℚ)`**: the image of the inertia subgroup of
`Gal(ℚ̄_p/ℚ_p)` under `Gal(ℚ_pˢ/ℚ_p) → Gal(ℚˢ/ℚ)` (along the embedding `embFin p` used by the
Selmer groups), transported to `Gal(ℚ̄/ℚ)`. -/
def inertiaQbar (p : Nat.Primes) : Subgroup Gal(Qbar/ℚ) :=
  ((((inertiaSubgroup (QpCompletion p)).map
      (absoluteGaloisGroupRestrictEquiv (QpCompletion p)).toMonoidHom).map
    (absoluteGaloisGroupMap (embFin p) :
      AbsoluteGaloisGroup (QpCompletion p) →* AbsoluteGaloisGroup ℚ)).map
    (absoluteGaloisGroupRestrictEquiv ℚ).symm.toMonoidHom)

/-- A finite subextension `F` of `ℚ̄/ℚ` is **unramified at `p`** when every prime of `𝓞_F` over
`p` has ramification index `1` (the notion of `ellUnramifiedOutsideField`). -/
def UnramAtPrime (F : IntermediateField ℚ Qbar) (p : ℕ) : Prop :=
  ∀ P : Ideal (NumberField.RingOfIntegers F), P.IsPrime →
    P.LiesOver (Ideal.span {(p : ℤ)}) → Ideal.ramificationIdx P ℤ = 1

/-- **Local–global link, unramified direction.** For a finite Galois subextension `F` of
`ℚ̄/ℚ` unramified at `p`, the inertia group at `p` fixes `F`. (The image of the local inertia
group in `Gal(F/ℚ)` is the inertia group of a prime of `𝓞_F` over `p`, whose order is the
ramification index.) -/
def InertiaFixesOfUnram : Prop :=
  ∀ (p : Nat.Primes) (F : IntermediateField ℚ Qbar) [FiniteDimensional ℚ F], Normal ℚ F →
    UnramAtPrime F p → inertiaQbar p ≤ F.fixingSubgroup

/-- **Local–global link, ramified direction.** A finite Galois subextension `F` of `ℚ̄/ℚ` fixed
by the inertia group at `p` is unramified at `p`. -/
def UnramOfInertiaFixes : Prop :=
  ∀ (p : Nat.Primes) (F : IntermediateField ℚ Qbar) [FiniteDimensional ℚ F], Normal ℚ F →
    inertiaQbar p ≤ F.fixingSubgroup → UnramAtPrime F p

variable (S : Finset ℕ)

/-- Under the unramified direction of the link, **`K_S/ℚ` is fixed by the inertia group at every
`p ∉ S`**: inertia fixes every admissible subextension, hence their compositum. -/
theorem inertiaQbar_le_fixingSubgroup_KS (hA : InertiaFixesOfUnram) {p : Nat.Primes}
    (hp : (p : ℕ) ∉ S) : inertiaQbar p ≤ (KS S).fixingSubgroup := by
  rw [← IntermediateField.le_iff_le]
  refine iSup_le fun F => ?_
  obtain ⟨hfd, hn, hu⟩ := F.2
  rw [IntermediateField.le_iff_le]
  exact hA p F hn fun P hP hPo => hu p p.2 hp P hP hPo

/-- The inertia subgroup at `p` in `Gal(ℚ_pˢ/ℚ_p)`. -/
abbrev inertiaSep (p : Nat.Primes) : Subgroup (AbsoluteGaloisGroup (QpCompletion p)) :=
  (inertiaSubgroup (QpCompletion p)).map
    (absoluteGaloisGroupRestrictEquiv (QpCompletion p)).toMonoidHom

/-- Under the unramified direction of the link, the image of inertia at `p ∉ S` in `G_ℚ` lies in
`N = Gal(ℚˢ/K_S)`. -/
theorem absoluteGaloisGroupMap_mem_NS (hA : InertiaFixesOfUnram) {p : Nat.Primes}
    (hp : (p : ℕ) ∉ S) {g : AbsoluteGaloisGroup (QpCompletion p)} (hg : g ∈ inertiaSep p) :
    absoluteGaloisGroupMap (embFin p) g ∈ NS S := by
  rw [mem_NS_iff]
  intro x
  have hmem : (absoluteGaloisGroupRestrictEquiv ℚ).symm (absoluteGaloisGroupMap (embFin p) g) ∈
      inertiaQbar p := ⟨_, ⟨g, hg, rfl⟩, rfl⟩
  have hfix := (IntermediateField.mem_fixingSubgroup_iff _ _).1
    (inertiaQbar_le_fixingSubgroup_KS S hA hp hmem) x.1 x.2
  apply Subtype.ext
  refine (absoluteGaloisGroupRestrictEquiv_symm_apply_coe ℚ _ (ksSep S x)).symm.trans ?_
  exact hfix

end Selmer

/-! ### Good reduction at `p ∉ S` and the local torsion map -/

section Local

open ValuativeRel

variable (E : WeierstrassCurve ℚ) (W : WeierstrassCurve ℤ) (p : Nat.Primes)

/-- `E/ℚ_p` is the base change of the integral model `W`, through `ℤ → 𝒪_{ℚ_p}`. -/
theorem baseChange_padic_eq (hW : W.map (Int.castRingHom ℚ) = E) :
    E.baseChange (QpCompletion p) =
      (W.map (algebraMap ℤ 𝒪[QpCompletion p])).baseChange (QpCompletion p) := by
  subst hW
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
  congr 1

/-- `E/ℚ_p` has an integral model over `𝒪_{ℚ_p}`. -/
theorem isIntegral_padic (hW : W.map (Int.castRingHom ℚ) = E) :
    WeierstrassCurve.IsIntegral 𝒪[QpCompletion p] (E.baseChange (QpCompletion p)) :=
  ⟨⟨_, baseChange_padic_eq E W p hW⟩⟩

/-- **Good reduction at `p`**: if `p ∤ Δ(W)`, the integral model of `E/ℚ_p` is elliptic. -/
theorem isElliptic_integralModel_padic (hW : W.map (Int.castRingHom ℚ) = E)
    (hp : ¬ ((p : ℕ) : ℤ) ∣ W.Δ) :
    letI := isIntegral_padic E W p hW
    (WeierstrassCurve.integralModel 𝒪[QpCompletion p]
      (E.baseChange (QpCompletion p))).IsElliptic := by
  have := isIntegral_padic E W p hW
  rw [WeierstrassCurve.integralModel_eq_of_baseChange_eq (baseChange_padic_eq E W p hW).symm,
    WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ, algebraMap_int_eq, eq_intCast]
  exact Padic.isUnit_intCast_integerRing hp

/-- `p ∤ Δ(W)` for a prime `p ∉ S` with `ord_p Δ(E) = 0`. -/
theorem not_dvd_disc [E.IsElliptic] (hW : W.map (Int.castRingHom ℚ) = E) {S : Finset ℕ}
    (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0) (hp : (p : ℕ) ∉ S) :
    ¬ ((p : ℕ) : ℤ) ∣ W.Δ := by
  have h := hgood p p.2 hp
  have hΔ : E.Δ = ((W.Δ : ℤ) : ℚ) := by
    rw [← hW, WeierstrassCurve.map_Δ]
    rfl
  rw [hΔ, padicValRat.of_int, Nat.cast_eq_zero, padicValInt.eq_zero_iff] at h
  rcases h with h1 | h0 | hnd
  · exact absurd h1 p.2.ne_one
  · exfalso
    have hE := E.isUnit_Δ.ne_zero
    rw [hΔ, h0, Int.cast_zero] at hE
    exact hE rfl
  · exact hnd

/-- **`2ⁿ` is a unit in the residue field of `ℚ_p` for odd `p`.** -/
theorem two_pow_residue_ne_zero (hp2 : (p : ℕ) ≠ 2) (n : ℕ) :
    ((2 ^ n : ℕ) : 𝓀[QpCompletion p]) ≠ 0 := by
  have hu : IsUnit ((2 ^ n : ℕ) : 𝒪[QpCompletion p]) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact (Padic.isUnit_two_integerRing hp2).pow n
  rw [← map_natCast (IsLocalRing.residue 𝒪[QpCompletion p])]
  exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 hu

/-- The map `E(ℚˢ) → E(ℚ_pˢ)` along `embFin p` is injective. -/
theorem pointCoeffBaseChange_injective_embFin :
    Function.Injective (E.pointCoeffBaseChange (embFin p)) := by
  classical
  intro P Q h
  simp only [WeierstrassCurve.pointCoeffBaseChange, AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom, EmbeddingLike.apply_eq_iff_eq] at h
  exact E.pointCoeffEquiv.symm.injective (Affine.Point.map_injective _ h)

/-- **The local torsion map `E[2ⁿ](ℚˢ) → E[2ⁿ](ℚ_pˢ)` is bijective**: it is injective and both
groups have `4ⁿ` elements. -/
theorem torsionCoeffBaseChange_bijective_embFin [E.IsElliptic] (n : ℕ) :
    Function.Bijective (E.torsionCoeffBaseChange (embFin p) (2 ^ n)) := by
  have hinj : Function.Injective (E.torsionCoeffBaseChange (embFin p) (2 ^ n)) := by
    intro P Q h
    exact Subtype.ext (pointCoeffBaseChange_injective_embFin E p (congrArg Subtype.val h))
  refine hinj.bijective_of_nat_card_le ?_
  have hQ : IsUnit ((2 ^ n : ℕ) : ℚ) := by
    rw [isUnit_iff_ne_zero]
    positivity
  have hQp : IsUnit ((2 ^ n : ℕ) : QpCompletion p) := by
    rw [isUnit_iff_ne_zero]
    exact_mod_cast (show (2 ^ n : ℕ) ≠ 0 by positivity)
  rw [E.natCard_torsionCoeff hQ, (E.baseChange (QpCompletion p)).natCard_torsionCoeff hQp]

end Local

/-! ### Selmer classes vanish on `N` -/

section SelmerMain

open ValuativeRel

variable (S : Finset ℕ) (E : WeierstrassCurve ℚ) [E.IsElliptic] (hM : MilneEC2Prop81C E S)
  (W : WeierstrassCurve ℤ) (hW : W.map (Int.castRingHom ℚ) = E) (h2 : 2 ∈ S)
  (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0)

include hW h2 hgood in
/-- **Selmer classes are unramified at every `p ∉ S`** (good reduction and `p ∤ 2`), by the
unramifiedness of Kummer classes at good reduction. -/
theorem torsionRes_mem_unramified_of_mem_selmerAt {n : ℕ}
    {c : H1 (AbsoluteGaloisGroup ℚ) (E.TorsionCoeff (2 ^ n))} (hc : c ∈ selmerAt E n)
    {p : Nat.Primes} (hp : (p : ℕ) ∉ S) :
    E.torsionRes (embFin p) (2 ^ n) c ∈
      (E.baseChange (QpCompletion p)).unramifiedTorsionCohomology (2 ^ n) := by
  have := isIntegral_padic E W p hW
  have := isElliptic_integralModel_padic E W p hW (not_dvd_disc E W p hW hgood hp)
  have hp2 : (p : ℕ) ≠ 2 := fun h => hp (by rw [h]; exact h2)
  exact E.torsionRes_mem_unramifiedTorsionCohomology_of_mem_selmerGroup embFin p
    (two_pow_residue_ne_zero p hp2 n) (AddSubgroup.mem_inf.1 hc).1

include hM hW h2 hgood in
/-- **A Selmer cocycle vanishes on the inertia group at `p ∉ S`.** Its restriction to `ℚ_p` is
unramified: on inertia it is the coboundary of some `m = ι_p t`. Inertia maps into
`N = Gal(ℚˢ/K_S)` (unramified direction of the link), which acts trivially on `E[2ⁿ]`, so that
coboundary vanishes, and `ι_p` is injective. -/
theorem cocycle_eq_zero_on_inertia (hA : InertiaFixesOfUnram) {n : ℕ}
    (z : Z1 (AbsoluteGaloisGroup ℚ) (E.TorsionCoeff (2 ^ n)))
    (hz : (z : H1 (AbsoluteGaloisGroup ℚ) (E.TorsionCoeff (2 ^ n))) ∈ selmerAt E n)
    {p : Nat.Primes} (hp : (p : ℕ) ∉ S) {g : AbsoluteGaloisGroup (QpCompletion p)}
    (hg : g ∈ inertiaSep p) :
    (z : AbsoluteGaloisGroup ℚ → E.TorsionCoeff (2 ^ n)) (absoluteGaloisGroupMap (embFin p) g) =
      0 := by
  have hunr := torsionRes_mem_unramified_of_mem_selmerAt S E W hW h2 hgood hz hp
  rw [WeierstrassCurve.mem_unramifiedTorsionCohomology_iff,
    WeierstrassCurve.torsionRes_eq_explicitMap1, explicitMap1_mk, explicitRes1_mk,
    H1pi_eq_zero_iff, mem_B1_iff] at hunr
  obtain ⟨m, hm⟩ := hunr
  have hbij := torsionCoeffBaseChange_bijective_embFin E p n
  obtain ⟨t, rfl⟩ := hbij.2 m
  have h := hm ⟨g, hg⟩
  rw [cocyclesMap1_apply, cocyclesMap1_apply] at h
  simp only [ContinuousMonoidHom.subgroupSubtype_apply, AddMonoidHom.id_apply] at h
  apply hbij.1
  rw [map_zero, ← h]
  change (g • E.torsionCoeffBaseChange (embFin p) (2 ^ n) t -
    E.torsionCoeffBaseChange (embFin p) (2 ^ n) t :
      (E.baseChange (QpCompletion p)).TorsionCoeff (2 ^ n)) = 0
  rw [← WeierstrassCurve.torsionCoeffBaseChange_smul, smul_torsionCoeff_of_mem_NS S E hM W hW h2
    hgood n (absoluteGaloisGroupMap_mem_NS S hA hp hg), sub_self]

/-- The normal closure of a subextension fixed by a normal subgroup `H` of `Gal(ℚ̄/ℚ)` is still
fixed by `H`: its generators are the conjugates `τ a` of elements `a` fixed by `H`, and
`h (τ a) = τ ((τ⁻¹ h τ) a) = τ a`. -/
theorem normalClosure_le_fixedField {H : Subgroup Gal(Qbar/ℚ)} (hH : H.Normal)
    {K : IntermediateField ℚ Qbar} (hK : K ≤ IntermediateField.fixedField H) :
    IntermediateField.normalClosure ℚ K Qbar ≤ IntermediateField.fixedField H := by
  rw [normalClosure_def]
  refine iSup_le fun f => ?_
  rintro _ ⟨a, rfl⟩
  rw [IntermediateField.mem_fixedField_iff]
  intro h hh
  let τ : Gal(Qbar/ℚ) := AlgEquiv.ofBijective (f.liftNormal Qbar)
    (Algebra.IsAlgebraic.bijective_of_isScalarTower' _)
  have hτ : τ (a : Qbar) = f a := AlgHom.liftNormal_commutes f Qbar a
  have hconj : τ⁻¹ * h * τ ∈ H := by
    have := hH.conj_mem h hh τ⁻¹
    rwa [inv_inv] at this
  have hfix := (IntermediateField.mem_fixedField_iff _ _).1 (hK a.2) _ hconj
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply] at hfix
  change h (f a) = f a
  rw [← hτ]
  have := congrArg τ hfix
  rwa [← AlgEquiv.mul_apply τ τ⁻¹, mul_inv_cancel, AlgEquiv.one_apply] at this

include hM hW h2 hgood in
/-- **Maximality of `K_S`: a cocycle vanishing on the inertia groups at all `p ∉ S` vanishes on
`N = Gal(ℚˢ/K_S)`.** The elements `ν ∈ N` with `z ν = 0` form a closed subgroup `H`, normal in
`G_ℚ` (`z (σ ν σ⁻¹) = σ • z ν` for `ν ∈ N`, which acts trivially) and containing every inertia
group at `p ∉ S`. Every element `x` of its fixed field lies in the normal closure `F` of `ℚ(x)`,
which is fixed by `H`, hence by inertia at every `p ∉ S`, hence (ramified direction of the link)
finite Galois and unramified outside `S`, so `F ⊆ K_S`. Thus the fixed field of `H` lies in `K_S`
and, by infinite Galois theory, `N ⊆ H`. -/
theorem cocycle_eq_zero_on_NS (hB : UnramOfInertiaFixes) {n : ℕ}
    (z : Z1 (AbsoluteGaloisGroup ℚ) (E.TorsionCoeff (2 ^ n)))
    (hloc : ∀ p : Nat.Primes, (p : ℕ) ∉ S → ∀ g ∈ inertiaSep p,
      absoluteGaloisGroupMap (embFin p) g ∈ NS S ∧
        (z : AbsoluteGaloisGroup ℚ → E.TorsionCoeff (2 ^ n)) (absoluteGaloisGroupMap (embFin p) g)
          = 0)
    (ν : AbsoluteGaloisGroup ℚ) (hν : ν ∈ NS S) :
    (z : AbsoluteGaloisGroup ℚ → E.TorsionCoeff (2 ^ n)) ν = 0 := by
  let e : Gal(Qbar/ℚ) ≃ₜ* AbsoluteGaloisGroup ℚ := absoluteGaloisGroupRestrictEquiv ℚ
  have hcoc := (mem_Z1_iff.1 z.2).2
  have htriv : ∀ μ ∈ NS S, ∀ t : E.TorsionCoeff (2 ^ n), μ • t = t :=
    fun μ hμ t => smul_torsionCoeff_of_mem_NS S E hM W hW h2 hgood n hμ t
  -- The subgroup `H` of `Gal(ℚ̄/ℚ)`.
  let H : Subgroup Gal(Qbar/ℚ) :=
    { carrier := {σ | e σ ∈ NS S ∧ (z : AbsoluteGaloisGroup ℚ → E.TorsionCoeff (2 ^ n)) (e σ) = 0}
      one_mem' := ⟨by rw [map_one]; exact (NS S).one_mem,
        by rw [map_one]; exact map_one_of_mem_Z1 z.2⟩
      mul_mem' := by
        rintro σ τ ⟨hσ, hzσ⟩ ⟨hτ, hzτ⟩
        refine ⟨by rw [map_mul]; exact (NS S).mul_mem hσ hτ, ?_⟩
        rw [map_mul, hcoc, hzσ, hzτ, smul_zero, add_zero]
      inv_mem' := by
        rintro σ ⟨hσ, hzσ⟩
        refine ⟨by rw [map_inv]; exact (NS S).inv_mem hσ, ?_⟩
        have h1 := hcoc (e σ) (e σ)⁻¹
        rw [mul_inv_cancel, map_one_of_mem_Z1 z.2, hzσ, add_zero, htriv _ hσ] at h1
        rw [map_inv]
        exact h1.symm }
  have hHmem : ∀ σ, σ ∈ H ↔ e σ ∈ NS S ∧
      (z : AbsoluteGaloisGroup ℚ → E.TorsionCoeff (2 ^ n)) (e σ) = 0 := fun _ => Iff.rfl
  have hHnormal : H.Normal := by
    refine ⟨fun σ hσ τ => ?_⟩
    rw [hHmem] at hσ ⊢
    obtain ⟨hσN, hzσ⟩ := hσ
    refine ⟨by rw [map_mul, map_mul, map_inv]; exact (NS_normal S).conj_mem _ hσN _, ?_⟩
    rw [map_mul, map_mul, map_inv, hcoc, hcoc, hzσ, smul_zero, zero_add, mul_smul, htriv _ hσN]
    have h1 := hcoc (e τ) (e τ)⁻¹
    rw [mul_inv_cancel, map_one_of_mem_Z1 z.2] at h1
    exact h1.symm
  have hNclosed : IsClosed ((NS S : Set (AbsoluteGaloisGroup ℚ))) := by
    have : T1Space (GS S) := T2Space.t1Space
    exact isClosed_singleton.preimage (resGQ S).continuous
  have hzclosed : IsClosed ((z : AbsoluteGaloisGroup ℚ → E.TorsionCoeff (2 ^ n)) ⁻¹' {0}) :=
    isClosed_singleton.preimage (mem_Z1_iff.1 z.2).1
  have hHclosed : IsClosed (H : Set Gal(Qbar/ℚ)) :=
    (hNclosed.preimage e.continuous).inter (hzclosed.preimage e.continuous)
  -- The fixed field of `H` lies in `K_S`.
  have hfix : IntermediateField.fixedField H ≤ KS S := by
    intro x hx
    set K := IntermediateField.adjoin ℚ {x}
    have hK : K ≤ IntermediateField.fixedField H :=
      IntermediateField.adjoin_simple_le_iff.2 hx
    have hF := normalClosure_le_fixedField hHnormal hK
    set F := IntermediateField.normalClosure ℚ K Qbar
    have hFH : H ≤ F.fixingSubgroup := (IntermediateField.le_iff_le H F).1 hF
    have hadm : IsUnramOutside S F := by
      refine ⟨inferInstance, inferInstance, fun p hp hpS P hP hPo => ?_⟩
      refine hB ⟨p, hp⟩ F inferInstance (le_trans ?_ hFH) P hP hPo
      rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      obtain ⟨h1, h2'⟩ := hloc ⟨p, hp⟩ hpS g hg
      have hee : e ((absoluteGaloisGroupRestrictEquiv ℚ).symm
          (absoluteGaloisGroupMap (embFin ⟨p, hp⟩) g)) =
            absoluteGaloisGroupMap (embFin ⟨p, hp⟩) g :=
        (absoluteGaloisGroupRestrictEquiv ℚ).apply_symm_apply _
      exact (hHmem _).2 ⟨(congrArg (· ∈ NS S) hee).mpr h1,
        (congrArg (fun y => (z : AbsoluteGaloisGroup ℚ → E.TorsionCoeff (2 ^ n)) y = 0) hee).mpr
          h2'⟩
    exact le_KS hadm (IntermediateField.le_normalClosure K
      (IntermediateField.mem_adjoin_simple_self ℚ x))
  have hle : (KS S).fixingSubgroup ≤ H := by
    have h := IntermediateField.fixingSubgroup_antitone hfix
    rwa [InfiniteGalois.fixingSubgroup_fixedField ⟨H, hHclosed⟩] at h
  have hmem : e.symm ν ∈ (KS S).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    have h := (mem_NS_iff S).1 hν ⟨y, hy⟩
    exact (absoluteGaloisGroupRestrictEquiv_symm_apply_coe ℚ ν (ksSep S ⟨y, hy⟩)).trans
      (congrArg Subtype.val h)
  have := ((hHmem _).1 (hle hmem)).2
  rwa [ContinuousMulEquiv.apply_symm_apply] at this

include hM hW h2 hgood in
/-- **Selmer classes are inflated from `G_S`** (given the local–global link between local inertia
and ramification indices, in both directions). A Selmer cocycle vanishes on the inertia groups at
`p ∉ S` (`cocycle_eq_zero_on_inertia`), hence on `N = Gal(ℚˢ/K_S)` (`cocycle_eq_zero_on_NS`), so
its restriction to `N` is zero and it is inflated (`range_inflGQ`). -/
theorem selmerAt_subset_range_inflGQ_of_link (hA : InertiaFixesOfUnram) (hB : UnramOfInertiaFixes)
    (n : ℕ) : (selmerAt E n : Set (H1 (AbsoluteGaloisGroup ℚ) (E.TorsionCoeff (2 ^ n)))) ⊆
      Set.range (inflGQ S E n) := by
  intro c hc
  induction c using QuotientAddGroup.induction_on with
  | _ z =>
    have hzero := cocycle_eq_zero_on_NS S E hM W hW h2 hgood hB z fun p hp g hg =>
      ⟨absoluteGaloisGroupMap_mem_NS S hA hp hg,
        cocycle_eq_zero_on_inertia S E hM W hW h2 hgood hA z hc hp hg⟩
    have hres : (z : H1 (AbsoluteGaloisGroup ℚ) (E.TorsionCoeff (2 ^ n))) ∈
        (explicitRes1 (AbsoluteGaloisGroup ℚ) (E.TorsionCoeff (2 ^ n)) (NS S)).ker := by
      rw [AddMonoidHom.mem_ker, explicitRes1_mk, H1pi_eq_zero_iff, mem_B1_iff]
      refine ⟨0, fun ν => ?_⟩
      rw [cocyclesMap1_apply]
      simp only [ContinuousMonoidHom.subgroupSubtype_apply, AddMonoidHom.id_apply, smul_zero,
        sub_zero]
      exact (hzero _ ν.2).symm
    rw [← range_inflGQ S E hM W hW h2 hgood n] at hres
    exact hres

end SelmerMain

/-! ## The local–global link between inertia and ramification indices -/

section Link

open ValuativeRel

variable (p : Nat.Primes)

/-- `ℚ̄ ≃ ℚˢ` (every element of `ℚ̄` is separable), as an embedding. -/
def qbarToSep : Qbar →ₐ[ℚ] SeparableClosure ℚ :=
  (IntermediateField.inclusion (fun x _ => mem_separableClosure_qbar x :
    (⊤ : IntermediateField ℚ Qbar) ≤ separableClosure ℚ Qbar)).comp
    IntermediateField.topEquiv.symm.toAlgHom

@[simp]
theorem coe_qbarToSep (y : Qbar) : ((qbarToSep y : SeparableClosure ℚ) : Qbar) = y := rfl

/-- **`ℚ̄ = ℚˢ` in characteristic zero**: `qbarToSep` is bijective. -/
theorem qbarToSep_bijective : Function.Bijective qbarToSep :=
  ⟨qbarToSep.injective, fun w => ⟨(w : Qbar), Subtype.ext rfl⟩⟩

/-- **The embedding `j_p : ℚ̄ → ℚ̄_p`** along `embFin p` (through `ℚ̄ = ℚˢ → ℚ_pˢ ⊆ ℚ̄_p`). -/
def jp : Qbar →ₐ[ℚ] AlgebraicClosure (QpCompletion p) :=
  (((separableClosure (QpCompletion p)
      (AlgebraicClosure (QpCompletion p))).val.restrictScalars ℚ).comp (embFin p)).comp qbarToSep

theorem jp_apply (y : Qbar) :
    jp p y = ((embFin p (qbarToSep y) : SeparableClosure (QpCompletion p)) :
      AlgebraicClosure (QpCompletion p)) := rfl

/-- The automorphism of `ℚ̄` induced by `g ∈ Gal(ℚ̄_p/ℚ_p)` along `embFin p`. -/
def galOfLocal (g : Gal(AlgebraicClosure (QpCompletion p)/QpCompletion p)) : Gal(Qbar/ℚ) :=
  (absoluteGaloisGroupRestrictEquiv ℚ).symm
    (absoluteGaloisGroupMap (embFin p) (absoluteGaloisGroupRestrictEquiv (QpCompletion p) g))

/-- **Compatibility**: `j_p (σ_g y) = g (j_p y)`. -/
theorem jp_galOfLocal (g : Gal(AlgebraicClosure (QpCompletion p)/QpCompletion p)) (y : Qbar) :
    jp p (galOfLocal p g y) = g (jp p y) := by
  set h := absoluteGaloisGroupRestrictEquiv (QpCompletion p) g
  set ψ := absoluteGaloisGroupMap (embFin p) h
  have h1 : qbarToSep (galOfLocal p g y) = ψ (qbarToSep y) := Subtype.ext
    (absoluteGaloisGroupRestrictEquiv_symm_apply_coe ℚ ψ (qbarToSep y))
  rw [jp_apply, jp_apply, h1, absoluteGaloisGroupMap_commutes]
  exact coe_absoluteGaloisGroupRestrictEquiv_apply (QpCompletion p) g _

/-- The elements of the inertia group at `p` in `Gal(ℚ̄/ℚ)` are the `σ_g`, `g` in local inertia. -/
theorem mem_inertiaQbar_iff {σ : Gal(Qbar/ℚ)} :
    σ ∈ inertiaQbar p ↔ ∃ g ∈ inertiaSubgroup (QpCompletion p), galOfLocal p g = σ := by
  constructor
  · rintro ⟨_, ⟨_, ⟨g, hg, rfl⟩, rfl⟩, rfl⟩
    exact ⟨g, hg, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨_, ⟨_, ⟨g, hg, rfl⟩, rfl⟩, rfl⟩

variable (F : IntermediateField ℚ Qbar) [FiniteDimensional ℚ F]

/-- The subextension of `ℚ̄_p/ℚ_p` generated by `j_p(F)` (by the images of a `ℚ`-basis of `F`). -/
def localField : IntermediateField (QpCompletion p) (AlgebraicClosure (QpCompletion p)) :=
  IntermediateField.adjoin (QpCompletion p)
    (Set.range fun i => jp p ((Module.finBasis ℚ F i : F) : Qbar))

/-- `ℚ_p(j_p F)` is finite over `ℚ_p`. -/
instance localField_finiteDimensional : FiniteDimensional (QpCompletion p) (localField p F) :=
  IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x

/-- `j_p(F) ⊆ ℚ_p(j_p F)`. -/
theorem jp_mem_localField {y : Qbar} (hy : y ∈ F) : jp p y ∈ localField p F := by
  set b := Module.finBasis ℚ F
  let T : Submodule ℚ F :=
    (((localField p F).restrictScalars ℚ).toSubalgebra.toSubmodule).comap
      ((jp p).toLinearMap.comp F.val.toLinearMap)
  have hle : Submodule.span ℚ (Set.range b) ≤ T := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  rw [b.span_eq] at hle
  exact hle (Submodule.mem_top : (⟨y, hy⟩ : F) ∈ ⊤)

/-- The inertia group at `p` fixes `F` exactly when local inertia fixes `ℚ_p(j_p F)`. -/
theorem inertiaQbar_le_iff :
    inertiaQbar p ≤ F.fixingSubgroup ↔
      inertiaSubgroup (QpCompletion p) ≤ (localField p F).fixingSubgroup := by
  constructor
  · intro h
    refine (IntermediateField.le_iff_le (inertiaSubgroup (QpCompletion p)) _).1 ?_
    rw [localField, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    refine (IntermediateField.mem_fixedField_iff _ _).2 fun g hg => ?_
    have hσ := h ((mem_inertiaQbar_iff p).2 ⟨g, hg, rfl⟩)
    rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
    rw [← jp_galOfLocal, hσ _ (Module.finBasis ℚ F i).2]
  · intro h σ hσ
    obtain ⟨g, hg, rfl⟩ := (mem_inertiaQbar_iff p).1 hσ
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    have hfix :=
      (IntermediateField.mem_fixingSubgroup_iff _ _).1 (h hg) _ (jp_mem_localField p F hy)
    exact (jp p).injective ((jp_galOfLocal p g y).trans hfix)

variable {p F}

/-- An element of a field with a valuative relation that is integral over `ℤ` lies in the
valuation ring. -/
theorem mem_integer_of_isIntegral_int {L : Type*} [Field L] [ValuativeRel L] {x : L}
    (h : IsIntegral ℤ x) : x ∈ 𝒪[L] :=
  Valuation.Integers.mem_of_integral (Valuation.integer.integers _) (h.tower_top (A := 𝒪[L]))

/-- `p` lies in the maximal ideal of the integer ring of any finite extension of `ℚ_p`. -/
theorem natCast_mem_maximalIdeal (M : IntermediateField (QpCompletion p)
      (AlgebraicClosure (QpCompletion p)))
    [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [ValuativeExtension (QpCompletion p) M] :
    ((p : ℕ) : 𝒪[M]) ∈ IsLocalRing.maximalIdeal 𝒪[M] := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  rw [← map_natCast (algebraMap 𝒪[QpCompletion p] 𝒪[M])] at hu
  exact (TauCeti.Padic.irreducible_natCast_self (p : ℕ)).not_isUnit
    (isUnit_of_map_unit (algebraMap 𝒪[QpCompletion p] 𝒪[M]) _ hu)

omit [FiniteDimensional ℚ F] in
/-- **The prime of `𝓞_F` below the maximal ideal of a local field containing `j_p(F)`.** For a
finite extension `M` of `ℚ_p` inside `ℚ̄_p` containing `j_p(F)`, `j_p` restricts to a ring map
`𝓞_F → 𝒪_M` (integral elements lie in the valuation ring), and the pullback of the maximal
ideal of `𝒪_M` is a prime of `𝓞_F` over `p`. -/
theorem exists_ringHom_integerRing (M : IntermediateField (QpCompletion p)
      (AlgebraicClosure (QpCompletion p)))
    [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [ValuativeExtension (QpCompletion p) M] (hM : ∀ y ∈ F, jp p y ∈ M) :
    ∃ j0 : NumberField.RingOfIntegers F →+* 𝒪[M],
      (∀ y, ((j0 y : M) : AlgebraicClosure (QpCompletion p)) = jp p ((y : F) : Qbar)) ∧
      ((IsLocalRing.maximalIdeal 𝒪[M]).comap j0).LiesOver (Ideal.span {((p : ℕ) : ℤ)}) := by
  let jM : F →+* M :=
    { toFun := fun y => ⟨jp p y, hM y y.2⟩
      map_one' := Subtype.ext (map_one (jp p))
      map_mul' := fun a b => Subtype.ext (map_mul (jp p) (a : Qbar) (b : Qbar))
      map_zero' := Subtype.ext (map_zero (jp p))
      map_add' := fun a b => Subtype.ext (map_add (jp p) (a : Qbar) (b : Qbar)) }
  let jO : NumberField.RingOfIntegers F →+* M :=
    jM.comp (algebraMap (NumberField.RingOfIntegers F) F)
  have hint : ∀ y, jO y ∈ 𝒪[M] := fun y => mem_integer_of_isIntegral_int (y.2.map jM.toIntAlgHom)
  refine ⟨jO.codRestrict 𝒪[M] hint, fun y => rfl, ?_⟩
  rw [Ideal.liesOver_iff, Ideal.under, Ideal.comap_comap]
  have hcomp : (jO.codRestrict 𝒪[M] hint).comp (algebraMap ℤ (NumberField.RingOfIntegers F)) =
      Int.castRingHom 𝒪[M] := RingHom.ext_int _ _
  rw [hcomp]
  refine (Int.ideal_span_isMaximal_of_prime (p : ℕ)).eq_of_le ?_ ?_
  · exact (Ideal.comap_ne_top _ (IsLocalRing.maximalIdeal.isMaximal 𝒪[M]).ne_top)
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, eq_intCast,
      Int.cast_natCast]
    exact natCast_mem_maximalIdeal M

/-- `ℚ_p` has maximal ideal `(p)`. -/
theorem maximalIdeal_padic_eq :
    IsLocalRing.maximalIdeal 𝒪[QpCompletion p] = Ideal.span {((p : ℕ) : 𝒪[QpCompletion p])} :=
  (IsDiscreteValuationRing.irreducible_iff_uniformizer _).1
    (TauCeti.Padic.irreducible_natCast_self (p : ℕ))

variable (p F) in
/-- **The ramified direction of the link.** If the inertia group at `p` fixes the finite Galois
subextension `F`, then local inertia fixes `M = ℚ_p(j_p F)`, so `M/ℚ_p` is unramified and the
maximal ideal of `𝒪_M` is `(p)`. For the prime `P₀` of `𝓞_F` below it, `p ∈ P₀²` would give
`p ∈ (p²)` in `𝒪_M`, making `p` a unit; so `e(P₀/p) = 1`, and all primes over `p` have the same
ramification index (Galois). -/
theorem unramAtPrime_of_inertiaQbar_le [Normal ℚ F] (hfix : inertiaQbar p ≤ F.fixingSubgroup) :
    UnramAtPrime F p := by
  have : NumberField F := ⟨⟩
  have hloc := (inertiaQbar_le_iff p F).1 hfix
  set M := localField p F with hMdef
  let : ValuativeRel M := finiteIntermediateFieldValuativeRel (QpCompletion p) _ M
  let : TopologicalSpace M := finiteIntermediateFieldTopology (QpCompletion p) _ M
  have : IsNonarchimedeanLocalField M :=
    finiteIntermediateField_isNonarchimedeanLocalField (QpCompletion p) _ M
  have : ValuativeExtension (QpCompletion p) M :=
    finiteIntermediateField_valuativeExtension (QpCompletion p) _ M
  have hun : IsUnramified (QpCompletion p) M :=
    (TauCeti.inertiaSubgroup_le_fixingSubgroup_iff M).1 hloc
  obtain ⟨j0, -, hlies⟩ := exists_ringHom_integerRing M fun y hy => jp_mem_localField p F hy
  set P0 := (IsLocalRing.maximalIdeal 𝒪[M]).comap j0 with hP0
  have hmax : IsLocalRing.maximalIdeal 𝒪[M] = Ideal.span {((p : ℕ) : 𝒪[M])} := by
    rw [← IsUnramified.map_maximalIdeal (K := QpCompletion p) (L := M), maximalIdeal_padic_eq,
      Ideal.map_span, Set.image_singleton, map_natCast]
  have hp0 : Ideal.span {((p : ℕ) : ℤ)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast p.2.ne_zero
  have he1 : P0.ramificationIdx ℤ = 1 := by
    rw [← Ideal.ramificationIdx'_eq_ramificationIdx (Ideal.span {((p : ℕ) : ℤ)}) P0 hp0]
    apply Ideal.ramificationIdx'_spec
    · rw [pow_one, Ideal.map_le_iff_le_comap]
      exact le_of_eq hlies.over
    · intro hle
      have hpmem : algebraMap ℤ (NumberField.RingOfIntegers F) ((p : ℕ) : ℤ) ∈ P0 ^ (1 + 1) :=
        hle (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _))
      have h2 : j0 (algebraMap ℤ (NumberField.RingOfIntegers F) ((p : ℕ) : ℤ)) ∈
          (IsLocalRing.maximalIdeal 𝒪[M]) ^ (1 + 1) := by
        have h := Ideal.mem_map_of_mem j0 hpmem
        rw [Ideal.map_pow] at h
        exact Ideal.pow_right_mono (Ideal.map_comap_le) _ h
      rw [algebraMap_int_eq, eq_intCast, map_intCast, Int.cast_natCast, hmax,
        Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h2
      obtain ⟨u, hu⟩ := h2
      have hpne : ((p : ℕ) : 𝒪[M]) ≠ 0 := by
        intro h0
        have h0' := congrArg (fun x : 𝒪[M] => (x : M)) h0
        simp only [ZeroMemClass.coe_zero] at h0'
        exact p.2.ne_zero (by exact_mod_cast h0')
      have h1 : ((p : ℕ) : 𝒪[M]) * u = 1 := by
        refine mul_left_cancel₀ hpne ?_
        rw [mul_one, ← mul_assoc, ← pow_two]
        exact hu.symm
      exact (IsLocalRing.mem_maximalIdeal _).1 (natCast_mem_maximalIdeal M)
        (IsUnit.of_mul_eq_one u h1)
  intro P hP hPo
  have : IsGalois ℚ F := ⟨⟩
  have : IsGaloisGroup (F ≃ₐ[ℚ] F) ℤ (NumberField.RingOfIntegers F) :=
    IsGaloisGroup.of_isFractionRing _ _ _ ℚ F
  rw [← Ideal.ramificationIdx_eq_of_isGaloisGroup (Ideal.span {((p : ℕ) : ℤ)}) P0 P
    (F ≃ₐ[ℚ] F)]
  exact he1

/-- **The ramified direction of the link holds.** -/
theorem unramOfInertiaFixes : UnramOfInertiaFixes :=
  fun p F _ _ hfix => unramAtPrime_of_inertiaQbar_le p F hfix

variable (p F) in
/-- **The unramified direction of the link.** Let `F` be finite Galois and unramified at `p`, and
`g` in local inertia. On the finite normal extension `L` of `ℚ_p` generated by `j_p(F)` (normal
closure), `g` acts in the inertia group `G₀`: `g x ≡ x` modulo the maximal ideal of `𝒪_L`. Hence
the restriction of `σ_g` to `F` lies in the inertia group of the prime `P₀` of `𝓞_F` below the
maximal ideal of `𝒪_L`; that inertia group has order `e(P₀/p) = 1`, so `σ_g` fixes `F`. -/
theorem inertiaQbar_le_of_unramAtPrime [Normal ℚ F] (hun : UnramAtPrime F p) :
    inertiaQbar p ≤ F.fixingSubgroup := by
  have : NumberField F := ⟨⟩
  intro σ hσ
  obtain ⟨g, hg, rfl⟩ := (mem_inertiaQbar_iff p).1 hσ
  set L := IntermediateField.normalClosure (QpCompletion p) (localField p F)
    (AlgebraicClosure (QpCompletion p)) with hLdef
  let : ValuativeRel L := finiteIntermediateFieldValuativeRel (QpCompletion p) _ L
  let : TopologicalSpace L := finiteIntermediateFieldTopology (QpCompletion p) _ L
  have : IsNonarchimedeanLocalField L :=
    finiteIntermediateField_isNonarchimedeanLocalField (QpCompletion p) _ L
  have : ValuativeExtension (QpCompletion p) L :=
    finiteIntermediateField_valuativeExtension (QpCompletion p) _ L
  have hjL : ∀ y ∈ F, jp p y ∈ L := fun y hy =>
    IntermediateField.le_normalClosure (localField p F) (jp_mem_localField p F hy)
  obtain ⟨j0, hj0, hlies⟩ := exists_ringHom_integerRing L hjL
  set P0 := (IsLocalRing.maximalIdeal 𝒪[L]).comap j0 with hP0
  have hG0 := TauCeti.restrictNormal_mem_lowerRamificationGroup_zero L hg
  rw [LocalFieldsRamification.mem_lowerRamificationGroup_iff] at hG0
  set τ := AlgEquiv.restrictNormal g L with hτ
  set σF : F ≃ₐ[ℚ] F := AlgEquiv.restrictNormal (galOfLocal p g) F with hσF
  have hσF_apply : ∀ y : F, ((σF y : F) : Qbar) = galOfLocal p g y := fun y =>
    AlgEquiv.restrictNormal_commutes (galOfLocal p g) F y
  have hkey : ∀ y : NumberField.RingOfIntegers F, j0 (σF • y) = τ • j0 y := by
    intro y
    apply Subtype.ext
    apply Subtype.ext
    rw [AlgEquiv.coe_smul_integerRing, hj0]
    change jp p ((σF (y : F) : F) : Qbar) = _
    rw [hσF_apply]
    refine (jp_galOfLocal p g _).trans ?_
    rw [hτ, ← hj0 y]
    exact (AlgEquiv.restrictNormal_commutes g L (j0 y : L)).symm
  have hin : σF ∈ Ideal.inertia (F ≃ₐ[ℚ] F) P0 := by
    rw [Ideal.mem_inertia]
    intro y
    rw [hP0, Ideal.mem_comap, map_sub, hkey]
    simpa using hG0 (j0 y)
  have : IsGalois ℚ F := ⟨⟩
  have : IsGaloisGroup (F ≃ₐ[ℚ] F) ℤ (NumberField.RingOfIntegers F) :=
    IsGaloisGroup.of_isFractionRing _ _ _ ℚ F
  have hcard : Nat.card (Ideal.inertia (F ≃ₐ[ℚ] F) P0) = 1 := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn (Ideal.span {((p : ℕ) : ℤ)}) P0,
      Ideal.ramificationIdxIn_eq_ramificationIdx (Ideal.span {((p : ℕ) : ℤ)}) P0 (F ≃ₐ[ℚ] F)]
    exact hun P0 inferInstance hlies
  have hσF1 : σF = 1 := by
    have : Subsingleton (Ideal.inertia (F ≃ₐ[ℚ] F) P0) :=
      (Nat.card_eq_one_iff_unique.1 hcard).1
    exact congrArg Subtype.val (Subsingleton.elim (⟨σF, hin⟩ : Ideal.inertia (F ≃ₐ[ℚ] F) P0)
      ⟨1, one_mem _⟩)
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro y hy
  rw [← hσF_apply ⟨y, hy⟩, hσF1]
  rfl

/-- **The unramified direction of the link holds.** -/
theorem inertiaFixesOfUnram : InertiaFixesOfUnram :=
  fun p F _ _ hun => inertiaQbar_le_of_unramAtPrime p F hun

end Link

/-! ## Selmer classes are inflated (under the Milne hypotheses; the local–global link is proved) -/

section SelmerFinal

variable (S : Finset ℕ) (E : WeierstrassCurve ℚ) [E.IsElliptic] (hM : MilneEC2Prop81C E S)
  (W : WeierstrassCurve ℤ) (hW : W.map (Int.castRingHom ℚ) = E) (h2 : 2 ∈ S)
  (hgood : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0)

include hM hW h2 hgood in
/-- **Selmer classes are inflated from `G_S`**: every class of `Sel_{2ⁿ}(E/ℚ)` lies in the image of
`inflGQ n : H¹(G_S, E[2ⁿ](K_S)) → H¹(G_ℚ, E[2ⁿ](ℚˢ))`. Both directions of the local–global link
between local inertia and ramification indices are proved above (`inertiaFixesOfUnram`,
`unramOfInertiaFixes`). -/
theorem selmerAt_subset_range_inflGQ (n : ℕ) :
    (selmerAt E n : Set (H1 (AbsoluteGaloisGroup ℚ) (E.TorsionCoeff (2 ^ n)))) ⊆
      Set.range (inflGQ S E n) :=
  selmerAt_subset_range_inflGQ_of_link S E hM W hW h2 hgood inertiaFixesOfUnram
    unramOfInertiaFixes n

end SelmerFinal

end ZInQ.Contrib.GaloisPT
