import ZInQKernel.Contrib.RC53Assist.CentralBridge.Inflation
import ZInQKernel.Contrib.RC53Assist.CentralBridge.UnramifiedCriterion

/-!
# Descent of unramified cocycles from `G_K` to `G_{K,S}`

Let `K = ℚ(√k) ⊆ ℚˢ`, let `S` be a set of finite places of `K`, let `K_S` be the maximal extension
of `K` unramified outside `S`, and let `E` have full two-power torsion over `K_S`. Write `G_K ≤ G_ℚ`
for the subgroup fixing `K`, `φ : G_K → G_{K,S}` for the restriction map, and
`M = E(K_S)[2^∞] ≃ E(ℚˢ)[2^∞] = M'` for the identification along `K_S ⊆ ℚˢ`, equivariant along `φ`.

A continuous `1`-cocycle `z : G_K → M'` vanishing on the inertia group at every finite place
`q ∉ S` is inflated from a continuous `1`-cocycle `α : G_{K,S} → M`: `z σ = α (φ σ)` for all `σ`,
read through `M ≃ M'`.

Proof.
* The kernel `H` of `φ` acts trivially on `M'`. The elements of `H` at which `z` vanishes form a
  closed subgroup `N` of `G_K`, normal because `z (σ h σ⁻¹) = σ • z h` for `h ∈ H`.
* The fixed field `L` of `N` is normal over `K`. The inertia groups at the places `q ∉ S` lie in
  `H` and, by hypothesis, in `N`; so `L ⊆ K_S`, by the characterization of `K_S` through inertia.
* Every element of `H` fixes `K_S`, hence `L`, so it lies in the subgroup fixing `L`, which is
  `N` because `N` is closed (infinite Galois theory). Hence `z` vanishes on `H`.
* So `z` is constant on the fibres of `φ`, and `α (φ σ) = z σ` defines a `1`-cocycle of
  `G_{K,S}`. It is continuous because `φ`, a continuous surjection from a compact group onto a
  Hausdorff group, is a quotient map.

## Main results

* `exists_inflation_of_unramified`: the descent, on cocycles.
* `exists_inflation_of_unramified_H1`: the descent, on classes in `H¹`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC53Assist.CentralBridge

open NumberField IsDedekindDomain WeierstrassCurve TauCeti TauCeti.ContCohomology
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Manuscript.RC53Assist.CentralUniversal
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Manuscript.RC53Assist.QuadraticDescent

/-! ### Continuous `1`-cocycles -/

/-- The cocycle identity of a continuous `1`-cocycle. -/
private theorem apply_mul_of_Z1 {G M : Type*} [Monoid G] [TopologicalSpace G] [AddCommGroup M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [DistribMulAction G M] (z : Z1 G M)
    (g h : G) : (z : G → M) (g * h) = g • (z : G → M) h + (z : G → M) g :=
  (mem_Z1_iff.1 z.2).2 g h

/-- A continuous cochain satisfying the cocycle identity is a continuous `1`-cocycle. -/
private theorem mem_Z1_of_continuous {G M : Type*} [Monoid G] [TopologicalSpace G]
    [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [DistribMulAction G M]
    {f : G → M} (hc : Continuous f) (hm : ∀ g h : G, f (g * h) = g • f h + f g) : f ∈ Z1 G M :=
  mem_Z1_iff.2 ⟨hc, hm⟩

/-! ### Closed normal subgroups of `G_K` containing inertia -/

section Inertia

variable {K : Type} [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))

/-- The fixed field of a normal subgroup of `G_K` is normal over `K`. -/
theorem normal_fixedField_of_normal (N : Subgroup Gal(AlgebraicClosure K/K)) (hN : N.Normal) :
    Normal K (IntermediateField.fixedField N) := by
  refine IntermediateField.normal_iff_forall_map_le'.2 fun σ y hy => ?_
  obtain ⟨x, hx, rfl⟩ := (IntermediateField.mem_map _).1 hy
  rw [IntermediateField.mem_fixedField_iff] at hx ⊢
  intro τ hτ
  have hmem : (σ⁻¹ * τ * σ : Gal(AlgebraicClosure K/K)) ∈ N := hN.conj_mem' τ hτ σ
  have h1 := hx _ hmem
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq] at h1
  exact h1

/-- **A closed normal subgroup of `G_K` containing the inertia groups at the places outside `S`
contains the kernel of `G_K → G_{K,S}`.** Its fixed field is normal over `K` and fixed by inertia
outside `S`, so it lies in `K_S`. An element acting trivially on `K_S` fixes it, so it lies in the
subgroup fixing it, which is the closed subgroup itself (infinite Galois theory). -/
theorem mem_of_resAbsCont_eq_one (N : Subgroup Gal(AlgebraicClosure K/K)) (hN : N.Normal)
    (hc : IsClosed (N : Set Gal(AlgebraicClosure K/K)))
    (hinert : ∀ q ∉ S, ∀ g : Gloc K q, urRes K q g = 1 → decompMap K q g ∈ N)
    {τ : Field.absoluteGaloisGroup K} (hτ : resAbsCont K S τ = 1) : τ ∈ N := by
  have := normal_fixedField_of_normal N hN
  have hle : IntermediateField.fixedField N ≤ unramifiedOutside K S :=
    le_unramifiedOutside_of_urRes_of_normal K S _ fun q hq g hg x hx =>
      (IntermediateField.mem_fixedField_iff N x).1 hx (decompMap K q g) (hinert q hq g hg)
  have hfix : (IntermediateField.fixedField N).fixingSubgroup = N :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨N, hc⟩
  have hmem : (τ : Gal(AlgebraicClosure K/K)) ∈
      (IntermediateField.fixedField N).fixingSubgroup := by
    refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
    have h := inclS_galS_resAbsCont K S τ ⟨x, hle hx⟩
    rw [hτ] at h
    exact h.symm
  exact (SetLike.ext_iff.1 hfix _).1 hmem

end Inertia

section Descent

variable (k : ℤ) (S : Set (HeightOneSpectrum (𝓞 (QuadraticField k)))) (ℓ : ℕ)

/-- Equality in `ℚ̄` is decided classically, as for the points of `E(ℚˢ)`. -/
local instance (priority := high) descentDecEqAlgQ : DecidableEq (AlgebraicClosure ℚ) :=
  fun a b => Classical.propDecidable (a = b)

/-- The elements of `G_K`, taken at an algebraic closure of `K`, which act trivially on `K_S` and
at which `z`, read on `G_K` through the identification with the subgroup of `G_ℚ` fixing `K`,
vanishes. -/
def unrDescentKer (z : Z1 (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ))) :
    Subgroup (Field.absoluteGaloisGroup (QuadraticField k)) where
  carrier := {τ | resAbsCont _ S τ = 1 ∧
    (z : galK (sqrtK k) → TwoPowerCoeff (Ecurve ℓ)) ((galKEquiv k).symm τ) = 0}
  one_mem' := ⟨map_one _, by rw [map_one]; exact map_one_of_mem_Z1 z.2⟩
  mul_mem' {a b} ha hb := by
    refine ⟨by rw [map_mul, ha.1, hb.1, one_mul], ?_⟩
    rw [map_mul, apply_mul_of_Z1, ha.2, hb.2, smul_zero, add_zero]
  inv_mem' {a} ha := by
    refine ⟨by rw [map_inv, ha.1, inv_one], ?_⟩
    have h := map_inv_of_mem_Z1 z.2 ((galKEquiv k).symm a)
    rw [ha.2, neg_zero] at h
    rw [map_inv]
    exact (smul_eq_zero_iff_eq _).1 h

theorem mem_unrDescentKer {z : Z1 (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ))}
    {τ : Field.absoluteGaloisGroup (QuadraticField k)} :
    τ ∈ unrDescentKer k S ℓ z ↔ resAbsCont _ S τ = 1 ∧
      (z : galK (sqrtK k) → TwoPowerCoeff (Ecurve ℓ)) ((galKEquiv k).symm τ) = 0 :=
  Iff.rfl

/-- `unrDescentKer` is closed: it is cut out by two continuous maps to Hausdorff spaces. -/
theorem isClosed_unrDescentKer (z : Z1 (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ))) :
    IsClosed (unrDescentKer k S ℓ z : Set (Field.absoluteGaloisGroup (QuadraticField k))) :=
  (isClosed_eq (map_continuous (resAbsCont _ S)) continuous_const).inter
    (isClosed_eq ((mem_Z1_iff.1 z.2).1.comp (map_continuous (galKEquiv k).symm))
      continuous_const)

/-- **`G_K → G_{K,S}` is a quotient map**: a continuous surjection from a compact group onto a
Hausdorff group. -/
theorem isQuotientMap_inflGroupHom : Topology.IsQuotientMap (inflGroupHom k S) :=
  haveI : CompactSpace (galK (sqrtK k)) := (galKEquiv k).toHomeomorph.symm.compactSpace
  IsClosedMap.isQuotientMap (map_continuous (inflGroupHom k S)).isClosedMap
    (map_continuous (inflGroupHom k S)) (inflGroupHom_surjective k S)

variable [((Ecurve ℓ).baseChange (QuadraticField k)).IsElliptic]
  (hFull : ∀ n : ℕ,
    FullTorsion (QuadraticField k) S ((Ecurve ℓ).baseChange (QuadraticField k)) (2 ^ n))

include hFull in
/-- An element of `G_K` acting trivially on `K_S` acts trivially on `E(ℚˢ)[2^∞]`. -/
theorem smul_eq_self_of_resAbsCont_eq_one {τ : Field.absoluteGaloisGroup (QuadraticField k)}
    (hτ : resAbsCont _ S τ = 1) (m : TwoPowerCoeff (Ecurve ℓ)) :
    (galKEquiv k).symm τ • m = m := by
  refine smul_eq_self_of_inflGroupHom_eq_one k S ℓ hFull ?_ m
  change resAbsCont _ S (galKEquiv k ((galKEquiv k).symm τ)) = 1
  rw [ContinuousMulEquiv.apply_symm_apply]
  exact hτ

include hFull in
/-- `unrDescentKer` is normal: for `h` acting trivially on the coefficients,
`z (σ h σ⁻¹) = σ • z h`. -/
theorem unrDescentKer_normal (z : Z1 (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ))) :
    (unrDescentKer k S ℓ z).Normal := by
  refine ⟨fun n hn g => (mem_unrDescentKer k S ℓ).2 ⟨?_, ?_⟩⟩
  · rw [map_mul, map_mul, ((mem_unrDescentKer k S ℓ).1 hn).1, mul_one, ← map_mul,
      mul_inv_cancel, map_one]
  · have ht := smul_eq_self_of_resAbsCont_eq_one k S ℓ hFull ((mem_unrDescentKer k S ℓ).1 hn).1
    rw [map_mul, map_mul, map_inv, apply_mul_of_Z1, apply_mul_of_Z1, mul_smul, ht,
      ((mem_unrDescentKer k S ℓ).1 hn).2, smul_zero, zero_add, ← apply_mul_of_Z1,
      mul_inv_cancel, map_one_of_mem_Z1 z.2]

include hFull in
/-- **The cocycle vanishes on the kernel of `G_K → G_{K,S}`.** -/
theorem apply_eq_zero_of_inflGroupHom_eq_one
    (z : Z1 (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ)))
    (hunr : ∀ q ∉ S, ∀ g : Gloc (QuadraticField k) q, urRes (QuadraticField k) q g = 1 →
      (z : galK (sqrtK k) → TwoPowerCoeff (Ecurve ℓ))
        ((galKEquiv k).symm (decompMap (QuadraticField k) q g)) = 0)
    {σ : galK (sqrtK k)} (hσ : inflGroupHom k S σ = 1) :
    (z : galK (sqrtK k) → TwoPowerCoeff (Ecurve ℓ)) σ = 0 := by
  have h := ((mem_unrDescentKer k S ℓ).1 (mem_of_resAbsCont_eq_one S (unrDescentKer k S ℓ z)
    (unrDescentKer_normal k S ℓ hFull z) (isClosed_unrDescentKer k S ℓ z)
    (fun q hq g hg => (mem_unrDescentKer k S ℓ).2
      ⟨locMap_eq_one_of_urRes_eq_one _ S q hq g hg, hunr q hq g hg⟩)
    (τ := galKEquiv k σ) (show resAbsCont _ S (galKEquiv k σ) = 1 from hσ))).2
  rwa [ContinuousMulEquiv.symm_apply_apply] at h

include hFull in
/-- The cocycle is constant on the fibres of `G_K → G_{K,S}`. -/
theorem apply_eq_of_inflGroupHom_eq (z : Z1 (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ)))
    (hunr : ∀ q ∉ S, ∀ g : Gloc (QuadraticField k) q, urRes (QuadraticField k) q g = 1 →
      (z : galK (sqrtK k) → TwoPowerCoeff (Ecurve ℓ))
        ((galKEquiv k).symm (decompMap (QuadraticField k) q g)) = 0)
    {σ σ' : galK (sqrtK k)} (h : inflGroupHom k S σ = inflGroupHom k S σ') :
    (z : galK (sqrtK k) → TwoPowerCoeff (Ecurve ℓ)) σ =
      (z : galK (sqrtK k) → TwoPowerCoeff (Ecurve ℓ)) σ' := by
  have h0 := apply_eq_zero_of_inflGroupHom_eq_one k S ℓ hFull z hunr (σ := σ⁻¹ * σ')
    (by rw [map_mul, map_inv, h, inv_mul_cancel])
  have h1 := apply_mul_of_Z1 z σ (σ⁻¹ * σ')
  rw [mul_inv_cancel_left, h0, smul_zero, zero_add] at h1
  exact h1.symm

/-- **The descended cochain** `G_{K,S} → E(K_S)[2^∞]`: its value at `g` is the value of `z` at a
chosen preimage of `g` in `G_K`, carried to `E(K_S)[2^∞]`. -/
def unrDescentCochain (z : Z1 (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ))) :
    GKS (QuadraticField k) S →
      twoPowTorsion (QuadraticField k) S ((Ecurve ℓ).baseChange (QuadraticField k)) :=
  fun g => (inflCoeff k S ℓ hFull).symm ((z : galK (sqrtK k) → TwoPowerCoeff (Ecurve ℓ))
    (Function.surjInv (inflGroupHom_surjective k S) g))

theorem unrDescentCochain_inflGroupHom (z : Z1 (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ)))
    (hunr : ∀ q ∉ S, ∀ g : Gloc (QuadraticField k) q, urRes (QuadraticField k) q g = 1 →
      (z : galK (sqrtK k) → TwoPowerCoeff (Ecurve ℓ))
        ((galKEquiv k).symm (decompMap (QuadraticField k) q g)) = 0)
    (σ : galK (sqrtK k)) :
    unrDescentCochain k S ℓ hFull z (inflGroupHom k S σ) =
      (inflCoeff k S ℓ hFull).symm ((z : galK (sqrtK k) → TwoPowerCoeff (Ecurve ℓ)) σ) :=
  congrArg (inflCoeff k S ℓ hFull).symm
    (apply_eq_of_inflGroupHom_eq k S ℓ hFull z hunr (Function.surjInv_eq _ _))

/-- The descended cochain is a continuous `1`-cocycle. -/
theorem unrDescentCochain_mem_Z1 (z : Z1 (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ)))
    (hunr : ∀ q ∉ S, ∀ g : Gloc (QuadraticField k) q, urRes (QuadraticField k) q g = 1 →
      (z : galK (sqrtK k) → TwoPowerCoeff (Ecurve ℓ))
        ((galKEquiv k).symm (decompMap (QuadraticField k) q g)) = 0) :
    unrDescentCochain k S ℓ hFull z ∈ Z1 (GKS (QuadraticField k) S)
      (twoPowTorsion (QuadraticField k) S ((Ecurve ℓ).baseChange (QuadraticField k))) := by
  have hφ := unrDescentCochain_inflGroupHom k S ℓ hFull z hunr
  refine mem_Z1_of_continuous ((isQuotientMap_inflGroupHom k S).continuous_iff.2 ?_)
    fun g₁ g₂ => ?_
  · have h : unrDescentCochain k S ℓ hFull z ∘ inflGroupHom k S =
        (inflCoeff k S ℓ hFull).symm ∘ (z : galK (sqrtK k) → TwoPowerCoeff (Ecurve ℓ)) :=
      funext hφ
    rw [h]
    exact continuous_of_discreteTopology.comp (mem_Z1_iff.1 z.2).1
  · obtain ⟨σ₁, rfl⟩ := inflGroupHom_surjective k S g₁
    obtain ⟨σ₂, rfl⟩ := inflGroupHom_surjective k S g₂
    rw [← map_mul (inflGroupHom k S), hφ, hφ, hφ, apply_mul_of_Z1]
    apply (inflCoeff k S ℓ hFull).injective
    simp only [map_add, inflCoeff_smul, AddEquiv.apply_symm_apply]

/-- **Descent of unramified cocycles.** A continuous `1`-cocycle `z : G_K → E(ℚˢ)[2^∞]`
vanishing on the inertia groups at the places outside `S` is inflated from a continuous
`1`-cocycle `α : G_{K,S} → E(K_S)[2^∞]`. -/
theorem exists_inflation_of_unramified (z : Z1 (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ)))
    (hunr : ∀ q ∉ S, ∀ g : Gloc (QuadraticField k) q, urRes (QuadraticField k) q g = 1 →
      (z : galK (sqrtK k) → TwoPowerCoeff (Ecurve ℓ))
        ((galKEquiv k).symm (decompMap (QuadraticField k) q g)) = 0) :
    ∃ α : Z1 (GKS (QuadraticField k) S)
        (twoPowTorsion (QuadraticField k) S ((Ecurve ℓ).baseChange (QuadraticField k))),
      ∀ σ : galK (sqrtK k), (z : galK (sqrtK k) → TwoPowerCoeff (Ecurve ℓ)) σ =
        inflCoeff k S ℓ hFull ((α : GKS (QuadraticField k) S →
          twoPowTorsion (QuadraticField k) S ((Ecurve ℓ).baseChange (QuadraticField k)))
            (inflGroupHom k S σ)) :=
  ⟨⟨unrDescentCochain k S ℓ hFull z, unrDescentCochain_mem_Z1 k S ℓ hFull z hunr⟩, fun σ =>
    ((inflCoeff k S ℓ hFull).apply_symm_apply _).symm.trans (congrArg (inflCoeff k S ℓ hFull)
      (unrDescentCochain_inflGroupHom k S ℓ hFull z hunr σ).symm)⟩

/-- **Descent of unramified classes.** The class of `z` in `H¹(G_K, E(ℚˢ)[2^∞])` is the image of
the class of a continuous `1`-cocycle of `G_{K,S}` under the map
`H¹(G_{K,S}, E(K_S)[2^∞]) → H¹(G_K, E(ℚˢ)[2^∞])` induced by `G_K → G_{K,S}` and
`E(K_S)[2^∞] ≃ E(ℚˢ)[2^∞]`. -/
theorem exists_inflation_of_unramified_H1
    (z : Z1 (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ)))
    (hunr : ∀ q ∉ S, ∀ g : Gloc (QuadraticField k) q, urRes (QuadraticField k) q g = 1 →
      (z : galK (sqrtK k) → TwoPowerCoeff (Ecurve ℓ))
        ((galKEquiv k).symm (decompMap (QuadraticField k) q g)) = 0) :
    ∃ α : Z1 (GKS (QuadraticField k) S)
        (twoPowTorsion (QuadraticField k) S ((Ecurve ℓ).baseChange (QuadraticField k))),
      explicitMap1 (GKS (QuadraticField k) S)
          (twoPowTorsion (QuadraticField k) S ((Ecurve ℓ).baseChange (QuadraticField k)))
          (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ)) (inflGroupHom k S)
          (inflCoeff k S ℓ hFull).toAddMonoidHom continuous_of_discreteTopology
          (inflCoeff_smul k S ℓ hFull)
          (α : H1 (GKS (QuadraticField k) S)
            (twoPowTorsion (QuadraticField k) S ((Ecurve ℓ).baseChange (QuadraticField k)))) =
        (z : H1 (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ))) := by
  obtain ⟨α, hα⟩ := exists_inflation_of_unramified k S ℓ hFull z hunr
  exact ⟨α, (explicitMap1_mk (GKS (QuadraticField k) S)
    (twoPowTorsion (QuadraticField k) S ((Ecurve ℓ).baseChange (QuadraticField k)))
    (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ)) (inflGroupHom k S)
    (inflCoeff k S ℓ hFull).toAddMonoidHom continuous_of_discreteTopology
    (inflCoeff_smul k S ℓ hFull) α).trans
      (congrArg (fun c : Z1 (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ)) =>
          (c : H1 (galK (sqrtK k)) (TwoPowerCoeff (Ecurve ℓ))))
        (Subtype.ext (funext fun σ => (hα σ).symm)))⟩

end Descent

end ZInQ.Manuscript.RC53Assist.CentralBridge
