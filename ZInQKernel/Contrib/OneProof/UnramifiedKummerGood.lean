import ZInQKernel.Contrib.TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Unramified
import ZInQKernel.Contrib.CloudB3RC53.UnramifiedComplex.Inflation
import ZInQKernel.Contrib.OneProof.GaloisCentralFinal

/-!
# At a good odd prime the unramified classes are exactly the Kummer classes

Let `p` be an odd prime, `E/ℚ_p` an elliptic curve with good reduction (an integral Weierstrass
model whose discriminant is a `p`-adic unit) and `m = 2ⁿ`. Write `G = G_{ℚ_p} = Gal(ℚ_pˢ/ℚ_p)`,
`I ⊆ G` the inertia subgroup and `H¹_ur(ℚ_p, E[m]) = ker (H¹(G, E[m]) → H¹(I, E[m]))` the
unramified subgroup. The result (`range_kummerMap_eq_unramifiedTorsionCohomology_padic`) is

`Im (δ : E(ℚ_p) → H¹(G, E[m])) = H¹_ur(ℚ_p, E[m])`,

stated with the unramified subgroup and the local Kummer map of the elliptic-curve Galois
cohomology library used throughout the project. The containment `⊆` is already available there
(at good reduction, inertia fixes the `m`-division points of rational points). Equality follows
from a count of both sides.

1. **The Kummer side** (`natCard_quotient_nsmul_eq_natCard_torsionBy_padic`).
   `#E(ℚ_p)/mE(ℚ_p) = #E(ℚ_p)[m]`. By Milne, *Arithmetic Duality Theorems*, I Lemma 3.3,
   `E(ℚ_p)` has a subgroup `U ≅ ℤ_p` of finite index (`MilneADT_I_3_3_printed`); since `m` is a
   unit of `ℤ_p`, multiplication by `m` is bijective on `U`. The snake lemma for multiplication
   by `m` on `0 → U → E(ℚ_p) → E(ℚ_p)/U → 0` identifies the kernel and the cokernel of `m` on
   `E(ℚ_p)` with those on the finite group `E(ℚ_p)/U`, which have the same cardinality
   (`natCard_quotient_nsmul_eq_natCard_torsionBy`). The Kummer image has `#E(ℚ_p)/mE(ℚ_p)`
   elements by injectivity of the Kummer map on `E(ℚ_p)/mE(ℚ_p)` (`natCard_range_kummerMap`).
2. **The unramified side** (`natCard_unramifiedTorsionCohomology`), for any nonarchimedean local
   field `K`, any curve with good reduction and any `m` prime to the residue characteristic:
   `#H¹_ur(K, E[m]) = #E[m]^{G_K} = #E(K)[m]`. The restriction `π : G_K → Gal(K^ur/K)` is a
   continuous surjection with kernel the inertia subgroup, and `Gal(K^ur/K) ≃ ℤ̂` with
   arithmetic Frobenius going to `1`. Inertia acts trivially on `E[m]` (good reduction, `m` a
   residue unit), so `E[m]` is a finite discrete `Gal(K^ur/K)`-module (`urTopRep`).
   Inflation–restriction in degree one (`inflOf_injective`, `range_inflOf`) identifies
   `H¹_ur` with `H¹(Gal(K^ur/K), E[m])`, and for the procyclic group `ℤ̂` and a finite module
   `M`, `H¹(ℤ̂, M) ≅ M/(Φ − 1)M` has the cardinality of `ker (Φ − 1) = M^{ℤ̂}`. Finally
   `E[m]^{G_K} = E(K)[m]`.
3. **Equality** (`range_kummerMap_eq_unramifiedTorsionCohomology_of_card`): the Kummer image is
   a subgroup of the finite group `H¹_ur` of the same cardinality.

The only literature input is Milne's Lemma 3.3 in its printed form, taken as the hypothesis
`MilneADT_I_3_3_printed p`. Step 2 is native: the structure of the inertia quotient and its
identification with `ℤ̂` are proved in the local-field library, and the cohomology of `ℤ̂` with
finite coefficients is computed natively; no Néron–Ogg–Shafarevich input and no statement on
`H¹(G/I, A(K^un))` is used.
-/

open TauCeti TauCeti.ContCohomology ValuativeRel WeierstrassCurve
open ZInQ.Contrib.CloudB3RC53.UnramifiedComplex

noncomputable section

namespace ZInQ.Contrib.GaloisPT.ShaBridge

/-! ### 1. Kernel and cokernel of multiplication by `n` -/

section Snake

/-- For an endomorphism `f` of a finite abelian group `Q`, `#(Q ⧸ f Q) = #ker f`. -/
theorem natCard_quotient_range_eq_natCard_ker {Q : Type*} [AddCommGroup Q] [Finite Q]
    (f : Q →+ Q) : Nat.card (Q ⧸ f.range) = Nat.card f.ker := by
  have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.range
  have h2 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv] at h2
  have hpos : 0 < Nat.card f.range := Nat.card_pos
  refine Nat.eq_of_mul_eq_mul_left hpos ?_
  rw [← h2, h1]
  exact mul_comm _ _

/-- **Snake lemma count.** Let `A` be an abelian group with a subgroup `U` of finite index on
which multiplication by `n` is bijective. Then `#(A ⧸ n A) = #A[n]`: the snake lemma for
multiplication by `n` on `0 → U → A → A ⧸ U → 0` identifies the kernel and the cokernel of `n`
on `A` with those on the finite group `A ⧸ U`, which have the same cardinality. -/
theorem natCard_quotient_nsmul_eq_natCard_torsionBy {A : Type*} [AddCommGroup A]
    (U : AddSubgroup A) [U.FiniteIndex] (n : ℕ) (hU : Function.Bijective (fun u : U => n • u)) :
    Nat.card (A ⧸ (nsmulAddMonoidHom (α := A) n).range) =
      Nat.card (AddSubgroup.torsionBy A n) := by
  let π : A →+ A ⧸ U := QuotientAddGroup.mk' U
  let fQ : (A ⧸ U) →+ (A ⧸ U) := nsmulAddMonoidHom n
  -- every element of `U` is `n` times an element of `U`
  have hsurj : ∀ a ∈ U, ∃ u : U, n • (u : A) = a := fun a ha => by
    obtain ⟨u, hu⟩ := hU.2 ⟨a, ha⟩
    exact ⟨u, congrArg Subtype.val hu⟩
  -- the cokernels agree
  have hcoker : Nat.card (A ⧸ (nsmulAddMonoidHom (α := A) n).range) =
      Nat.card ((A ⧸ U) ⧸ fQ.range) := by
    let g : A ⧸ (nsmulAddMonoidHom (α := A) n).range →+ (A ⧸ U) ⧸ fQ.range :=
      QuotientAddGroup.map _ _ π (by
        rintro _ ⟨a, rfl⟩
        exact ⟨π a, by simp only [fQ, nsmulAddMonoidHom_apply, map_nsmul]⟩)
    refine Nat.card_congr (Equiv.ofBijective g ⟨?_, ?_⟩)
    · rw [injective_iff_map_eq_zero]
      intro x hx
      induction x using QuotientAddGroup.induction_on with
      | H a =>
        have hx' : π a ∈ fQ.range := (QuotientAddGroup.eq_zero_iff _).1 hx
        obtain ⟨y, hy⟩ := hx'
        obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
        have hab : a - n • b ∈ U := by
          rw [← QuotientAddGroup.eq_zero_iff]
          have : (QuotientAddGroup.mk (n • b) : A ⧸ U) = QuotientAddGroup.mk a := by
            rw [QuotientAddGroup.mk_nsmul]
            exact hy
          rw [QuotientAddGroup.mk_sub, ← this, sub_self]
        obtain ⟨u, hu⟩ := hsurj _ hab
        rw [QuotientAddGroup.eq_zero_iff]
        exact ⟨b + u, by
          rw [nsmulAddMonoidHom_apply, nsmul_add, hu, add_sub_cancel]⟩
    · intro y
      induction y using QuotientAddGroup.induction_on with
      | H q =>
        obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
        exact ⟨QuotientAddGroup.mk a, rfl⟩
  -- the kernels agree
  have hker : Nat.card (AddSubgroup.torsionBy A n) = Nat.card fQ.ker := by
    let g : AddSubgroup.torsionBy A n → fQ.ker := fun t => ⟨π t, by
      rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, ← map_nsmul,
        AddSubgroup.torsionBy.nsmul_iff.1 t.2, map_zero]⟩
    refine Nat.card_congr (Equiv.ofBijective g ⟨?_, ?_⟩)
    · intro s t hst
      have h1 : π (s - t : A) = 0 := by
        rw [map_sub]
        exact sub_eq_zero.2 (congrArg Subtype.val hst)
      have hU' : (s - t : A) ∈ U := (QuotientAddGroup.eq_zero_iff _).1 h1
      have h0 : n • (⟨s - t, hU'⟩ : U) = n • (0 : U) := by
        apply Subtype.ext
        rw [AddSubgroup.coe_nsmul, nsmul_sub, AddSubgroup.torsionBy.nsmul_iff.1 s.2,
          AddSubgroup.torsionBy.nsmul_iff.1 t.2, sub_self, smul_zero, AddSubgroup.coe_zero]
      have := congrArg Subtype.val (hU.1 h0)
      exact Subtype.ext (sub_eq_zero.1 this)
    · rintro ⟨y, hy⟩
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
      have hna : n • a ∈ U := by
        rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]
        simpa only [AddMonoidHom.mem_ker, fQ, nsmulAddMonoidHom_apply] using hy
      obtain ⟨u, hu⟩ := hsurj _ hna
      refine ⟨⟨a - u, AddSubgroup.torsionBy.nsmul_iff.2 (by rw [nsmul_sub, hu, sub_self])⟩, ?_⟩
      apply Subtype.ext
      change (QuotientAddGroup.mk (a - u) : A ⧸ U) = QuotientAddGroup.mk a
      rw [QuotientAddGroup.mk_sub, (QuotientAddGroup.eq_zero_iff (u : A)).2 u.2, sub_zero]
  rw [hcoker, hker, natCard_quotient_range_eq_natCard_ker]

end Snake

/-! ### 2. Inflation–restriction in degree one, on the explicit model -/

section InflationRestriction

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
  {G : Type*} [Group G] [TopologicalSpace G]
  {M : Type*} [AddCommGroup M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [DistribMulAction Γ M] [ContinuousSMul Γ M]
  [DistribMulAction G M] [ContinuousSMul G M]
  (π : Γ →ₜ* G) (hc : ∀ (γ : Γ) (v : M), π γ • v = γ • v)

/-- **Inflation** `H¹(G, M) → H¹(Γ, M)` along `π : Γ → G`, when the `Γ`-action on `M` factors
through the `G`-action (`hc`). -/
def inflOf : H1 G M →+ H1 Γ M :=
  explicitMap1 G M Γ M π (AddMonoidHom.id M) continuous_id fun γ v => hc γ v

/-- Inflation along a surjection is injective on `H¹`: a cocycle of `G` whose pullback to `Γ` is
the coboundary of `v` is itself the coboundary of `v`. -/
theorem inflOf_injective (hπ : Function.Surjective π) : Function.Injective (inflOf π hc) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using QuotientAddGroup.induction_on with
  | H c =>
    rw [inflOf, explicitMap1_mk, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
      at hx
    obtain ⟨v, hv⟩ := AddMonoidHom.mem_range.1 hx
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    refine AddMonoidHom.mem_range.2 ⟨v, funext fun g => ?_⟩
    obtain ⟨γ, rfl⟩ := hπ g
    have h := congrFun hv γ
    rw [d0_apply] at h ⊢
    rw [hc]
    exact h

/-- **Inflation–restriction in degree one.** For a continuous surjection `π : Γ → G` with `Γ`
compact and `G` Hausdorff, and a discrete `G`-module `M` viewed as a `Γ`-module through `π`, the
image of inflation `H¹(G, M) → H¹(Γ, M)` is the kernel of restriction to `ker π`. A cocycle of
`Γ` vanishing on `ker π` (after correcting by a coboundary) is constant on the fibres of `π`, so
it descends to `G`, continuously because `π` is a closed map. -/
theorem range_inflOf [CompactSpace Γ] [T2Space G] [DiscreteTopology M]
    (hπ : Function.Surjective π) :
    (inflOf π hc).range = (explicitRes1 Γ M (π : Γ →* G).ker).ker := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    induction x using QuotientAddGroup.induction_on with
    | H f =>
      rw [AddMonoidHom.mem_ker, inflOf, explicitMap1_mk, explicitRes1_mk,
        QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
      refine AddMonoidHom.mem_range.2 ⟨0, funext fun i => ?_⟩
      rw [map_zero, Pi.zero_apply]
      change (0 : M) = f.1 (π (i : Γ))
      rw [show π (i : Γ) = 1 from i.2, map_one_of_mem_Z1 f.2]
  · intro hy
    induction y using QuotientAddGroup.induction_on with
    | H c =>
      rw [AddMonoidHom.mem_ker, explicitRes1_mk, QuotientAddGroup.eq_zero_iff,
        AddSubgroup.mem_addSubgroupOf] at hy
      obtain ⟨v, hv⟩ := AddMonoidHom.mem_range.1 hy
      obtain ⟨hcont, hcoc⟩ := mem_Z1_iff.1 c.2
      -- `c` vanishes on `ker π`
      have hI : ∀ i : Γ, π i = 1 → c.1 i = 0 := by
        intro i hi
        have h := congrFun hv ⟨i, hi⟩
        change (i • v - v : M) = c.1 i at h
        rw [← hc, hi, one_smul, sub_self] at h
        exact h.symm
      -- hence `c` is constant on the fibres of `π`
      have hwd : ∀ γ γ' : Γ, π γ = π γ' → c.1 γ = c.1 γ' := by
        intro γ γ' h
        have h1 : π (γ⁻¹ * γ') = 1 := by rw [map_mul, map_inv, h, inv_mul_cancel]
        have h2 := hcoc γ (γ⁻¹ * γ')
        rw [mul_inv_cancel_left, hI _ h1, smul_zero, zero_add] at h2
        exact h2.symm
      let f : G → M := fun g => c.1 (Classical.choose (hπ g))
      have hf : ∀ γ, f (π γ) = c.1 γ := fun γ =>
        hwd _ _ (Classical.choose_spec (hπ (π γ)))
      have hfc : Continuous f := by
        rw [continuous_iff_isClosed]
        intro C _
        have hpre : f ⁻¹' C = π '' (c.1 ⁻¹' C) := by
          ext g
          obtain ⟨γ, rfl⟩ := hπ g
          simp only [Set.mem_preimage, Set.mem_image, hf]
          constructor
          · intro h
            exact ⟨γ, h, rfl⟩
          · rintro ⟨γ', h, hγ'⟩
            rw [← hwd _ _ hγ']
            exact h
        rw [hpre]
        exact ((isClosed_discrete C).preimage hcont).isCompact.image (map_continuous π)
          |>.isClosed
      have hfZ : f ∈ Z1 G M := by
        rw [mem_Z1_iff]
        refine ⟨hfc, fun g h => ?_⟩
        obtain ⟨γ, rfl⟩ := hπ g
        obtain ⟨η, rfl⟩ := hπ h
        rw [← map_mul, hf, hf, hf, hcoc, hc]
      refine ⟨QuotientAddGroup.mk ⟨f, hfZ⟩, ?_⟩
      rw [inflOf, explicitMap1_mk]
      congr 1
      apply Subtype.ext
      funext γ
      exact hf γ

end InflationRestriction

/-! ### 3. `H¹` of a finite discrete module over `ℤ̂` -/

section ZHat

attribute [local instance] TopRep.distribMulAction

/-- For `G ≃ ℤ̂` and a finite discrete `G`-module `M`, `#H¹(G, M) = #M^G`: by evaluation at the
Frobenius, `H¹(G, M) ≅ M ⧸ (Φ − 1) M`, which has the cardinality of `ker (Φ − 1) = M^G`. -/
theorem natCard_H1_eq_natCard_invariants {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (e : G ≃ₜ* TauCeti.zHat.{0}) {k : Type} [Ring k] [TopologicalSpace k]
    (X : TopRep.{0} k G) [ContinuousSMul G X.V] [DiscreteTopology X.V] [Finite X.V] :
    Nat.card (H1 G X.V) = Nat.card X.ρ.invariants := by
  rw [Nat.card_congr (h1CoinvEquiv e X).toEquiv, card_quot_range_eq_card_ker,
    ker_frob_sub_one]

end ZHat

/-! ### 4. The unramified quotient of a local Galois group acting on `E[m]` -/

section Local

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The Galois group `Gal(K^ur/K)` of the maximal unramified extension inside `Kˢ`. -/
abbrev GalUr : Type := Gal(maximalUnramifiedExtension K (SeparableClosure K)/K)

/-- Restriction `G_K = Gal(Kˢ/K) → Gal(K^ur/K)`, a continuous homomorphism. -/
def toGalUr : AbsoluteGaloisGroup K →ₜ* GalUr K where
  toMonoidHom := AlgEquiv.restrictNormalHom (maximalUnramifiedExtension K (SeparableClosure K))
  continuous_toFun := InfiniteGalois.restrictNormalHom_continuous _

/-- Restriction to `K^ur` is surjective. -/
theorem toGalUr_surjective : Function.Surjective (toGalUr K) :=
  AlgEquiv.restrictNormalHom_surjective _

/-- The image in `Gal(Kˢ/K)` of the inertia subgroup, the subgroup used by the unramified
condition. -/
abbrev inertiaSep : Subgroup (AbsoluteGaloisGroup K) :=
  (inertiaSubgroup K).map (absoluteGaloisGroupRestrictEquiv K).toMonoidHom

/-- **The kernel of restriction to `K^ur` is inertia.** -/
theorem ker_toGalUr : (toGalUr K : AbsoluteGaloisGroup K →* GalUr K).ker = inertiaSep K := by
  rw [inertiaSep, map_inertiaSubgroup_absoluteGaloisGroupRestrictEquiv]
  exact IntermediateField.restrictNormalHom_ker _

variable {K} (W : WeierstrassCurve K) (m : ℕ)

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- An integral model with good reduction gives an elliptic curve over `K`. -/
theorem isElliptic_of_good [IsIntegral 𝒪[K] W] [(integralModel 𝒪[K] W).IsElliptic] :
    W.IsElliptic := by
  rw [← baseChange_integralModel_eq 𝒪[K] W]
  infer_instance

/-- **Inertia acts trivially on `E[m]`** at good reduction, for `m` prime to the residue
characteristic: an `m`-torsion point is an `m`-division point of the origin. -/
theorem smul_torsionCoeff_eq_self_of_mem_inertiaSep [IsIntegral 𝒪[K] W]
    [(integralModel 𝒪[K] W).IsElliptic] (hm : (m : 𝓀[K]) ≠ 0) {σ : AbsoluteGaloisGroup K}
    (hσ : σ ∈ inertiaSep K) (Q : W.TorsionCoeff m) : σ • Q = Q := by
  classical
  obtain ⟨τ, hτ, rfl⟩ := hσ
  apply Subtype.ext
  rw [coe_smul_torsionCoeff]
  have hQ : m • (Q : W.PointCoeff) = W.basePointCoeff 0 := by
    rw [map_zero]
    exact AddSubgroup.torsionBy.nsmul_iff.1 Q.2
  exact smul_pointCoeff_eq_self_of_mem_inertiaSubgroup hm hQ hτ

/-- The action of `G_K` on `E[m]`, as a homomorphism to continuous `ℤ`-linear endomorphisms. -/
def galRep : AbsoluteGaloisGroup K →* (W.TorsionCoeff m →L[ℤ] W.TorsionCoeff m) where
  toFun σ := ⟨{ toFun := fun Q => σ • Q
                map_add' := smul_add σ
                map_smul' := fun z Q => smul_comm σ z Q },
    continuous_of_discreteTopology⟩
  map_one' := ContinuousLinearMap.ext fun Q => one_smul (AbsoluteGaloisGroup K) Q
  map_mul' σ τ := ContinuousLinearMap.ext fun Q => mul_smul σ τ Q

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem galRep_apply (σ : AbsoluteGaloisGroup K) (Q : W.TorsionCoeff m) :
    galRep W m σ Q = σ • Q :=
  rfl

/-- At good reduction, the kernel of restriction to `K^ur` acts trivially on `E[m]`. -/
theorem ker_toGalUr_le [IsIntegral 𝒪[K] W] [(integralModel 𝒪[K] W).IsElliptic]
    (hm : (m : 𝓀[K]) ≠ 0) :
    (toGalUr K : AbsoluteGaloisGroup K →* GalUr K).ker ≤ (galRep W m).ker := by
  intro σ hσ
  rw [ker_toGalUr] at hσ
  rw [MonoidHom.mem_ker]
  refine ContinuousLinearMap.ext fun Q => ?_
  exact (galRep_apply W m σ Q).trans (smul_torsionCoeff_eq_self_of_mem_inertiaSep W m hm hσ Q)

/-- **`E[m]` as a representation of `Gal(K^ur/K)`**, at good reduction and for `m` prime to the
residue characteristic: the action of `G_K` factors through `G_K ⧸ I ≅ Gal(K^ur/K)`. -/
def urRep [IsIntegral 𝒪[K] W] [(integralModel 𝒪[K] W).IsElliptic] (hm : (m : 𝓀[K]) ≠ 0) :
    ContRepresentation ℤ (GalUr K) (W.TorsionCoeff m) :=
  .ofMonoidHom ((QuotientGroup.lift _ (galRep W m) (ker_toGalUr_le W m hm)).comp
    (QuotientGroup.quotientKerEquivOfSurjective _ (toGalUr_surjective K)).symm.toMonoidHom)

theorem urRep_toGalUr [IsIntegral 𝒪[K] W] [(integralModel 𝒪[K] W).IsElliptic]
    (hm : (m : 𝓀[K]) ≠ 0) (σ : AbsoluteGaloisGroup K) (Q : W.TorsionCoeff m) :
    urRep W m hm (toGalUr K σ) Q = σ • Q := by
  have h : (QuotientGroup.quotientKerEquivOfSurjective _ (toGalUr_surjective K)).symm
      (toGalUr K σ) = (σ : AbsoluteGaloisGroup K ⧸
        (toGalUr K : AbsoluteGaloisGroup K →* GalUr K).ker) := by
    rw [MulEquiv.symm_apply_eq]
    rfl
  change (QuotientGroup.lift _ (galRep W m) (ker_toGalUr_le W m hm))
    ((QuotientGroup.quotientKerEquivOfSurjective _ (toGalUr_surjective K)).symm
      (toGalUr K σ)) Q = _
  rw [h, QuotientGroup.lift_mk]
  rfl

/-- The discrete module `E[m]` as a topological representation of `Gal(K^ur/K)` over `ℤ`. -/
abbrev urTopRep [IsIntegral 𝒪[K] W] [(integralModel 𝒪[K] W).IsElliptic]
    (hm : (m : 𝓀[K]) ≠ 0) : TopRep.{0} ℤ (GalUr K) :=
  haveI : ContinuousSMul ℤ (W.TorsionCoeff m) := ⟨continuous_of_discreteTopology⟩
  TopRep.of (urRep W m hm)

/-- The action of `Gal(K^ur/K)` on `E[m]`, read off from `urTopRep`. -/
abbrev urAction [IsIntegral 𝒪[K] W] [(integralModel 𝒪[K] W).IsElliptic]
    (hm : (m : 𝓀[K]) ≠ 0) : DistribMulAction (GalUr K) (W.TorsionCoeff m) :=
  TopRep.distribMulAction (urTopRep W m hm)

/-- The `G_K`-action on `E[m]` factors through `Gal(K^ur/K)`. -/
theorem urAction_smul [IsIntegral 𝒪[K] W] [(integralModel 𝒪[K] W).IsElliptic]
    (hm : (m : 𝓀[K]) ≠ 0) (σ : AbsoluteGaloisGroup K) (Q : W.TorsionCoeff m) :
    letI := urAction W m hm
    toGalUr K σ • Q = σ • Q :=
  urRep_toGalUr W m hm σ Q

/-- The action of `Gal(K^ur/K)` on the discrete module `E[m]` is continuous: the stabilizer of
a point is the image of its (open) stabilizer in `G_K`, whose complement is the image of a
compact set, hence closed. -/
theorem continuousSMul_urAction [IsIntegral 𝒪[K] W] [(integralModel 𝒪[K] W).IsElliptic]
    (hm : (m : 𝓀[K]) ≠ 0) :
    letI := urAction W m hm
    ContinuousSMul (GalUr K) (W.TorsionCoeff m) := by
  let := urAction W m hm
  rw [continuousSMul_iff_stabilizer_isOpen]
  intro v
  set S : Set (GalUr K) := (MulAction.stabilizer (GalUr K) v : Set (GalUr K))
  have hU : IsOpen ((toGalUr K) ⁻¹' S) := by
    have h := continuousSMul_iff_stabilizer_isOpen.1
      (inferInstance : ContinuousSMul (AbsoluteGaloisGroup K) (W.TorsionCoeff m)) v
    convert h using 1
    ext σ
    simp only [S, Set.mem_preimage, SetLike.mem_coe, MulAction.mem_stabilizer_iff]
    rw [urAction_smul W m hm σ v]
  rw [← isClosed_compl_iff, ← Set.image_preimage_eq Sᶜ (toGalUr_surjective K),
    Set.preimage_compl]
  exact (hU.isClosed_compl.isCompact.image (toGalUr K).continuous).isClosed

open scoped Classical in
/-- **The invariants of `E[m]` under `Gal(K^ur/K)` are `E(K)[m]`.** -/
theorem natCard_invariants_urTopRep [IsIntegral 𝒪[K] W] [(integralModel 𝒪[K] W).IsElliptic]
    (hm : (m : 𝓀[K]) ≠ 0) :
    Nat.card (urTopRep W m hm).ρ.invariants =
      Nat.card (AddSubgroup.torsionBy W.toAffine.Point m) := by
  have hinv : ∀ v : W.TorsionCoeff m, v ∈ (urTopRep W m hm).ρ.invariants ↔
      ∀ σ : AbsoluteGaloisGroup K, σ • v = v := by
    intro v
    change (∀ g : GalUr K, urRep W m hm g v = v) ↔ _
    constructor
    · intro h σ
      rw [← urRep_toGalUr W m hm σ v]
      exact h (toGalUr K σ)
    · intro h g
      obtain ⟨σ, rfl⟩ := toGalUr_surjective K g
      rw [urRep_toGalUr W m hm σ v]
      exact h σ
  let g : AddSubgroup.torsionBy W.toAffine.Point m → (urTopRep W m hm).ρ.invariants :=
    fun T => ⟨W.baseTorsionCoeff m T, (hinv _).2 fun σ => W.smul_baseTorsionCoeff σ T⟩
  refine (Nat.card_congr (Equiv.ofBijective g ⟨?_, ?_⟩)).symm
  · intro s t hst
    exact W.baseTorsionCoeff_injective m (congrArg Subtype.val hst)
  · rintro ⟨v, hv⟩
    obtain ⟨T, hT⟩ := W.exists_baseTorsionCoeff_eq_of_forall_smul_eq ((hinv v).1 hv)
    exact ⟨T, Subtype.ext hT⟩

open scoped Classical in
/-- **`#H¹_ur(K, E[m]) = #E(K)[m]`** at good reduction, for `m` prime to the residue
characteristic. Inflation from `Gal(K^ur/K) ≃ ℤ̂` identifies the unramified classes with
`H¹(ℤ̂, E[m])` (inflation–restriction; inertia acts trivially on `E[m]`), whose cardinality is
that of `E[m]^{G_K} = E(K)[m]`. -/
theorem natCard_unramifiedTorsionCohomology [IsIntegral 𝒪[K] W]
    [(integralModel 𝒪[K] W).IsElliptic] (hm : (m : 𝓀[K]) ≠ 0) :
    Nat.card (W.unramifiedTorsionCohomology m) =
      Nat.card (AddSubgroup.torsionBy W.toAffine.Point m) := by
  have := isElliptic_of_good W
  have : NeZero m := ⟨fun h => hm (by rw [h, Nat.cast_zero])⟩
  let := urAction W m hm
  have := continuousSMul_urAction W m hm
  have hc : ∀ (σ : AbsoluteGaloisGroup K) (v : W.TorsionCoeff m), toGalUr K σ • v = σ • v :=
    urAction_smul W m hm
  have hrange := range_inflOf (M := W.TorsionCoeff m) (toGalUr K) hc (toGalUr_surjective K)
  rw [ker_toGalUr] at hrange
  have hU : W.unramifiedTorsionCohomology m = (inflOf (toGalUr K) hc).range := hrange.symm
  have hH1 : Nat.card (H1 (GalUr K) (W.TorsionCoeff m)) =
      Nat.card (urTopRep W m hm).ρ.invariants :=
    natCard_H1_eq_natCard_invariants (maximalUnramifiedGaloisGroupEquivZHat K (SeparableClosure K))
      (urTopRep W m hm)
  rw [hU, Nat.card_congr (AddMonoidHom.ofInjective
      (inflOf_injective (toGalUr K) hc (toGalUr_surjective K))).toEquiv.symm,
    hH1, natCard_invariants_urTopRep]

/-! ### 5. The Kummer image -/

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
open scoped Classical in
/-- The Kummer image has `#E(K)/mE(K)` elements: the Kummer map is injective on `E(K)/mE(K)`. -/
theorem natCard_range_kummerMap [W.IsElliptic] (hm : IsUnit (m : K)) :
    Nat.card (W.kummerMap m hm).range =
      Nat.card (W.toAffine.Point ⧸ (nsmulAddMonoidHom (α := W.toAffine.Point) m).range) := by
  have hr : (W.kummerMap m hm).range = (W.kummerClassMap m hm).range := by
    ext c
    constructor
    · rintro ⟨P, rfl⟩
      exact ⟨QuotientAddGroup.mk P, rfl⟩
    · rintro ⟨q, rfl⟩
      induction q using QuotientAddGroup.induction_on with
      | H P => exact ⟨P, rfl⟩
  rw [hr]
  exact (Nat.card_congr
    (AddMonoidHom.ofInjective (W.kummerClassMap_injective m hm)).toEquiv).symm

open scoped Classical in
/-- **Equality from the count.** At good reduction, for `m` prime to the residue characteristic,
if `#E(K)/mE(K) = #E(K)[m]` then the Kummer image is the whole unramified subgroup: it is
contained in it, and both are finite of the same cardinality. -/
theorem range_kummerMap_eq_unramifiedTorsionCohomology_of_card [IsIntegral 𝒪[K] W]
    [(integralModel 𝒪[K] W).IsElliptic] (hmres : (m : 𝓀[K]) ≠ 0)
    (hcard : Nat.card (W.toAffine.Point ⧸ (nsmulAddMonoidHom (α := W.toAffine.Point) m).range) =
      Nat.card (AddSubgroup.torsionBy W.toAffine.Point m)) :
    haveI := isElliptic_of_good W
    (W.kummerMap m (by
      have hm := (IsLocalRing.residue_ne_zero_iff_isUnit (m : 𝒪[K])).mp
        (by simpa using hmres)
      simpa using hm.map (algebraMap 𝒪[K] K))).range = W.unramifiedTorsionCohomology m := by
  have := isElliptic_of_good W
  have : NeZero m := ⟨fun h => hmres (by rw [h, Nat.cast_zero])⟩
  have hle := W.range_kummerMap_le_unramifiedTorsionCohomology m hmres
  have hU := natCard_unramifiedTorsionCohomology W m hmres
  have hfinT : Finite (AddSubgroup.torsionBy W.toAffine.Point m) :=
    Finite.of_injective _ (W.baseTorsionCoeff_injective m)
  have : Finite (W.unramifiedTorsionCohomology m) :=
    Nat.finite_of_card_ne_zero (by rw [hU]; exact Nat.card_pos.ne')
  refine AddSubgroup.eq_of_le_of_card_ge hle ?_
  rw [hU, natCard_range_kummerMap, hcard]

end Local

/-! ### 6. The good odd primes -/

section Padic

variable (p : ℕ) [Fact p.Prime]

/-- A natural number prime to `p` is nonzero in the residue field of `ℚ_p`: it is a unit of the
valuation ring, its inverse having valuation `1`. -/
theorem natCast_residue_ne_zero_padic {k : ℕ} (hk : p.Coprime k) : (k : 𝓀[ℚ_[p]]) ≠ 0 := by
  have hk0 : (k : ℚ_[p]) ≠ 0 := by
    rw [Nat.cast_ne_zero]
    rintro rfl
    exact (Nat.Prime.one_lt Fact.out).ne' (by simpa using hk)
  have hmem : ((k : ℚ_[p]))⁻¹ ∈ 𝒪[ℚ_[p]] := by
    rw [Valuation.mem_integer_iff, ← Valuation.vle_one_iff]
    change Padic.mulValuation _ ≤ Padic.mulValuation 1
    have hv : padicValNat p k = 0 :=
      padicValNat.eq_zero_of_not_dvd ((Nat.Prime.coprime_iff_not_dvd Fact.out).1 hk)
    simp [Padic.mulValuation, Padic.valuation_natCast, hv, hk0]
  have h : IsUnit (k : 𝒪[ℚ_[p]]) :=
    IsUnit.of_mul_eq_one ⟨_, hmem⟩ (Subtype.ext (by simp [mul_inv_cancel₀ hk0]))
  simpa using (IsLocalRing.residue_ne_zero_iff_isUnit _).2 h

/-- For an odd prime `p`, `2ⁿ` is prime to `p`. -/
theorem coprime_two_pow (hp : p ≠ 2) (n : ℕ) : p.Coprime (2 ^ n) :=
  Nat.Coprime.pow_right n ((Nat.coprime_primes Fact.out Nat.prime_two).mpr hp)

/-- If `U ≅ ℤ_p^d` and `k` is prime to `p`, multiplication by `k` is bijective on `U`, since `k`
is a unit of `ℤ_p`. -/
theorem bijective_nsmul_of_padicInt {k : ℕ} (hk : p.Coprime k) {A : Type*} [AddCommGroup A]
    (U : AddSubgroup A) (d : ℕ) (e : U ≃+ (Fin d → ℤ_[p])) :
    Function.Bijective (fun u : U => k • u) := by
  have hu : IsUnit ((k : ℕ) : ℤ_[p]) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr hk)
  have hb : Function.Bijective (fun x : Fin d → ℤ_[p] => k • x) := by
    have h := MulAction.bijective (β := Fin d → ℤ_[p]) hu.unit
    convert h using 1
    funext x
    rw [Units.smul_def, IsUnit.unit_spec, Nat.cast_smul_eq_nsmul]
  have hfun : (fun u : U => k • u) = e.symm ∘ (fun x : Fin d → ℤ_[p] => k • x) ∘ e :=
    funext fun u => by simp only [Function.comp_apply, ← map_nsmul, AddEquiv.symm_apply_apply]
  rw [hfun]
  exact e.symm.bijective.comp (hb.comp e.bijective)

open scoped Classical in
/-- **Step 1: `#E(ℚ_p)/2ⁿE(ℚ_p) = #E(ℚ_p)[2ⁿ]`** for an elliptic curve over `ℚ_p`, `p` odd, from
Milne's Lemma 3.3 (a finite-index subgroup `U ≅ ℤ_p`, on which `2ⁿ` is bijective) and the snake
lemma count. -/
theorem natCard_quotient_nsmul_eq_natCard_torsionBy_padic (hp : p ≠ 2)
    (hpr : MilneADT_I_3_3_printed p) (W : WeierstrassCurve ℚ_[p]) [W.IsElliptic] (n : ℕ) :
    Nat.card (W.toAffine.Point ⧸ (nsmulAddMonoidHom (α := W.toAffine.Point) (2 ^ n)).range) =
      Nat.card (AddSubgroup.torsionBy W.toAffine.Point (2 ^ n : ℕ)) := by
  obtain ⟨U, hU, ⟨e⟩⟩ := hpr W inferInstance
  exact natCard_quotient_nsmul_eq_natCard_torsionBy U (2 ^ n)
    (bijective_nsmul_of_padicInt p (coprime_two_pow p hp n) U 1 e)

open scoped Classical in
/-- **At a prime of good reduction prime to `2`, the unramified classes are exactly the Kummer
classes.** For an odd prime `p`, an elliptic curve `E/ℚ_p` with good reduction (an integral
model whose discriminant is a unit of the valuation ring) and `m = 2ⁿ`, the image of the local
Kummer map `E(ℚ_p) → H¹(G_{ℚ_p}, E[m])` is the unramified subgroup, the kernel of restriction to
inertia. The literature input is Milne, *Arithmetic Duality Theorems*, I Lemma 3.3, in its
printed form `MilneADT_I_3_3_printed p`. -/
theorem range_kummerMap_eq_unramifiedTorsionCohomology_padic (hp : p ≠ 2)
    (hpr : MilneADT_I_3_3_printed p) (W : WeierstrassCurve ℚ_[p]) [IsIntegral 𝒪[ℚ_[p]] W]
    [(integralModel 𝒪[ℚ_[p]] W).IsElliptic] (n : ℕ) :
    haveI := isElliptic_of_good W
    (W.kummerMap (2 ^ n) (Ne.isUnit (Nat.cast_ne_zero.2 (pow_ne_zero n two_ne_zero)))).range =
      W.unramifiedTorsionCohomology (2 ^ n) := by
  have := isElliptic_of_good W
  exact range_kummerMap_eq_unramifiedTorsionCohomology_of_card W (2 ^ n)
    (natCast_residue_ne_zero_padic p (coprime_two_pow p hp n))
    (natCard_quotient_nsmul_eq_natCard_torsionBy_padic p hp hpr W n)

end Padic

end ZInQ.Contrib.GaloisPT.ShaBridge
