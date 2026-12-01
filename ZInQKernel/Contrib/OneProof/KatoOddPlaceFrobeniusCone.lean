import ZInQKernel.Contrib.OneProof.HochschildSerreFrobeniusCone
import ZInQKernel.Contrib.OneProof.KatoOddPlaceInertiaCohomology
import ZInQKernel.Contrib.OneProof.KatoEtaleOddPlaceClosedFiber

/-! # The K16 local cone at a deleted odd place has the shape `[W →(F-1) W]`

Let `v` be a deleted odd place (`v : oddClosedSupport K M`), `R = O_v` the local ring,
`κ = ResidueField R` (a finite field), `Ω` a separable closure of `κ`, `R'` the strict
henselization, `Ω'` a separable closure of `Frac R'`, `D ⊆ Gal(Ω'/Frac R)` the decomposition
group of the integral closure `O_{Ω'}` and `I ⊆ D` its inertia subgroup (Mathlib's
`decompositionSubgroup` and `inertiaSubgroup`).

* `HasDivisibleCyclicQuotients.of_continuousMulEquiv`: the procyclic hypothesis transports along
  an isomorphism of topological groups.
* `katoOddPlace_residueField_finite`: `κ ≅ 𝓞_K/v` is finite.
* `katoOddPlaceFrob : D ⧸ I`, the Frobenius transported along
  `katoOddPlaceQuotientInertiaEquiv : D ⧸ I ≃ₜ* Gal(Ω/κ)`, and
  `katoOddPlaceFrob_hasDivisibleCyclicQuotients`.
* For a discrete `D`-module `M` killed by `2 ^ k` (no further hypotheses), with
  `W = H¹(I, M)` (`subgroupCoh I 1 M`), the Hochschild–Serre hypothesis `hI` being discharged by
  `katoOddPlace_hI_of_two_pow`:
  - `katoOddPlaceH2FrobCokerIso : H²(D, M) ≅ coker(F - 1 : W → W)`;
  - `katoOddPlaceConeH1FrobIso : H¹(Cone(infl)) ≅ ker(F - 1 : W → W)`;
  - `katoOddPlaceConeH2FrobIso : H²(Cone(infl)) ≅ coker(F - 1 : W → W)`;
  - `katoOddPlaceCone_homology_isZero : H^q(Cone(infl)) = 0` for `q ≠ 1, 2`;
  - `katoOddPlaceCone_H2_frob_compat` (compatibility with `H2LocalInflationIso`);
  - `katoOddPlace_localCone`, the conjunction of the three shape statements.
* `katoOddPlace_localCone_of_twoPrimary`: the same for a `2`-primary `M` (each element killed
  by some `2 ^ k`), assuming that `W` is torsion.
* `katoOddPlaceW_forgetIso`: the underlying group of `W` is `H¹(I, M|_I)`.

Here `Cone(infl)` is the cone of the chosen Hochschild–Serre inflation chain map
(`hsInflationChainMap`, edition 1), fixed up to the recorded isomorphisms.
-/

open CategoryTheory Limits NumberField IsLocalRing DerivedCategory
  ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre ZInQ.Contrib.TwoAdicCohomology

noncomputable section

universe w u

namespace ZInQ.Contrib.ProcyclicCohomology

/-- **Transport of the procyclic hypothesis** along an isomorphism of topological groups. -/
theorem HasDivisibleCyclicQuotients.of_continuousMulEquiv {G H : Type*} [Group G]
    [TopologicalSpace G] [Group H] [TopologicalSpace H] (e : G ≃ₜ* H) {F : H}
    (hF : HasDivisibleCyclicQuotients F) : HasDivisibleCyclicQuotients (e.symm F) := by
  intro U hU m hm
  have hU' : IsOpen ((U.map e.toMulEquiv.toMonoidHom : Subgroup H) : Set H) := by
    rw [Subgroup.coe_map]
    exact e.toHomeomorph.isOpenMap _ hU
  obtain ⟨V, hVn, hVo, hVU, ⟨N, hN, hFN⟩, hdiv, hcos⟩ := hF _ hU' m hm
  refine ⟨V.comap e.toMulEquiv.toMonoidHom, hVn.comap _, hVo.preimage e.continuous, ?_,
    ⟨N, hN, ?_⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := Subgroup.mem_map.1 (hVU hx)
    have hyx : y = x := e.injective hxy
    rw [← hyx]
    exact hy
  · change e ((e.symm F) ^ N) ∈ V
    rw [map_pow, e.apply_symm_apply]
    exact hFN
  · intro k hk
    apply hdiv
    have hk' : e ((e.symm F) ^ k) ∈ V := hk
    rwa [map_pow, e.apply_symm_apply] at hk'
  · intro σ
    obtain ⟨k, hk⟩ := hcos (e σ)
    refine ⟨k, ?_⟩
    change e (((e.symm F) ^ k)⁻¹ * σ) ∈ V
    rw [map_mul, map_inv, map_pow, e.apply_symm_apply]
    exact hk

lemma nsmul_id_eq_zero_of_forall {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (X : DiscMod G) (n : ℕ) (h : ∀ x : X.obj.V, n • x = 0) :
    n • 𝟙 X = 0 := by
  apply DiscMod.hom_ext
  intro x
  rw [discMod_nsmul_apply]
  exact h x

end ZInQ.Contrib.ProcyclicCohomology

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.ProcyclicCohomology

variable (K : Type u) [Field K] [NumberField K] {M : ℕ} [NeZero M]
variable (v : oddClosedSupport K M)

omit [NeZero M] in
/-- **The residue field at a deleted odd place is finite** (`κ ≅ 𝓞_K/v`). -/
instance katoOddPlace_residueField_finite : Finite (ResidueField (katoOddPlaceLocalRing K v)) := by
  have hne : v.1.asIdeal ≠ ⊥ :=
    Ring.ne_bot_of_isMaximal_of_not_isField inferInstance (RingOfIntegers.not_isField K)
  have hfin : Finite (𝓞 K ⧸ v.1.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ hne
  exact Finite.of_equiv _ (katoOddPlaceQuotientEquiv K v).toEquiv

variable (Ω : Type u) [Field Ω] [Algebra (katoOddPlaceLocalRing K v) Ω]
  [Algebra (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) Ω]

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra

variable (Ω' : Type u) [Field Ω'] [Algebra (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (FractionRing (katoOddPlaceLocalRing K v)) Ω']
  [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (katoOddPlaceStrict K v Ω) Ω']
  [IsScalarTower (katoOddPlaceStrict K v Ω) (FractionRing (katoOddPlaceStrict K v Ω)) Ω']

variable [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsSepClosure (FractionRing (katoOddPlaceStrict K v Ω)) Ω']

/-- The decomposition group `D_v ⊆ Gal(Ω'/Frac O_v)`. -/
abbrev katoOddPlaceD : Subgroup Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v)) :=
  (StrictHenselizationGalois.integralClosureValuationSubring (katoOddPlaceLocalRing K v) Ω
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω').decompositionSubgroup
      (FractionRing (katoOddPlaceLocalRing K v))

/-- The inertia group `I_v ⊆ D_v`. -/
abbrev katoOddPlaceI : Subgroup (katoOddPlaceD K v Ω Ω') :=
  (StrictHenselizationGalois.integralClosureValuationSubring (katoOddPlaceLocalRing K v) Ω
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω').inertiaSubgroup
      (FractionRing (katoOddPlaceLocalRing K v))

/-- **The Frobenius of `D_v ⧸ I_v`**, transported from `Gal(Ω/κ)`. -/
def katoOddPlaceFrob : katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω' :=
  (katoOddPlaceQuotientInertiaEquiv K v Ω Ω').symm
    (ZInQ.Contrib.FiniteFieldGalois.frobenius (ResidueField (katoOddPlaceLocalRing K v)) Ω)

theorem katoOddPlaceFrob_hasDivisibleCyclicQuotients :
    HasDivisibleCyclicQuotients (katoOddPlaceFrob K v Ω Ω') := by
  have hsep : Algebra.IsSeparable (ResidueField (katoOddPlaceLocalRing K v)) Ω :=
    IsSepClosure.separable
  have hcl : IsSepClosed Ω := IsSepClosure.sep_closed (ResidueField (katoOddPlaceLocalRing K v))
  exact HasDivisibleCyclicQuotients.of_continuousMulEquiv _
    (ZInQ.Contrib.FiniteFieldGalois.frobenius_hasDivisibleCyclicQuotients
      (ResidueField (katoOddPlaceLocalRing K v)) Ω)

variable [HasDerivedCategory.{w} AddCommGrpCat.{u}]

section TwoPow

variable (N : DiscMod (katoOddPlaceD K v Ω Ω')) (k : ℕ) (hN : ∀ x : N.obj.V, 2 ^ k • x = 0)

omit [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω'] [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [HasDerivedCategory.{w} AddCommGrpCat.{u}] in
include hN in
lemma katoOddPlace_W_torsion : IsTorsionDisc (subgroupCoh (katoOddPlaceI K v Ω Ω') 1 N) :=
  isTorsionDisc_subgroupCoh_of_nsmul _ N 1 (2 ^ k) (by positivity)
    (nsmul_id_eq_zero_of_forall N _ hN)

omit [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω'] [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [HasDerivedCategory.{w} AddCommGrpCat.{u}] in
include hN in
lemma katoOddPlace_invariants_torsion :
    IsTorsionDisc ((invariantsFunctor (katoOddPlaceI K v Ω Ω')).obj N) :=
  isTorsionDisc_invariants_of_nsmul _ N (2 ^ k) (by positivity)
    (nsmul_id_eq_zero_of_forall N _ hN)

/-- **`H²(D_v, M) ≅ coker(F - 1 : W → W)`** for `M` killed by `2 ^ k`, `W = H¹(I_v, M)`. -/
def katoOddPlaceH2FrobCokerIso :
    groupCoh (katoOddPlaceD K v Ω Ω') 2 N ≅
      cokernel ((frobSub _ (katoOddPlaceFrob K v Ω Ω')).app
        (subgroupCoh (katoOddPlaceI K v Ω Ω') 1 N)) :=
  h2FrobCokerIso _ N (katoOddPlaceFrob_hasDivisibleCyclicQuotients K v Ω Ω')
    (katoOddPlace_hI_of_two_pow K v Ω Ω' N k hN) (katoOddPlace_invariants_torsion K v Ω Ω' N k hN)
    (katoOddPlace_W_torsion K v Ω Ω' N k hN)

/-- **`H¹(Cone(infl)) ≅ ker(F - 1 : W → W)`** at the odd place, `M` killed by `2 ^ k`. -/
def katoOddPlaceConeH1FrobIso :
    (homologyFunctor AddCommGrpCat.{u} 1).obj
        (localInflationTriangle (hsInflationChainMap (katoOddPlaceI K v Ω Ω') N)).obj₃ ≅
      kernel ((frobSub _ (katoOddPlaceFrob K v Ω Ω')).app
        (subgroupCoh (katoOddPlaceI K v Ω Ω') 1 N)) :=
  hsConeH1FrobIso _ N (katoOddPlaceFrob_hasDivisibleCyclicQuotients K v Ω Ω')
    (katoOddPlace_hI_of_two_pow K v Ω Ω' N k hN) (katoOddPlace_W_torsion K v Ω Ω' N k hN)

/-- **`H²(Cone(infl)) ≅ coker(F - 1 : W → W)`** at the odd place, `M` killed by `2 ^ k`. -/
def katoOddPlaceConeH2FrobIso :
    (homologyFunctor AddCommGrpCat.{u} 2).obj
        (localInflationTriangle (hsInflationChainMap (katoOddPlaceI K v Ω Ω') N)).obj₃ ≅
      cokernel ((frobSub _ (katoOddPlaceFrob K v Ω Ω')).app
        (subgroupCoh (katoOddPlaceI K v Ω Ω') 1 N)) :=
  hsConeH2FrobIso _ N (katoOddPlaceFrob_hasDivisibleCyclicQuotients K v Ω Ω')
    (katoOddPlace_hI_of_two_pow K v Ω Ω' N k hN) (katoOddPlace_W_torsion K v Ω Ω' N k hN)

include hN in
/-- **The cone at the odd place is concentrated in degrees `1, 2`.** -/
theorem katoOddPlaceCone_homology_isZero (q : ℤ) (hq : q ≠ 1 ∧ q ≠ 2) :
    IsZero ((homologyFunctor AddCommGrpCat.{u} q).obj
      (localInflationTriangle (hsInflationChainMap (katoOddPlaceI K v Ω Ω') N)).obj₃) :=
  hsCone_homology_isZero _ N (katoOddPlaceFrob_hasDivisibleCyclicQuotients K v Ω Ω')
    (katoOddPlace_hI_of_two_pow K v Ω Ω' N k hN) (katoOddPlace_W_torsion K v Ω Ω' N k hN) q hq

/-- **Compatibility with the integration interface** at the odd place. -/
theorem katoOddPlaceCone_H2_frob_compat :
    (H2LocalInflationIso (hsInflationChainMap (katoOddPlaceI K v Ω Ω') N)
        (hsInflationSource_H2_isZero' _ N (katoOddPlaceFrob_hasDivisibleCyclicQuotients K v Ω Ω')
          (katoOddPlace_invariants_torsion K v Ω Ω' N k hN))
        (hsInflationSource_H3_isZero' _ N (katoOddPlaceFrob_hasDivisibleCyclicQuotients K v Ω Ω')
          (katoOddPlace_invariants_torsion K v Ω Ω' N k hN))).hom ≫
        (katoOddPlaceConeH2FrobIso K v Ω Ω' N k hN).hom =
      (hsInflationTargetIso _ N 2).hom ≫ (katoOddPlaceH2FrobCokerIso K v Ω Ω' N k hN).hom :=
  hsCone_H2_frob_compat _ N (katoOddPlaceFrob_hasDivisibleCyclicQuotients K v Ω Ω')
    (katoOddPlace_hI_of_two_pow K v Ω Ω' N k hN) (katoOddPlace_W_torsion K v Ω Ω' N k hN)
    (katoOddPlace_invariants_torsion K v Ω Ω' N k hN)

include hN in
/-- **The K16 local cone at a deleted odd place** (`M` killed by `2 ^ k`, no other
hypotheses): `H²(D_v, M) ≅ coker(F - 1 | W)`, `H¹(Cone) ≅ ker(F - 1 | W)`,
`H²(Cone) ≅ coker(F - 1 | W)` and `H^q(Cone) = 0` for `q ≠ 1, 2`, with `W = H¹(I_v, M)`. -/
theorem katoOddPlace_localCone :
    Nonempty (groupCoh (katoOddPlaceD K v Ω Ω') 2 N ≅
      cokernel ((frobSub _ (katoOddPlaceFrob K v Ω Ω')).app
        (subgroupCoh (katoOddPlaceI K v Ω Ω') 1 N))) ∧
    Nonempty ((homologyFunctor AddCommGrpCat.{u} 1).obj
        (localInflationTriangle (hsInflationChainMap (katoOddPlaceI K v Ω Ω') N)).obj₃ ≅
      kernel ((frobSub _ (katoOddPlaceFrob K v Ω Ω')).app
        (subgroupCoh (katoOddPlaceI K v Ω Ω') 1 N))) ∧
    Nonempty ((homologyFunctor AddCommGrpCat.{u} 2).obj
        (localInflationTriangle (hsInflationChainMap (katoOddPlaceI K v Ω Ω') N)).obj₃ ≅
      cokernel ((frobSub _ (katoOddPlaceFrob K v Ω Ω')).app
        (subgroupCoh (katoOddPlaceI K v Ω Ω') 1 N))) ∧
    ∀ q : ℤ, q ≠ 1 ∧ q ≠ 2 → IsZero ((homologyFunctor AddCommGrpCat.{u} q).obj
      (localInflationTriangle (hsInflationChainMap (katoOddPlaceI K v Ω Ω') N)).obj₃) :=
  ⟨⟨katoOddPlaceH2FrobCokerIso K v Ω Ω' N k hN⟩, ⟨katoOddPlaceConeH1FrobIso K v Ω Ω' N k hN⟩,
    ⟨katoOddPlaceConeH2FrobIso K v Ω Ω' N k hN⟩,
    fun q hq => katoOddPlaceCone_homology_isZero K v Ω Ω' N k hN q hq⟩

end TwoPow

section TwoPrimary

variable (N : DiscMod (katoOddPlaceD K v Ω Ω')) (hN : IsTwoPrimaryDisc N)

omit [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω'] [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [HasDerivedCategory.{w} AddCommGrpCat.{u}] in
include hN in
lemma katoOddPlace_invariants_torsion_of_twoPrimary :
    IsTorsionDisc ((invariantsFunctor (katoOddPlaceI K v Ω Ω')).obj N) := fun x => by
  obtain ⟨k, hk⟩ := hN x.1
  refine (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨2 ^ k, by positivity, ?_⟩
  exact Subtype.ext hk

include hN in
/-- **The K16 local cone at a deleted odd place for a `2`-primary `M`**, assuming
`W = H¹(I_v, M)` is torsion (automatic when `M` is killed by a fixed `2 ^ k`,
`katoOddPlace_localCone`). -/
theorem katoOddPlace_localCone_of_twoPrimary
    (hW : IsTorsionDisc (subgroupCoh (katoOddPlaceI K v Ω Ω') 1 N)) :
    Nonempty (groupCoh (katoOddPlaceD K v Ω Ω') 2 N ≅
      cokernel ((frobSub _ (katoOddPlaceFrob K v Ω Ω')).app
        (subgroupCoh (katoOddPlaceI K v Ω Ω') 1 N))) ∧
    Nonempty ((homologyFunctor AddCommGrpCat.{u} 1).obj
        (localInflationTriangle (hsInflationChainMap (katoOddPlaceI K v Ω Ω') N)).obj₃ ≅
      kernel ((frobSub _ (katoOddPlaceFrob K v Ω Ω')).app
        (subgroupCoh (katoOddPlaceI K v Ω Ω') 1 N))) ∧
    Nonempty ((homologyFunctor AddCommGrpCat.{u} 2).obj
        (localInflationTriangle (hsInflationChainMap (katoOddPlaceI K v Ω Ω') N)).obj₃ ≅
      cokernel ((frobSub _ (katoOddPlaceFrob K v Ω Ω')).app
        (subgroupCoh (katoOddPlaceI K v Ω Ω') 1 N))) ∧
    ∀ q : ℤ, q ≠ 1 ∧ q ≠ 2 → IsZero ((homologyFunctor AddCommGrpCat.{u} q).obj
      (localInflationTriangle (hsInflationChainMap (katoOddPlaceI K v Ω Ω') N)).obj₃) :=
  ⟨⟨h2FrobCokerIso _ N (katoOddPlaceFrob_hasDivisibleCyclicQuotients K v Ω Ω')
      (katoOddPlace_hI K v Ω Ω' N hN)
      (katoOddPlace_invariants_torsion_of_twoPrimary K v Ω Ω' N hN) hW⟩,
    ⟨hsConeH1FrobIso _ N (katoOddPlaceFrob_hasDivisibleCyclicQuotients K v Ω Ω')
      (katoOddPlace_hI K v Ω Ω' N hN) hW⟩,
    ⟨hsConeH2FrobIso _ N (katoOddPlaceFrob_hasDivisibleCyclicQuotients K v Ω Ω')
      (katoOddPlace_hI K v Ω Ω' N hN) hW⟩,
    fun q hq => hsCone_homology_isZero _ N (katoOddPlaceFrob_hasDivisibleCyclicQuotients K v Ω Ω')
      (katoOddPlace_hI K v Ω Ω' N hN) hW q hq⟩

end TwoPrimary

section Forget

/-- **`W` is the cohomology of the inertia group**: the underlying group of
`W = H¹(I_v, M)` (a discrete `D_v ⧸ I_v`-module) is `H¹(I_v, M|_{I_v})`, via
`subgroupCohForgetIsoAppProfinite` (`D_v` is profinite). -/
def katoOddPlaceW_forgetIso (N : DiscMod (katoOddPlaceD K v Ω Ω')) :
    (forgetDisc _).obj (subgroupCoh (katoOddPlaceI K v Ω Ω') 1 N) ≅
      groupCoh (katoOddPlaceI K v Ω Ω') 1 ((resFunctor (katoOddPlaceI K v Ω Ω')).obj N) :=
  haveI hsc : IsSepClosure (FractionRing (katoOddPlaceLocalRing K v)) Ω' :=
    StrictHenselizationGalois.isSepClosure (katoOddPlaceLocalRing K v) Ω
      (FractionRing (katoOddPlaceLocalRing K v)) (FractionRing (katoOddPlaceStrict K v Ω)) Ω'
  haveI _hsep : Algebra.IsSeparable (FractionRing (katoOddPlaceLocalRing K v)) Ω' := hsc.separable
  haveI _hint : Algebra.IsIntegral (FractionRing (katoOddPlaceLocalRing K v)) Ω' := inferInstance
  haveI _ht2 : T2Space Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v)) := krullTopology_t2
  haveI _hc : CompactSpace (katoOddPlaceD K v Ω Ω') :=
    StrictHenselizationGalois.compactSpace_decomp (katoOddPlaceLocalRing K v) Ω
      (FractionRing (katoOddPlaceLocalRing K v)) (FractionRing (katoOddPlaceStrict K v Ω)) Ω'
  subgroupCohForgetIsoAppProfinite (katoOddPlaceI K v Ω Ω') 1 N

end Forget

end ZInQ.Manuscript.RC.KatoSupport
