import ZInQKernel.Contrib.OneProof.AppEK1.InertiaGroups
import ZInQKernel.Contrib.OneProof.AppEK1.ShapiroUnramified
import ZInQKernel.Contrib.OneProof.AppEK1.InnerConjugation
import ZInQKernel.Contrib.OneProof.AppEK1.GaloisInstance

/-!
# The integral group `KatoH1` and its compatibilities

For a number field `K`, a set `S` of finite places, an open subgroup `U ≤ G_{K,S}` (for instance
`U = G_{F,S}` for a finite extension `F ⊂ K_S`, e.g. `F = ℚ(ζ_m)`) and a discrete `G_{K,S}`-module
`M` (in the application `M = E(ℚ_S)[2^i]`), define
```text
KatoH1 K S U M = ⋂_{w ∤ 2} ker( H¹_cont(U, M) → H¹_cont(I_w ∩ U, M) ),
```
the intersection over all inertia groups `I_w = g I_v g⁻¹` of `G_{K,S}` at the places `w` of `K_S`
above the finite primes `v ∤ 2` of `K`. The upper inertia groups `I_w ∩ U` are the
inertia groups of `U` at the places of `K_S`. This is the finite-coefficient form of the integral
`j_*` condition of the manuscript (tex 6955–6969): the manuscript identifies it with
`H¹(Spec 𝒪_F[1/2], j_* M)` by the Leray sequence; that identification is not formalized here, and
`KatoH1` is the group used in its place.

Main results:

* `mem_KatoH1`: unfolding;
* `nestedCorH1_mem_KatoH1`: **corestriction between nested open subgroups preserves `KatoH1`**
  (K7), including at primes ramified in the upper field;
* `cor_mem_KatoH1Top`: corestriction to `G_{K,S}` lands in the classes of `H¹(G_{K,S}, M)` with
  zero inertia restrictions at all `w ∤ 2`;
* `deckH1_mem_KatoH1`, `deckH1Quot_mem_KatoH1`: `KatoH1` is stable under the deck action, which
  factors through `G_{K,S}/U` (`InnerConjugation`);
* `reduceH1_mem_KatoH1`: compatibility with the reduction `E[2^{i+1}] → E[2^i]`;
* `galoisShapiroTensorH1_mem_KatoH1Top`, `cyclotomicK10Map_mem_KatoH1Top`: the (K10)
  isomorphisms and maps of the coinduced-tensor package send `KatoH1` into the classes with zero
  inertia restrictions (manuscript tex 7036–7048: "the same zero restrictions used in (K7) remain
  zero after (K10)").

All coefficients are the discrete torsion modules `E(ℚ_S)[2^i]` or `ℤ[Δ] ⊗ E(ℚ_S)[2^i]`; no
continuous cohomology of a discrete `ℚ`-module is formed.
-/

noncomputable section

namespace ZInQ.Manuscript.AppEK1

open CategoryTheory NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.AppEK1
  ZInQ.Manuscript.RC.LambdaCoef

section General

variable (K : Type) [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))

/-- The finite places of `K` not above `2`. -/
def oddPlaces : Set (HeightOneSpectrum (𝓞 K)) := {v | (2 : 𝓞 K) ∉ v.asIdeal}

/-- All inertia groups of `G_{K,S}` at the places of `K_S` above the finite primes `v ∤ 2`. -/
abbrev katoFamily : Set (Subgroup (GKS K S)) := inertiaFamily K S (oddPlaces K)

theorem conjStable_katoFamily : ConjStable (katoFamily K S) :=
  conjStable_inertiaFamily K S (oddPlaces K)

variable (M : Type) [AddCommGroup M] [DistribMulAction (GKS K S) M] [TopologicalSpace M]
  [DiscreteTopology M] [ContinuousSMul (GKS K S) M]

/-- **The integral group `KatoH1`**: the classes of `H¹_cont(U, M)` whose restrictions to the
inertia groups of `U` at all places above the primes `v ∤ 2` vanish. -/
def KatoH1 (U : Subgroup (GKS K S)) : Submodule ℤ (subgroupH1 U M) :=
  unramSub ℤ M (katoFamily K S) U 1

/-- The corresponding classes of `H¹_cont(G_{K,S}, M)`. -/
def KatoH1Top : Submodule ℤ (contCohomology ℤ (GKS K S) M 1) :=
  unramSubTop ℤ M (katoFamily K S) 1

variable {K S M}

theorem mem_KatoH1 {U : Subgroup (GKS K S)} (z : subgroupH1 U M) :
    z ∈ KatoH1 K S M U ↔ ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∉ v.asIdeal →
      ∀ g : GKS K S, (HomologicalComplex.homologyMap
        (resCochains (k := ℤ) (M := ResMod (subgroupIncl U) M)
          (subgroupIncl (upperInertia K S U v g))) 1).hom z = 0 := by
  refine (mem_unramSub ℤ M (katoFamily K S) U 1 z).trans ?_
  constructor
  · intro h v hv g
    exact h _ ⟨v, hv, g, rfl⟩
  · rintro h I ⟨v, hv, g, rfl⟩
    exact h v hv g

theorem mem_KatoH1Top (x : contCohomology ℤ (GKS K S) M 1) :
    x ∈ KatoH1Top K S M ↔ ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∉ v.asIdeal →
      ∀ g : GKS K S, (HomologicalComplex.homologyMap
        (resCochains (k := ℤ) (M := M) (subgroupIncl (inertiaAt K S v g))) 1).hom x = 0 := by
  refine (mem_unramSubTop ℤ M (katoFamily K S) 1 x).trans ?_
  constructor
  · intro h v hv g
    exact h _ ⟨v, hv, g, rfl⟩
  · rintro h I ⟨v, hv, g, rfl⟩
    exact h v hv g

/-- **(K7): corestriction between nested open subgroups preserves `KatoH1`.** No
unramifiedness of the extension is used. -/
theorem nestedCorH1_mem_KatoH1 {U V : Subgroup (GKS K S)} (h : V ≤ U)
    (hV : IsOpen (V : Set (GKS K S)))
    [(V.subgroupOf U).FiniteIndex] (R : RightTransversal (V.subgroupOf U)) {z : subgroupH1 V M}
    (hz : z ∈ KatoH1 K S M V) : (nestedCorH1 h hV R).hom z ∈ KatoH1 K S M U :=
  nestedCorH1_mem_unramSub (conjStable_katoFamily K S) h hV R z hz

/-- **(K7): corestriction to `G_{K,S}` sends `KatoH1` to the classes with zero inertia
restrictions.** -/
theorem cor_mem_KatoH1Top {U : Subgroup (GKS K S)} [U.FiniteIndex] (hU : IsOpen (U : Set (GKS K S)))
    (R : RightTransversal U) {z : subgroupH1 U M} (hz : z ∈ KatoH1 K S M U) :
    (R.corCohomology (k := ℤ) (M := M) hU 1).hom z ∈ KatoH1Top K S M :=
  cor_mem_unramSubTop (conjStable_katoFamily K S) hU R 1 z hz

/-- `KatoH1` is stable under the deck action of `G_{K,S}`. -/
theorem deckH1_mem_KatoH1 (U : Subgroup (GKS K S)) [U.Normal] (g : GKS K S)
    {z : subgroupH1 U M} (hz : z ∈ KatoH1 K S M U) : (deckH1 U g).hom z ∈ KatoH1 K S M U :=
  deckH1_mem_unramSub (conjStable_katoFamily K S) U g hz

/-- **`KatoH1` is a `ℤ[G_{K,S}/U]`-submodule**: it is stable under the deck action of
`G_{K,S}/U`, which is well defined because inner conjugation acts trivially. -/
theorem deckH1Quot_mem_KatoH1 (U : Subgroup (GKS K S)) [U.Normal] (δ : GKS K S ⧸ U)
    {z : subgroupH1 U M} (hz : z ∈ KatoH1 K S M U) : (deckH1Quot U δ).hom z ∈ KatoH1 K S M U := by
  induction δ using QuotientGroup.induction_on with
  | H g =>
    rw [deckH1Quot_mk]
    exact deckH1_mem_KatoH1 U g hz

/-- `KatoH1` is preserved by `U`-equivariant coefficient maps. -/
theorem coefficient_mem_KatoH1 {N : Type} [AddCommGroup N] [DistribMulAction (GKS K S) N]
    [TopologicalSpace N] [DiscreteTopology N] [ContinuousSMul (GKS K S) N]
    (U : Subgroup (GKS K S)) (j : ResMod (subgroupIncl U) M →ₗ[ℤ] ResMod (subgroupIncl U) N)
    (hj : ∀ (u : U) (m : ResMod (subgroupIncl U) M), j (u • m) = u • j m)
    {z : subgroupH1 U M} (hz : z ∈ KatoH1 K S M U) :
    (contCohomologyMap (ContinuousMonoidHom.id U) j continuous_of_discreteTopology hj 1).hom z ∈
      KatoH1 K S N U :=
  contCohomologyMap_mem_unramSub U j continuous_of_discreteTopology hj hz

/-! ### (K7) for inertia and decomposition groups -/

/-- The upper subgroup of the decomposition group at `g w` is the decomposition group of `U` at
the place `s⁻¹ g w`. -/
theorem upperSub_decompAt (U : Subgroup (GKS K S)) (v : HeightOneSpectrum (𝓞 K))
    (g s : GKS K S) :
    upperSub U (decompAt K S v g) s = (decompAt K S v (s⁻¹ * g)).subgroupOf U := by
  rw [upperSub, decompAt_mul]

section MackeyGalois

variable {k : Type} [CommRing k] {N : Type} [AddCommGroup N] [Module k N]
  [DistribMulAction (GKS K S) N] [SMulCommClass (GKS K S) k N] [TopologicalSpace N]
  [DiscreteTopology N] [ContinuousSMul (GKS K S) N]

/-- **(K7) at an inertia group**: for an open subgroup `U ≤ G_{K,S}` of finite index and the
inertia group `I = I_{g w}`, on `Hⁿ_cont`,
`res^G_I ∘ cor^G_U = Σ_{s ∈ I\G/U} cor^I_{I ∩ sUs⁻¹} ∘ c_s ∘ res^U_{I_{s⁻¹gw} ∩ U}`
(the upper subgroups are the inertia groups of `U`, `upperSub_inertiaAt`). -/
theorem mackey_inertiaAt {U : Subgroup (GKS K S)} [U.FiniteIndex] (hU : IsOpen (U : Set (GKS K S)))
    (R : RightTransversal U) (v : HeightOneSpectrum (𝓞 K)) (g : GKS K S)
    [Fintype (DoubleCosets (inertiaAt K S v g) U)] (n : ℕ) :
    HomologicalComplex.homologyMap (R.corCochains (k := k) (M := N) hU) n ≫
        HomologicalComplex.homologyMap
          (resCochains (k := k) (M := N) (subgroupIncl (inertiaAt K S v g))) n =
      ∑ i : DoubleCosets (inertiaAt K S v g) U,
        HomologicalComplex.homologyMap (resCochains (k := k) (M := ResMod (subgroupIncl U) N)
          (subgroupIncl (upperSub U (inertiaAt K S v g) i.out))) n ≫
        HomologicalComplex.homologyMap (contCochainsMap (conjToUpper U (inertiaAt K S v g) i.out)
          (upperSMul (k := k) (M := N) U (inertiaAt K S v g) i.out)
          (continuous_upperSMul U (inertiaAt K S v g) i.out)
          (upperSMul_compat U (inertiaAt K S v g) i.out)) n ≫
        HomologicalComplex.homologyMap ((MackeyData.dcRs U (inertiaAt K S v g) i).corCochains
          (isOpen_conjInter hU (inertiaAt K S v g) i.out)) n :=
  mackey_upper (MackeyData.ofFiniteIndex U (inertiaAt K S v g)) hU R
    (MackeyData.dcRs U (inertiaAt K S v g)) n

/-- **(K7) at a decomposition group**: the same formula for `V = D_{g w}`; the upper subgroups
are the decomposition groups of `U` (`upperSub_decompAt`). -/
theorem mackey_decompAt {U : Subgroup (GKS K S)} [U.FiniteIndex] (hU : IsOpen (U : Set (GKS K S)))
    (R : RightTransversal U) (v : HeightOneSpectrum (𝓞 K)) (g : GKS K S)
    [Fintype (DoubleCosets (decompAt K S v g) U)] (n : ℕ) :
    HomologicalComplex.homologyMap (R.corCochains (k := k) (M := N) hU) n ≫
        HomologicalComplex.homologyMap
          (resCochains (k := k) (M := N) (subgroupIncl (decompAt K S v g))) n =
      ∑ i : DoubleCosets (decompAt K S v g) U,
        HomologicalComplex.homologyMap (resCochains (k := k) (M := ResMod (subgroupIncl U) N)
          (subgroupIncl (upperSub U (decompAt K S v g) i.out))) n ≫
        HomologicalComplex.homologyMap (contCochainsMap (conjToUpper U (decompAt K S v g) i.out)
          (upperSMul (k := k) (M := N) U (decompAt K S v g) i.out)
          (continuous_upperSMul U (decompAt K S v g) i.out)
          (upperSMul_compat U (decompAt K S v g) i.out)) n ≫
        HomologicalComplex.homologyMap ((MackeyData.dcRs U (decompAt K S v g) i).corCochains
          (isOpen_conjInter hU (decompAt K S v g) i.out)) n :=
  mackey_upper (MackeyData.ofFiniteIndex U (decompAt K S v g)) hU R
    (MackeyData.dcRs U (decompAt K S v g)) n

end MackeyGalois

end General

/-! ### The Galois instances over `ℚ` -/

section Rational

attribute [local instance] levTop continuousSMul_lev

variable {S : Set (HeightOneSpectrum (𝓞 ℚ))} (E : WeierstrassCurve ℚ)

/-- `KatoH1` at precision `2^i`: the subgroup of `H¹_cont(U, E(ℚ_S)[2^i])`. -/
abbrev KatoH1Lev (U : Subgroup (GKS ℚ S)) (i : ℕ) : Submodule ℤ (subgroupH1 U (Lev ℚ S E i)) :=
  KatoH1 ℚ S (Lev ℚ S E i) U

/-- **Compatibility with the reduction `E[2^{i+1}] → E[2^i]`.** -/
theorem reduceH1_mem_KatoH1 (U : Subgroup (GKS ℚ S)) (i : ℕ)
    {z : subgroupH1 U (Lev ℚ S E (i + 1))} (hz : z ∈ KatoH1Lev E U (i + 1)) :
    (reduceH1 U i).hom z ∈ KatoH1Lev E U i :=
  coefficient_mem_KatoH1 U _ _ hz

variable {E} {Δ : Type} [CommGroup Δ] [Fintype Δ] {U : Subgroup (GKS ℚ S)} [U.FiniteIndex]
  {q : GKS ℚ S →* Δ} [IsOpenKer (inverseDeck (R := ℤ) q)]
  (hU : IsOpen (U : Set (GKS ℚ S))) (hq : Function.Surjective q) (hker : q.ker = U)

/-- **(K10) preserves the integral condition**: `galoisShapiroTensorH1` sends `KatoH1` into the
classes of `H¹_cont(G_{ℚ,S}, ℤ[Δ] ⊗ E[2^i])` with zero restrictions to all inertia groups at the
places above odd primes. -/
theorem galoisShapiroTensorH1_mem_KatoH1Top (i : ℕ) {z : subgroupH1 U (Lev ℚ S E i)}
    (hz : z ∈ KatoH1Lev E U i) :
    (galoisShapiroTensorH1 E i hU hq hker).hom.hom z ∈
      KatoH1Top ℚ S (DeckTensor q (Lev ℚ S E i)) :=
  shapiroTensorIso_mem_unramSubTop (Lev ℚ S E i) hU hq hker (conjStable_katoFamily ℚ S) _
    (RightTransversal.normalize_hat_one _) 1 hz

/-- **(K10) with coefficients preserves the integral condition**: for every ring map
`f : ℤ[Δ] →+* B`, `k10Map` sends `KatoH1` into the classes with zero inertia restrictions. -/
theorem k10Map_mem_KatoH1Top (i : ℕ) {B : Type} [CommRing B] (f : MonoidAlgebra ℤ Δ →+* B)
    (R : RightTransversal U) {z : subgroupH1 U (Lev ℚ S E i)} (hz : z ∈ KatoH1Lev E U i) :
    (k10Map (Lev ℚ S E i) hU hq hker f R 1).hom z ∈
      KatoH1Top ℚ S (CoefMod B (mapAction f (inverseDeck (R := ℤ) q)) (Lev ℚ S E i)) :=
  k10Map_mem_unramSubTop (Lev ℚ S E i) hU hq hker f (conjStable_katoFamily ℚ S) R 1 hz

variable {m : ℕ} [NeZero m] (μ : HasRootsOfUnity ℚ S m)

/-- **The cyclotomic case**: `cyclotomicK10Map` sends `KatoH1 (ker cycS)` into the classes of
`H¹_cont(G_{ℚ,S}, B ⊗ E[2^i])` with zero inertia restrictions at all places above odd primes. -/
theorem cyclotomicK10Map_mem_KatoH1Top (hsurj : Function.Surjective (cycS μ)) (i : ℕ)
    {B : Type} [CommRing B] (f : MonoidAlgebra ℤ (ZMod m)ˣ →+* B)
    {z : subgroupH1 (cycS μ).ker (Lev ℚ S E i)} (hz : z ∈ KatoH1Lev E (cycS μ).ker i) :
    (cyclotomicK10Map μ hsurj E i f).hom z ∈
      KatoH1Top ℚ S (CoefMod B (mapAction f (inverseDeck (R := ℤ) (cycS μ))) (Lev ℚ S E i)) :=
  k10Map_mem_KatoH1Top (IsOpenKer.isOpen_ker (α := cycS μ)) hsurj rfl i f _ hz

/-- The cyclotomic subgroup is normal, and its `KatoH1` is a `ℤ[(ℤ/m)ˣ]`-submodule through the
deck action of the quotient. -/
theorem cyclotomic_deckH1_mem_KatoH1 (i : ℕ) (g : GKS ℚ S)
    {z : subgroupH1 (cycS μ).ker (Lev ℚ S E i)} (hz : z ∈ KatoH1Lev E (cycS μ).ker i) :
    (deckH1 (cycS μ).ker g).hom z ∈ KatoH1Lev E (cycS μ).ker i :=
  deckH1_mem_KatoH1 _ g hz

end Rational

end ZInQ.Manuscript.AppEK1
