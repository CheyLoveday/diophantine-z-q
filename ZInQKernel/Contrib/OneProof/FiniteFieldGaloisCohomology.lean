module

public import ZInQKernel.Contrib.OneProof.FiniteFieldGaloisProcyclic
public import ZInQKernel.Contrib.OneProof.HochschildSerreExt

/-! # Galois cohomology of a finite field vanishes above degree one on torsion modules

Let `K` be a finite field, `Ω` a separable closure and `G = Gal(Ω/K)` (Krull topology).
For every discrete torsion `G`-module `N` (every element is killed by some `n ≥ 1`)
and every `q ≥ 2`:

* `galois_groupCoh_isZero_of_torsion`: `H^q(G, N) = 0` in the Hochschild–Serre
  convention `groupCoh G q N = H^q(RΓ(G, N[0]))` on `DiscMod G`;
* `galois_ext_subsingleton_of_torsion`: `Ext^q_{DiscMod G}(ℤ, N) = 0`;
* `galois_fieldExt_subsingleton_of_torsion`: the same for the Ext groups of the
  field/Galois package (abelian structure transported from étale sheaves), through
  `galoisExtEquiv`;
* `etaleCohomology_subsingleton_of_torsion`: `H^q_ét(Spec K, 𝓕) = 0` for an abelian
  étale sheaf `𝓕` whose geometric stalk is torsion, through
  `etaleCohomologyEquivGroupCoh`.

The case of modules killed by a fixed power of `2` is recorded separately
(`galois_groupCoh_isZero_of_two_pow`). This is `cd(Ẑ) = 1` for torsion coefficients
(Serre, *Galois Cohomology*, II.3.1 and I.3; NSW, *Cohomology of Number Fields*,
I.1.6–1.7, I.3.3); see `ProcyclicDiscreteCohomology` for the proof, which uses
dimension shifting instead of the colimit description of NSW I.2.
-/

@[expose] public noncomputable section

universe w w' u

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.ProcyclicCohomology

namespace ZInQ.Contrib.FiniteFieldGalois

variable (K : Type u) [Field K] [Finite K] (Ω : Type u) [Field Ω] [Algebra K Ω]
  [IsSepClosed Ω] [Algebra.IsSeparable K Ω]

lemma isTorsionDisc_of_exists_nsmul {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (N : DiscMod G) (hN : ∀ x : N.obj.V, ∃ n : ℕ, 0 < n ∧ n • x = 0) :
    IsTorsionDisc N := fun x => (isOfFinAddOrder_iff_nsmul_eq_zero).2 (hN x)

lemma isTorsionDisc_of_two_pow {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (N : DiscMod G) (k : ℕ) (hN : ∀ x : N.obj.V, 2 ^ k • x = 0) :
    IsTorsionDisc N :=
  isTorsionDisc_of_exists_nsmul N fun x => ⟨2 ^ k, by positivity, hN x⟩

section DiscModExt

variable [HasExt.{w'} (DiscMod (Ω ≃ₐ[K] Ω))]

/-- `Ext^q_{DiscMod G}(ℤ, N) = 0` for `q ≥ 2`, `G = Gal(Ω/K)`, `N` torsion. -/
theorem galois_ext_subsingleton_of_torsion (N : DiscMod (Ω ≃ₐ[K] Ω))
    (hN : ∀ x : N.obj.V, ∃ n : ℕ, 0 < n ∧ n • x = 0) (q : ℕ) (hq : 2 ≤ q) :
    Subsingleton (Ext.{w'} (trivialZDisc (Ω ≃ₐ[K] Ω)) N q) :=
  ext_subsingleton_of_torsion (frobenius_hasDivisibleCyclicQuotients K Ω) N
    (isTorsionDisc_of_exists_nsmul N hN) q hq

/-- The field/Galois package's `H^q(G, N) = Ext^q(ℤ, N)` vanishes for `q ≥ 2` and `N`
torsion. -/
theorem galois_fieldExt_subsingleton_of_torsion (N : DiscMod (Ω ≃ₐ[K] Ω))
    (hN : ∀ x : N.obj.V, ∃ n : ℕ, 0 < n ∧ n • x = 0) (q : ℕ) (hq : 2 ≤ q) :
    Subsingleton (Ext (trivialZ (Ω ≃ₐ[K] Ω)) ((toFieldDiscreteGMod K Ω).functor.obj N) q) :=
  have := galois_ext_subsingleton_of_torsion K Ω N hN q hq
  (galoisExtEquiv K Ω N q).injective.subsingleton

end DiscModExt

section GroupCoh

variable [HasDerivedCategory.{w} AddCommGrpCat.{u}]

/-- **`H^q(Gal(Ω/K), N) = 0` for `q ≥ 2` and every discrete torsion module `N`**,
with `H^q(G, N) = H^q(RΓ(G, N[0]))` (`groupCoh`). -/
theorem galois_groupCoh_isZero_of_torsion (N : DiscMod (Ω ≃ₐ[K] Ω))
    (hN : ∀ x : N.obj.V, ∃ n : ℕ, 0 < n ∧ n • x = 0) (q : ℤ) (hq : 2 ≤ q) :
    IsZero (groupCoh (Ω ≃ₐ[K] Ω) q N) :=
  groupCoh_isZero_of_torsion (frobenius_hasDivisibleCyclicQuotients K Ω) N
    (isTorsionDisc_of_exists_nsmul N hN) q hq

/-- The 2-primary case: `H^q(Gal(Ω/K), N) = 0` for `q ≥ 2` when `2^k N = 0`. -/
theorem galois_groupCoh_isZero_of_two_pow (N : DiscMod (Ω ≃ₐ[K] Ω)) (k : ℕ)
    (hN : ∀ x : N.obj.V, 2 ^ k • x = 0) (q : ℤ) (hq : 2 ≤ q) :
    IsZero (groupCoh (Ω ≃ₐ[K] Ω) q N) :=
  groupCoh_isZero_of_torsion (frobenius_hasDivisibleCyclicQuotients K Ω) N
    (isTorsionDisc_of_two_pow N k hN) q hq

/-- `H²(Gal(Ω/K), N) = H³(Gal(Ω/K), N) = 0` for `N` killed by `2^k`. -/
theorem galois_groupCoh_two_three_isZero_of_two_pow (N : DiscMod (Ω ≃ₐ[K] Ω)) (k : ℕ)
    (hN : ∀ x : N.obj.V, 2 ^ k • x = 0) :
    IsZero (groupCoh (Ω ≃ₐ[K] Ω) 2 N) ∧ IsZero (groupCoh (Ω ≃ₐ[K] Ω) 3 N) :=
  ⟨galois_groupCoh_isZero_of_two_pow K Ω N k hN 2 le_rfl,
    galois_groupCoh_isZero_of_two_pow K Ω N k hN 3 (by norm_num)⟩

variable [HasExt.{w'} (DiscMod (Ω ≃ₐ[K] Ω))]

/-- **Étale cohomology of `Spec K`, `K` finite, vanishes above degree one** on abelian
sheaves with torsion geometric stalk, through `etaleCohomologyEquivGroupCoh`. -/
theorem etaleCohomology_subsingleton_of_torsion
    (𝓕 : Sheaf (AlgebraicGeometry.Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u})
    (h𝓕 : ∀ x : (stalkDiscMod K Ω 𝓕).obj.V, ∃ n : ℕ, 0 < n ∧ n • x = 0) (q : ℕ)
    (hq : 2 ≤ q) : Subsingleton (Sheaf.H 𝓕 q) := by
  have hz := galois_groupCoh_isZero_of_torsion K Ω (stalkDiscMod K Ω 𝓕) h𝓕 q (by omega)
  have : Subsingleton (groupCoh (Ω ≃ₐ[K] Ω) (q : ℤ) (stalkDiscMod K Ω 𝓕)) :=
    AddCommGrpCat.isZero_iff_subsingleton.1 hz
  exact (etaleCohomologyEquivGroupCoh K Ω 𝓕 q).injective.subsingleton

end GroupCoh

end ZInQ.Contrib.FiniteFieldGalois
