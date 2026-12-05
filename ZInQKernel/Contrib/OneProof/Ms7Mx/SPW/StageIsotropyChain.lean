import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.StageIsotropy
import ZInQKernel.Contrib.OneProof.RC.Wiring.CommonCoordinate16Retention
import ZInQKernel.Contrib.OneProof.RC.KummerMaps.OrthUnramified

/-!
# The truncated isotropy at the unramified (chain / unused) places of a staged presentation

Manuscript `diophantine_zq.tex`, the retained duality with Nekovář's isotropy homotopies into
`τ≥2` (tex 3705–3711, 3821–3833; Nekovář, *Selmer complexes*, 6.2.1.3, 6.2.1.5, 7.5.2, 7.5.6).

At a place where both local conditions are unramified (`[X --(Φ−1)--> X]`, in degrees `0, 1`, with
the canonical map to the local cochains), the `(1, 1)` cup products are coboundaries
(Lemma 7.5.2, `orthUr_cup_mem_range_gen`), so the zero family is a `τ≥2` isotropy homotopy. This is
the case of the chain / unused places of a staged presentation `presCondS … ∅` (index `j` with
`j.1 ∉ ∅`, condition `condιS … j false`), and of padded chain places, on both sides.

* **`urLocalTrunc`** (PROVED): the zero `τ≥2` homotopy for two unramified conditions
  `genuineιq … X f hf`, `genuineιq … X' f' hf'` at one place, any coefficient ring and pairing;
* **`chainLocalTrunc`** (PROVED): the same at a chain place `Sum.inr j` of two presentations
  `presCondS … EU ∅`, `presCondS … EU' ∅`, as soon as the chain splits are the genuine unramified
  inclusions (`(EU j).i = genuineιq …`, as in the staged frames, where `presHomDTS_chain` is
  `idGHom`).

Generic in the presentation (no `NoChainPres` internals): it is meant to be combined, place by
place through `TruncIsotropyData.ofLocal`, with `SPW.stageLocalTrunc_twoN` (2N places) and
`SPW.localTrunc_of_left_zero` (zero places) for a staged frame.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Contrib.CloudB3RC53.UnramifiedComplex (urCx frob eUr resUr rel01)

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

section Ur

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  {k : Type} [CommRing k] [TopologicalSpace k]
  {M M' T : Type}
  [AddCommGroup M] [Module k M] [DistribMulAction (GKS K S) M] [SMulCommClass (GKS K S) k M]
  [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul (GKS K S) M]
  [AddCommGroup M'] [Module k M'] [DistribMulAction (GKS K S) M'] [SMulCommClass (GKS K S) k M']
  [TopologicalSpace M'] [DiscreteTopology M'] [ContinuousSMul (GKS K S) M']
  [AddCommGroup T] [Module k T] [DistribMulAction (GKS K S) T] [SMulCommClass (GKS K S) k T]
  [TopologicalSpace T] [DiscreteTopology T] [ContinuousSMul (GKS K S) T]
  (β : M →ₗ[k] M' →ₗ[k] T) (hβ : ∀ (g : GKS K S) (a : M) (b : M'), β (g • a) (g • b) = g • β a b)

/-- The unramified condition `[X --(Φ−1)--> X]` vanishes outside degrees `0, 1`. PROVED. -/
theorem genuineUq_vanishes (w : Places K S)
    (X : TopRep.{0} k (ZInQ.Contrib.CloudB3RC53.RankCounts.GUr K w.1)) (i : ℤ) (h0 : i ≠ 0)
    (h1 : i ≠ 1) : Subsingleton ((genuineUq K S k w X).X i) :=
  ModuleCat.subsingleton_of_isZero (HomologicalComplex.isZero_double_X
    (ModuleCat.ofHom (frob (eUr K w.1) X - 1)) rel01 i h0 h1)

/-- **The zero family is a `τ≥2` isotropy homotopy for two unramified conditions** at a place `w`
(Nekovář 7.5.2, 7.5.6: `h_v = 0`): both conditions live in degrees `0, 1`, and the `(1, 1)` cup
products are coboundaries (`orthUr_cup_mem_range_gen`). PROVED. -/
def urLocalTrunc (w : Places K S)
    (X X' : TopRep.{0} k (ZInQ.Contrib.CloudB3RC53.RankCounts.GUr K w.1))
    [ContinuousSMul (ZInQ.Contrib.CloudB3RC53.RankCounts.GUr K w.1) X.V] [DiscreteTopology X.V]
    [Finite X.V]
    [ContinuousSMul (ZInQ.Contrib.CloudB3RC53.RankCounts.GUr K w.1) X'.V] [DiscreteTopology X'.V]
    [Finite X'.V]
    (f : X.V →ₗ[k] M)
    (hf : ∀ (g : Gloc K w.1) (x : X.V), f (resUr K w.1 g • x) = locMap K S w.1 g • f x)
    (f' : X'.V →ₗ[k] M')
    (hf' : ∀ (g : Gloc K w.1) (x : X'.V), f' (resUr K w.1 g • x) = locMap K S w.1 g • f' x) :
    ZInQ.Contrib.CloudB3RC53.Duality.LocalTruncIsotropy (genuineιq K S k M w X f hf)
      (genuineιq K S k M' w X' f' hf')
      (localPair k (GKS K S) (fun v : Places K S => Gloc K v.1) (fun v => locMap K S v.1) β hβ
        (continuous_pairing β) w) :=
  orthZeroIsotropy (genuineUq_vanishes w X) (genuineUq_vanishes w X')
    (fun u y => orthUr_cup_mem_range_gen β hβ w X X' f hf f' hf' u y)

/-- The zero `τ≥2` homotopy of two unramified conditions is zero. PROVED. -/
theorem urLocalTrunc_h (w : Places K S)
    (X X' : TopRep.{0} k (ZInQ.Contrib.CloudB3RC53.RankCounts.GUr K w.1))
    [ContinuousSMul (ZInQ.Contrib.CloudB3RC53.RankCounts.GUr K w.1) X.V] [DiscreteTopology X.V]
    [Finite X.V]
    [ContinuousSMul (ZInQ.Contrib.CloudB3RC53.RankCounts.GUr K w.1) X'.V] [DiscreteTopology X'.V]
    [Finite X'.V]
    (f : X.V →ₗ[k] M)
    (hf : ∀ (g : Gloc K w.1) (x : X.V), f (resUr K w.1 g • x) = locMap K S w.1 g • f x)
    (f' : X'.V →ₗ[k] M')
    (hf' : ∀ (g : Gloc K w.1) (x : X'.V), f' (resUr K w.1 g • x) = locMap K S w.1 g • f' x) :
    (urLocalTrunc β hβ w X X' f hf f' hf').h = fun _ _ _ _ => 0 :=
  rfl

end Ur

/-! ### Chain places of a staged presentation -/

section Chain

variable {K : Type} [Field K] [NumberField K] {S₀ S : Set (HeightOneSpectrum (𝓞 K))}
  {k : Type} [CommRing k] [TopologicalSpace k]
  {M M' T : Type}
  [AddCommGroup M] [Module k M] [DistribMulAction (GKS K S) M] [SMulCommClass (GKS K S) k M]
  [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul (GKS K S) M]
  [AddCommGroup M'] [Module k M'] [DistribMulAction (GKS K S) M'] [SMulCommClass (GKS K S) k M']
  [TopologicalSpace M'] [DiscreteTopology M'] [ContinuousSMul (GKS K S) M']
  [AddCommGroup T] [Module k T] [DistribMulAction (GKS K S) T] [SMulCommClass (GKS K S) k T]
  [TopologicalSpace T] [DiscreteTopology T] [ContinuousSMul (GKS K S) T]
  (β : M →ₗ[k] M' →ₗ[k] T) (hβ : ∀ (g : GKS K S) (a : M) (b : M'), β (g • a) (g • b) = g • β a b)
  {ι : Type} [DecidableEq ι] (place : ι × Bool → Places K S)
  (Δ : LocalConditions k (GKS K S) (fun v : Places K S₀ => Gloc K v.1) (fun v => locMap K S v.1) M)
  (Δ' : LocalConditions k (GKS K S) (fun v : Places K S₀ => Gloc K v.1) (fun v => locMap K S v.1)
    M')
  (X X' : (j : ι × Bool) → TopRep.{0} k (ZInQ.Contrib.CloudB3RC53.RankCounts.GUr K (place j).1))
  (EU : (j : ι × Bool) → ZInQ.Manuscript.RC.Limits.SplitInclusion (genuineUq K S k (place j) (X j))
    (genuineLq K S k M (place j)))
  (EU' : (j : ι × Bool) → ZInQ.Manuscript.RC.Limits.SplitInclusion
    (genuineUq K S k (place j) (X' j)) (genuineLq K S k M' (place j)))

/-- **The zero `τ≥2` isotropy homotopy at a chain place of a staged presentation** (no unused
prime in the support, `T = ∅`, so the condition at `Sum.inr j` is the unramified one,
`condιS … j false`): PROVED from `urLocalTrunc`, once the chain splits are the genuine unramified
inclusions (`hEU`, `hEU'`; in the staged frames `presHomDTS_chain = idGHom` makes the two sides'
splits the same, `rfl`). Padded chain places are the same case. -/
def chainLocalTrunc (j : ι × Bool)
    [ContinuousSMul (ZInQ.Contrib.CloudB3RC53.RankCounts.GUr K (place j).1) (X j).V]
    [DiscreteTopology (X j).V] [Finite (X j).V]
    [ContinuousSMul (ZInQ.Contrib.CloudB3RC53.RankCounts.GUr K (place j).1) (X' j).V]
    [DiscreteTopology (X' j).V] [Finite (X' j).V]
    (f : (X j).V →ₗ[k] M)
    (hf : ∀ (g : Gloc K (place j).1) (x : (X j).V),
      f (resUr K (place j).1 g • x) = locMap K S (place j).1 g • f x)
    (f' : (X' j).V →ₗ[k] M')
    (hf' : ∀ (g : Gloc K (place j).1) (x : (X' j).V),
      f' (resUr K (place j).1 g • x) = locMap K S (place j).1 g • f' x)
    (hEU : (EU j).i = genuineιq K S k M (place j) (X j) f hf)
    (hEU' : (EU' j).i = genuineιq K S k M' (place j) (X' j) f' hf') :
    ZInQ.Contrib.CloudB3RC53.Duality.LocalTruncIsotropy
      ((presCondS K S₀ S k M Δ place X EU ∅).i (Sum.inr j))
      ((presCondS K S₀ S k M' Δ' place X' EU' ∅).i (Sum.inr j))
      (localPair k (GKS K S) (presGv K S₀ S place) (presLoc K S₀ S place) β hβ
        (continuous_pairing β) (Sum.inr j)) := by
  have hb : decide (j.1 ∈ (∅ : Finset ι)) = false := by simp
  change ZInQ.Contrib.CloudB3RC53.Duality.LocalTruncIsotropy
    (condιS K S k M place X EU j (decide (j.1 ∈ (∅ : Finset ι))))
    (condιS K S k M' place X' EU' j (decide (j.1 ∈ (∅ : Finset ι))))
    (localPair k (GKS K S) (fun v : Places K S => Gloc K v.1) (fun v => locMap K S v.1) β hβ
      (continuous_pairing β) (place j))
  rw [hb, condιS_false K S k M place X EU j f hf hEU,
    condιS_false K S k M' place X' EU' j f' hf' hEU']
  exact urLocalTrunc β hβ (place j) (X j) (X' j) f hf f' hf'

end Chain

end ZInQ.Contrib.OneProof.Ms7Mx.SPW
