import ZInQKernel.Contrib.TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison
import ZInQKernel.Contrib.OneProof.TopDegreeDescentLimit

/-!
# Tate 1976 (2.2) in degree one: continuous `H¹` of an inverse limit of discrete modules

Tate, *Relations between K₂ and Galois cohomology*, Invent. Math. 36 (1976), p. 261, (2.2) and its Corollary (`G` any
topological group, continuous cochains): if the groups `Hⁿ⁻¹(G, T/lⁱT)` are finite, then `Hⁿ(G, T) ≅ lim Hⁿ(G, T/lⁱT)`.
This file proves the case `n = 1` (PROVED), on TauCeti's explicit inhomogeneous model `H1 G M = Z1/B1`, for a sequential
inverse system of discrete `G`-modules `M k` with surjective transitions `t k` and a topological `G`-module `T` with
compatible continuous equivariant maps `π k : T → M k` that make `T` the limit, as a group (`hbij`) and topologically
(`hind`):

* `tate22H1Map`: `H¹(G, T) → lim_k H¹(G, M k)`, `c ↦ ((π k)_* c)_k`;
* `tate22H1Map_surjective` (no finiteness): compatible classes lift to compatible cocycles, the transitions being surjective
  on `M = C⁰`; their limit is a continuous cocycle into `T`;
* `tate22H1Map_injective` (`∀ k, Finite (M k)`, which gives Tate's hypothesis `H⁰(G, M k)` finite): a cocycle that is a
  coboundary at every level is a coboundary, by König's lemma on the finite fibres of `d⁰` (`invLimMap_surjective`);
* `tate22H1`: the additive equivalence;
* `tate22H1Cont`: the same with the finite levels in Mathlib's canonical form `continuousCohomology 1 (ofDiscreteModule ℤ G
  (M k))` and the transitions `coeffMap`, through `explicitH1AddEquivContinuousCohomology`.

The finite free case (Tate's `T`, a finitely generated free `ℤ₂`-module with its natural topology, here
`IsModuleTopology ℤ_[2] T`), stated over arbitrary levels: any surjective `π k : T → M k` with kernel `𝔪ᵏ T = 2ᵏ T`
(`tate22_mem_smul_top_iff_two_pow`) discharges both limit hypotheses:

* `tate22LimMap_bijective_of_free`: `T ≃ lim_k M k`, by Krull's intersection theorem (Mathlib's `IsHausdorff` for finite
  modules over a Noetherian local ring) and `tate22_isPrecomplete` (from `ℤ₂`'s adic completeness through a basis);
* `tate22_isInducing_of_free`: the topology of `T` is induced by the `π k`, the `2ⁿ T` being open and a basis of
  neighbourhoods of `0` (closed balls of the ultrametric `ℤ₂`, transported along a basis);
* `tate22H1Free`, `tate22H1FreeCont`: the resulting equivalences.
-/

namespace ZInQ.Contrib.Tate22

open TauCeti.ContCohomology ZInQ.Contrib.TopDegreeDescent

/-- An additive equivalence of inverse limits from levelwise additive equivalences commuting with the transitions. -/
def invLimAddEquiv {X Y : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, AddCommGroup (Y n)]
    {t : ∀ n, X (n + 1) →+ X n} {u : ∀ n, Y (n + 1) →+ Y n} (e : ∀ n, X n ≃+ Y n)
    (he : ∀ n x, u n (e (n + 1) x) = e n (t n x)) : invLim X t ≃+ invLim Y u where
  toFun x := ⟨fun n => e n ((x : ∀ n, X n) n), fun n => by
    change u n (e (n + 1) ((x : ∀ n, X n) (n + 1))) = e n ((x : ∀ n, X n) n)
    rw [he, invLim_compat x n]⟩
  invFun y := ⟨fun n => (e n).symm ((y : ∀ n, Y n) n), fun n => by
    change t n ((e (n + 1)).symm ((y : ∀ n, Y n) (n + 1))) = (e n).symm ((y : ∀ n, Y n) n)
    apply (e n).injective
    rw [AddEquiv.apply_symm_apply, ← he, AddEquiv.apply_symm_apply, invLim_compat y n]⟩
  left_inv x := Subtype.ext (funext fun n => (e n).symm_apply_apply _)
  right_inv y := Subtype.ext (funext fun n => (e n).apply_symm_apply _)
  map_add' x y := Subtype.ext (funext fun n => map_add (e n) _ _)

theorem invLimAddEquiv_apply {X Y : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, AddCommGroup (Y n)]
    {t : ∀ n, X (n + 1) →+ X n} {u : ∀ n, Y (n + 1) →+ Y n} (e : ∀ n, X n ≃+ Y n)
    (he : ∀ n x, u n (e (n + 1) x) = e n (t n x)) (x : invLim X t) (n : ℕ) :
    ((invLimAddEquiv e he x : invLim Y u) : ∀ n, Y n) n = e n ((x : ∀ n, X n) n) :=
  rfl

section Alg

variable {G : Type} [Group G] (M : ℕ → Type) [∀ k, AddCommGroup (M k)] [∀ k, DistribMulAction G (M k)]
  (t : ∀ k, M (k + 1) →+[G] M k) (T : Type) [AddCommGroup T] [DistribMulAction G T]
  (π : ∀ k, T →+[G] M k) (hπt : ∀ k x, t k (π (k + 1) x) = π k x)

/-- The transitions of the coefficient system, as additive maps. -/
abbrev tate22TransM (k : ℕ) : M (k + 1) →+ M k :=
  (t k).toAddMonoidHom

/-- The limit map `T → lim_k M k`. -/
def tate22LimMap : T →+ invLim M (tate22TransM M t) :=
  AddMonoidHom.codRestrict (AddMonoidHom.pi fun k => (π k).toAddMonoidHom) _ fun x =>
    mem_invLim.2 fun k => hπt k x

theorem tate22LimMap_apply (x : T) (k : ℕ) :
    ((tate22LimMap M t T π hπt x : invLim M (tate22TransM M t)) : ∀ k, M k) k = π k x :=
  rfl

include hπt in
/-- Surjective levels have surjective transitions. -/
theorem tate22_trans_surjective (hsurjπ : ∀ k, Function.Surjective (π k)) (k : ℕ) :
    Function.Surjective (t k) := fun m => by
  obtain ⟨x, rfl⟩ := hsurjπ k m
  exact ⟨π (k + 1) x, hπt k x⟩

end Alg

section Core

variable {G : Type} [Group G] [TopologicalSpace G]
  (M : ℕ → Type) [∀ k, AddCommGroup (M k)] [∀ k, TopologicalSpace (M k)] [∀ k, DiscreteTopology (M k)]
  [∀ k, IsTopologicalAddGroup (M k)] [∀ k, DistribMulAction G (M k)] [∀ k, ContinuousSMul G (M k)]
  (t : ∀ k, M (k + 1) →+[G] M k)
  (T : Type) [AddCommGroup T] [TopologicalSpace T] [IsTopologicalAddGroup T] [DistribMulAction G T]
  [ContinuousSMul G T]
  (π : ∀ k, T →+[G] M k) (hπ : ∀ k, Continuous (π k)) (hπt : ∀ k x, t k (π (k + 1) x) = π k x)

/-- The transitions of the inverse system of explicit `H¹`. -/
abbrev tate22Trans (k : ℕ) : H1 G (M (k + 1)) →+ H1 G (M k) :=
  explicitCoeff1 G (M (k + 1)) (t k) continuous_of_discreteTopology

/-- Coefficient maps on explicit `H¹` depend only on the map. -/
theorem explicitCoeff1_congr {N : Type} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [DistribMulAction G N] [ContinuousSMul G N] {f f' : T →+[G] N} (h : f = f') (hf : Continuous f)
    (hf' : Continuous f') : explicitCoeff1 G T f hf = explicitCoeff1 G T f' hf' := by
  subst h
  rfl

include hπt in
/-- The coefficient maps `(π k)_*` are compatible with the transitions. -/
theorem tate22Trans_coeff (k : ℕ) (c : H1 G T) :
    tate22Trans M t k (explicitCoeff1 G T (π (k + 1)) (hπ (k + 1)) c) = explicitCoeff1 G T (π k) (hπ k) c := by
  have h := congrArg (fun φ : H1 G T →+ H1 G (M k) => φ c)
    (explicitCoeff1_comp G T (π (k + 1)) (t k) (hπ (k + 1)) continuous_of_discreteTopology)
  simp only [AddMonoidHom.comp_apply] at h
  rw [tate22Trans, ← h]
  exact congrArg (fun φ : H1 G T →+ H1 G (M k) => φ c)
    (explicitCoeff1_congr T (DistribMulActionHom.ext fun x => hπt k x) _ _)

/-- **The comparison map** `H¹(G, T) → lim_k H¹(G, M k)`, `c ↦ ((π k)_* c)_k`. -/
def tate22H1Map : H1 G T →+ invLim (fun k => H1 G (M k)) (tate22Trans M t) :=
  AddMonoidHom.codRestrict (AddMonoidHom.pi fun k => explicitCoeff1 G T (π k) (hπ k)) _
    fun c => mem_invLim.2 fun k => tate22Trans_coeff M t T π hπ hπt k c

theorem tate22H1Map_apply (c : H1 G T) (k : ℕ) :
    ((tate22H1Map M t T π hπ hπt c : invLim (fun k => H1 G (M k)) (tate22Trans M t)) : ∀ k, H1 G (M k)) k =
      explicitCoeff1 G T (π k) (hπ k) c :=
  rfl

/-- Compatible continuous equivariant endomorphisms of `T` and of the levels commute with the coefficient maps
`(π k)_*`. -/
theorem tate22_coeff_comm (φ : T →+[G] T) (hφ : Continuous φ) (φk : ∀ k, M k →+[G] M k)
    (hφk : ∀ k x, π k (φ x) = φk k (π k x)) (k : ℕ) (c : H1 G T) :
    explicitCoeff1 G T (π k) (hπ k) (explicitCoeff1 G T φ hφ c) =
      explicitCoeff1 G (M k) (φk k) continuous_of_discreteTopology (explicitCoeff1 G T (π k) (hπ k) c) := by
  have h1 := congrArg (fun f : H1 G T →+ H1 G (M k) => f c) (explicitCoeff1_comp G T φ (π k) hφ (hπ k))
  have h2 := congrArg (fun f : H1 G T →+ H1 G (M k) => f c)
    (explicitCoeff1_comp G T (π k) (φk k) (hπ k) continuous_of_discreteTopology)
  simp only [AddMonoidHom.comp_apply] at h1 h2
  rw [← h1, ← h2]
  exact congrArg (fun f : H1 G T →+ H1 G (M k) => f c)
    (explicitCoeff1_congr T (DistribMulActionHom.ext fun x => hφk k x) _ _)

/-- **Naturality of the comparison map in the coefficients** (PROVED). With `φ = a • ·` on `T` and on each level
(`G` acting `ℤ₂`-linearly) this is the `ℤ₂`-compatibility of `tate22H1Map`, stated without a module structure on `H¹`. -/
theorem tate22H1Map_coeff (φ : T →+[G] T) (hφ : Continuous φ) (φk : ∀ k, M k →+[G] M k)
    (hφk : ∀ k x, π k (φ x) = φk k (π k x)) (c : H1 G T) (k : ℕ) :
    ((tate22H1Map M t T π hπ hπt (explicitCoeff1 G T φ hφ c) : invLim (fun k => H1 G (M k)) (tate22Trans M t)) :
      ∀ k, H1 G (M k)) k =
      explicitCoeff1 G (M k) (φk k) continuous_of_discreteTopology
        (((tate22H1Map M t T π hπ hπt c : invLim (fun k => H1 G (M k)) (tate22Trans M t)) : ∀ k, H1 G (M k)) k) :=
  tate22_coeff_comm M T π hπ φ hφ φk hφk k c

/-- The transitions of the system of `1`-coboundaries, postcomposition with `t k`. -/
def tate22TransB (k : ℕ) : (d0 G (M (k + 1))).range →+ (d0 G (M k)).range :=
  AddMonoidHom.codRestrict ((AddMonoidHom.compLeft (t k).toAddMonoidHom G).comp (d0 G (M (k + 1))).range.subtype) _
    fun y => by
      obtain ⟨m, hm⟩ := AddMonoidHom.mem_range.1 y.2
      refine AddMonoidHom.mem_range.2 ⟨t k m, funext fun g => ?_⟩
      change d0 G (M k) (t k m) g = t k ((y : G → M (k + 1)) g)
      rw [← hm]
      exact (map_d0_apply (t k).toAddMonoidHom (fun g m => (t k).map_smul g m) m g).symm

variable {M t T π}

/-- **Surjectivity** (PROVED, no finiteness hypothesis). -/
theorem tate22H1Map_surjective (hsurj : ∀ k, Function.Surjective (t k))
    (hbij : Function.Bijective (tate22LimMap M t T π hπt))
    (hind : Topology.IsInducing (fun x : T => fun k => π k x)) :
    Function.Surjective (tate22H1Map M t T π hπ hπt) := by
  intro c
  have hcomp : ∀ k, tate22Trans M t k ((c : ∀ k, H1 G (M k)) (k + 1)) = (c : ∀ k, H1 G (M k)) k :=
    fun k => mem_invLim.1 c.2 k
  have step : ∀ k (z : Z1 G (M k)), (z : H1 G (M k)) = (c : ∀ k, H1 G (M k)) k →
      ∃ z' : Z1 G (M (k + 1)), (z' : H1 G (M (k + 1))) = (c : ∀ k, H1 G (M k)) (k + 1) ∧
        ∀ g, t k ((z' : G → M (k + 1)) g) = (z : G → M k) g := by
    intro k z hz
    obtain ⟨w, hw⟩ := QuotientAddGroup.mk_surjective ((c : ∀ k, H1 G (M k)) (k + 1))
    have h1 : ((cocyclesMap1 G (M (k + 1)) G (M k) (ContinuousMonoidHom.id G) (t k)
        continuous_of_discreteTopology (fun g m => (t k).map_smul g m) w : Z1 G (M k)) : H1 G (M k)) =
        (z : H1 G (M k)) := by
      rw [hz, ← hcomp k, ← hw]
      exact (explicitCoeff1_mk G (M (k + 1)) (t k) continuous_of_discreteTopology w).symm
    rw [H1pi_eq_iff] at h1
    obtain ⟨m, hm⟩ := AddMonoidHom.mem_range.1 h1
    obtain ⟨m', rfl⟩ := hsurj k m
    refine ⟨w - ⟨d0 G (M (k + 1)) m', B1_le_Z1 G (M (k + 1)) (d0_mem_B1 m')⟩, ?_, fun g => ?_⟩
    · rw [← hw, QuotientAddGroup.mk_sub, sub_eq_self]
      exact (H1pi_eq_zero_iff).2 (d0_mem_B1 m')
    · have hg : d0 G (M k) (t k m') g = t k ((w : G → M (k + 1)) g) - (z : G → M k) g := congrFun hm g
      have hd : t k (d0 G (M (k + 1)) m' g) = d0 G (M k) (t k m') g :=
        map_d0_apply (t k).toAddMonoidHom (fun g m => (t k).map_smul g m) m' g
      change t k ((w : G → M (k + 1)) g - d0 G (M (k + 1)) m' g) = (z : G → M k) g
      rw [map_sub, hd, hg]
      abel
  choose! F hF using step
  obtain ⟨w0, hw0⟩ := QuotientAddGroup.mk_surjective ((c : ∀ k, H1 G (M k)) 0)
  let w : ∀ k, Z1 G (M k) := fun k => Nat.rec (motive := fun k => Z1 G (M k)) w0 (fun k z => F k z) k
  have hcls : ∀ k, (w k : H1 G (M k)) = (c : ∀ k, H1 G (M k)) k := by
    intro k
    induction k with
    | zero => exact hw0
    | succ k ih => exact (hF k (w k) ih).1
  have hwc : ∀ k g, t k ((w (k + 1) : G → M (k + 1)) g) = (w k : G → M k) g :=
    fun k g => (hF k (w k) (hcls k)).2 g
  let e := Equiv.ofBijective _ hbij
  let zT : G → T := fun g => e.symm ⟨fun k => (w k : G → M k) g, mem_invLim.2 fun k => hwc k g⟩
  have hzT : ∀ g k, π k (zT g) = (w k : G → M k) g := fun g k =>
    congrArg (fun y : invLim M (tate22TransM M t) => (y : ∀ k, M k) k)
      (e.apply_symm_apply ⟨fun k => (w k : G → M k) g, mem_invLim.2 fun k => hwc k g⟩)
  have hcont : Continuous zT := by
    rw [hind.continuous_iff]
    refine continuous_pi fun k => ?_
    have hk : (fun g => π k (zT g)) = (w k : G → M k) := funext fun g => hzT g k
    change Continuous (fun g => π k (zT g))
    rw [hk]
    exact (mem_Z1_iff.1 (w k).2).1
  have hcoc : groupCohomology.IsCocycle₁ zT := by
    refine fun g h => ?_
    apply hbij.1
    apply Subtype.ext
    funext k
    rw [tate22LimMap_apply, tate22LimMap_apply, map_add, map_smul, hzT, hzT, hzT]
    exact (mem_Z1_iff.1 (w k).2).2 g h
  refine ⟨((⟨zT, mem_Z1_iff.2 ⟨hcont, hcoc⟩⟩ : Z1 G T) : H1 G T), ?_⟩
  apply Subtype.ext
  funext k
  rw [tate22H1Map_apply, explicitCoeff1_mk, ← hcls k]
  congr 1
  apply Subtype.ext
  funext g
  exact hzT g k

/-- **Injectivity** (PROVED, for finite levels: Tate's finiteness of `H⁰(G, M k) ⊆ M k`). -/
theorem tate22H1Map_injective (hbij : Function.Bijective (tate22LimMap M t T π hπt))
    (hfin : ∀ k, Finite (M k)) : Function.Injective (tate22H1Map M t T π hπ hπt) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective c
  have hlev : ∀ k, (fun g => π k ((z : G → T) g)) ∈ (d0 G (M k)).range := by
    intro k
    have h := congrArg (fun y : invLim (fun k => H1 G (M k)) (tate22Trans M t) => (y : ∀ k, H1 G (M k)) k) hc
    simp only [tate22H1Map_apply, AddSubgroup.coe_zero, Pi.zero_apply] at h
    rw [explicitCoeff1_mk] at h
    exact (H1pi_eq_zero_iff).1 h
  let y : ∀ k, (d0 G (M k)).range := fun k => ⟨fun g => π k ((z : G → T) g), hlev k⟩
  have hy : (y : ∀ k, (d0 G (M k)).range) ∈ invLim (fun k => (d0 G (M k)).range) (tate22TransB M t) :=
    mem_invLim.2 fun k => Subtype.ext (funext fun g => hπt k ((z : G → T) g))
  have hs : ∀ k (x : M (k + 1)), tate22TransB M t k ((d0 G (M (k + 1))).rangeRestrict x) =
      (d0 G (M k)).rangeRestrict (tate22TransM M t k x) := fun k x =>
    Subtype.ext (funext fun g => map_d0_apply (t k).toAddMonoidHom (fun g m => (t k).map_smul g m) x g)
  obtain ⟨x, hx⟩ := invLimMap_surjective (X := M) (t := tate22TransM M t)
    (fun k => (d0 G (M k)).rangeRestrict) hs (fun k => AddMonoidHom.rangeRestrict_surjective _) hfin ⟨y, hy⟩
  let e := Equiv.ofBijective _ hbij
  let m := e.symm x
  have hm : ∀ k, π k m = (x : ∀ k, M k) k := fun k =>
    congrArg (fun v : invLim M (tate22TransM M t) => (v : ∀ k, M k) k) (e.apply_symm_apply x)
  have hd : ∀ k g, d0 G (M k) ((x : ∀ k, M k) k) g = π k ((z : G → T) g) := fun k g =>
    congrFun (congrArg Subtype.val (congrArg (fun v : invLim _ _ => (v : ∀ k, (d0 G (M k)).range) k) hx)) g
  refine (H1pi_eq_zero_iff).2 (AddMonoidHom.mem_range.2 ⟨m, funext fun g => ?_⟩)
  apply hbij.1
  apply Subtype.ext
  funext k
  rw [tate22LimMap_apply, tate22LimMap_apply, d0_apply, map_sub, map_smul, hm, ← hd k g, d0_apply]

/-- **Tate 1976 (2.2) in degree one** (PROVED): `H¹(G, T) ≃ lim_k H¹(G, M k)` on the explicit model. -/
noncomputable def tate22H1 (hsurj : ∀ k, Function.Surjective (t k))
    (hbij : Function.Bijective (tate22LimMap M t T π hπt))
    (hind : Topology.IsInducing (fun x : T => fun k => π k x)) (hfin : ∀ k, Finite (M k)) :
    H1 G T ≃+ invLim (fun k => H1 G (M k)) (tate22Trans M t) :=
  AddEquiv.ofBijective (tate22H1Map M t T π hπ hπt)
    ⟨tate22H1Map_injective hπ hπt hbij hfin, tate22H1Map_surjective hπ hπt hsurj hbij hind⟩

theorem tate22H1_apply (hsurj : ∀ k, Function.Surjective (t k))
    (hbij : Function.Bijective (tate22LimMap M t T π hπt))
    (hind : Topology.IsInducing (fun x : T => fun k => π k x)) (hfin : ∀ k, Finite (M k)) (c : H1 G T) (k : ℕ) :
    ((tate22H1 hπ hπt hsurj hbij hind hfin c : invLim (fun k => H1 G (M k)) (tate22Trans M t)) :
      ∀ k, H1 G (M k)) k = explicitCoeff1 G T (π k) (hπ k) c :=
  rfl

end Core

section Canonical

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : ℕ → Type} [∀ k, AddCommGroup (M k)] [∀ k, TopologicalSpace (M k)] [∀ k, DiscreteTopology (M k)]
  [∀ k, IsTopologicalAddGroup (M k)] [∀ k, DistribMulAction G (M k)] [∀ k, ContinuousSMul G (M k)]
  {t : ∀ k, M (k + 1) →+[G] M k}
  {T : Type} [AddCommGroup T] [TopologicalSpace T] [IsTopologicalAddGroup T] [DistribMulAction G T]
  [ContinuousSMul G T]
  {π : ∀ k, T →+[G] M k} (hπ : ∀ k, Continuous (π k)) (hπt : ∀ k x, t k (π (k + 1) x) = π k x)

variable (t) in
/-- The transitions of the canonical finite levels, `coeffMap` of `t k`. -/
noncomputable abbrev tate22TransCont (k : ℕ) :
    continuousCohomology 1 (TauCeti.ofDiscreteModule ℤ G (M (k + 1))) →+
      continuousCohomology 1 (TauCeti.ofDiscreteModule ℤ G (M k)) :=
  (TauCeti.ContinuousCohomology.coeffMap
    (TauCeti.ofDiscreteModuleMap (t k).toAddMonoidHom.toIntLinearMap fun g m => map_smul (t k) g m)
      1).hom.toLinearMap.toAddMonoidHom

/-- **Tate 1976 (2.2) in degree one, with the finite levels in Mathlib's canonical form** (PROVED):
`H¹(G, T) ≃ lim_k continuousCohomology 1 (ofDiscreteModule ℤ G (M k))`. -/
noncomputable def tate22H1Cont (hsurj : ∀ k, Function.Surjective (t k))
    (hbij : Function.Bijective (tate22LimMap M t T π hπt))
    (hind : Topology.IsInducing (fun x : T => fun k => π k x)) (hfin : ∀ k, Finite (M k)) :
    H1 G T ≃+ invLim (fun k => continuousCohomology 1 (TauCeti.ofDiscreteModule ℤ G (M k))) (tate22TransCont t) :=
  (tate22H1 hπ hπt hsurj hbij hind hfin).trans
    (invLimAddEquiv (fun k => explicitH1AddEquivContinuousCohomology G (M k)) fun k x =>
      explicitH1AddEquivContinuousCohomology_coeffMap G (M (k + 1)) (M k) (t k) x)

theorem tate22H1Cont_apply (hsurj : ∀ k, Function.Surjective (t k))
    (hbij : Function.Bijective (tate22LimMap M t T π hπt))
    (hind : Topology.IsInducing (fun x : T => fun k => π k x)) (hfin : ∀ k, Finite (M k)) (c : H1 G T) (k : ℕ) :
    ((tate22H1Cont hπ hπt hsurj hbij hind hfin c :
      invLim (fun k => continuousCohomology 1 (TauCeti.ofDiscreteModule ℤ G (M k))) (tate22TransCont t)) :
        ∀ k, continuousCohomology 1 (TauCeti.ofDiscreteModule ℤ G (M k))) k =
      explicitH1AddEquivContinuousCohomology G (M k) (explicitCoeff1 G T (π k) (hπ k) c) :=
  rfl

/-- Naturality in the coefficients, canonical finite levels (PROVED). -/
theorem tate22H1Cont_coeff (hsurj : ∀ k, Function.Surjective (t k))
    (hbij : Function.Bijective (tate22LimMap M t T π hπt))
    (hind : Topology.IsInducing (fun x : T => fun k => π k x)) (hfin : ∀ k, Finite (M k))
    (φ : T →+[G] T) (hφ : Continuous φ) (φk : ∀ k, M k →+[G] M k) (hφk : ∀ k x, π k (φ x) = φk k (π k x))
    (c : H1 G T) (k : ℕ) :
    ((tate22H1Cont hπ hπt hsurj hbij hind hfin (explicitCoeff1 G T φ hφ c) :
      invLim (fun k => continuousCohomology 1 (TauCeti.ofDiscreteModule ℤ G (M k))) (tate22TransCont t)) :
        ∀ k, continuousCohomology 1 (TauCeti.ofDiscreteModule ℤ G (M k))) k =
      TauCeti.ContinuousCohomology.coeffMap
        (TauCeti.ofDiscreteModuleMap (φk k).toAddMonoidHom.toIntLinearMap fun g m => map_smul (φk k) g m) 1
        (((tate22H1Cont hπ hπt hsurj hbij hind hfin c :
          invLim (fun k => continuousCohomology 1 (TauCeti.ofDiscreteModule ℤ G (M k))) (tate22TransCont t)) :
            ∀ k, continuousCohomology 1 (TauCeti.ofDiscreteModule ℤ G (M k))) k) := by
  rw [tate22H1Cont_apply, tate22H1Cont_apply, explicitH1AddEquivContinuousCohomology_coeffMap,
    tate22_coeff_comm M T π hπ φ hφ φk hφk k c]

end Canonical

section LatticeAlg

open IsLocalRing

variable {T : Type} [AddCommGroup T] [Module ℤ_[2] T]

/-- In `ℤ₂` itself, `𝔪ⁿ • ⊤ = 𝔪ⁿ`. -/
theorem tate22_mem_smul_top_self (n : ℕ) (r : ℤ_[2]) :
    r ∈ (maximalIdeal ℤ_[2] ^ n • ⊤ : Submodule ℤ_[2] ℤ_[2]) ↔ r ∈ maximalIdeal ℤ_[2] ^ n := by
  rw [Ideal.smul_eq_mul, Ideal.mul_top]

/-- `𝔪ⁿ T = 2ⁿ T`. -/
theorem tate22_mem_smul_top_iff_two_pow (n : ℕ) (x : T) :
    x ∈ (maximalIdeal ℤ_[2] ^ n • ⊤ : Submodule ℤ_[2] T) ↔ ∃ y : T, (2 : ℤ_[2]) ^ n • y = x := by
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  simp only [Submodule.mem_top, true_and, Nat.cast_ofNat]

/-- Membership in `𝔪ⁿ T` is read off the coordinates in a basis. -/
theorem tate22_mem_smul_top_iff_repr {ι : Type} [Fintype ι] (b : Module.Basis ι ℤ_[2] T) (n : ℕ) (x : T) :
    x ∈ (maximalIdeal ℤ_[2] ^ n • ⊤ : Submodule ℤ_[2] T) ↔ ∀ i, b.repr x i ∈ maximalIdeal ℤ_[2] ^ n := by
  constructor
  · intro hx i
    have h := Submodule.mem_map_of_mem (f := b.coord i) hx
    rw [Submodule.map_smul''] at h
    have h2 : b.coord i x ∈ (maximalIdeal ℤ_[2] ^ n • ⊤ : Submodule ℤ_[2] ℤ_[2]) :=
      Submodule.smul_mono le_rfl le_top h
    rw [← Module.Basis.coord_apply]
    exact (tate22_mem_smul_top_self n _).1 h2
  · intro hx
    rw [← b.sum_repr x]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (hx i) Submodule.mem_top

/-- **A finite free `ℤ₂`-module is `𝔪`-adically precomplete** (PROVED, from `ℤ₂`'s completeness through a basis). -/
theorem tate22_isPrecomplete [Module.Free ℤ_[2] T] [Module.Finite ℤ_[2] T] :
    IsPrecomplete (maximalIdeal ℤ_[2]) T := by
  classical
  let b := Module.Free.chooseBasis ℤ_[2] T
  refine ⟨fun f hf => ?_⟩
  have hc : ∀ i, ∃ L : ℤ_[2], ∀ n,
      b.repr (f n) i ≡ L [SMOD (maximalIdeal ℤ_[2] ^ n • ⊤ : Submodule ℤ_[2] ℤ_[2])] := by
    intro i
    refine IsPrecomplete.prec inferInstance (f := fun n => b.repr (f n) i) fun {m n} hmn => ?_
    change b.repr (f m) i ≡ b.repr (f n) i [SMOD (maximalIdeal ℤ_[2] ^ m • ⊤ : Submodule ℤ_[2] ℤ_[2])]
    rw [SModEq.sub_mem, tate22_mem_smul_top_self, ← Finsupp.sub_apply, ← map_sub]
    exact (tate22_mem_smul_top_iff_repr b m _).1 (SModEq.sub_mem.1 (hf hmn)) i
  choose L hL using hc
  have hrepr : ∀ i, b.repr (b.equivFun.symm L) i = L i := fun i => congrFun (b.equivFun.apply_symm_apply L) i
  refine ⟨b.equivFun.symm L, fun n => ?_⟩
  rw [SModEq.sub_mem, tate22_mem_smul_top_iff_repr b]
  intro i
  rw [map_sub, Finsupp.sub_apply, hrepr]
  exact (tate22_mem_smul_top_self n _).1 (SModEq.sub_mem.1 (hL i n))

variable {G : Type} [Group G] {M : ℕ → Type} [∀ k, AddCommGroup (M k)] [∀ k, DistribMulAction G (M k)]
  {t : ∀ k, M (k + 1) →+[G] M k} [DistribMulAction G T] {π : ∀ k, T →+[G] M k}
  (hπt : ∀ k x, t k (π (k + 1) x) = π k x)

/-- **`T = lim_k M k` for finite free `T`** (PROVED): the levels are surjective with kernels `𝔪ᵏ T`. -/
theorem tate22LimMap_bijective_of_free [Module.Free ℤ_[2] T] [Module.Finite ℤ_[2] T]
    (hsurjπ : ∀ k, Function.Surjective (π k))
    (hker : ∀ k x, π k x = 0 ↔ x ∈ (maximalIdeal ℤ_[2] ^ k • ⊤ : Submodule ℤ_[2] T)) :
    Function.Bijective (tate22LimMap M t T π hπt) := by
  have hmono : ∀ {m n : ℕ}, m ≤ n → ∀ x, π n x = 0 → π m x = 0 := fun {m n} hmn x hx =>
    (hker m x).2 (Submodule.smul_mono_left (Ideal.pow_le_pow_right hmn) ((hker n x).1 hx))
  refine ⟨?_, fun y => ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    refine IsHausdorff.haus inferInstance x fun n => SModEq.zero.2 ((hker n x).1 ?_)
    exact congrArg (fun v : invLim M (tate22TransM M t) => (v : ∀ k, M k) n) hx
  · choose x hx using fun k => hsurjπ k ((y : ∀ k, M k) k)
    have hlev : ∀ m n, m ≤ n → π m (x n) = (y : ∀ k, M k) m := by
      intro m n hmn
      induction n, hmn using Nat.le_induction with
      | base => exact hx m
      | succ n hmn ih =>
        have hn : π n (x (n + 1) - x n) = 0 := by
          rw [map_sub, ← hπt n (x (n + 1)), hx (n + 1), hx n, sub_eq_zero]
          exact mem_invLim.1 y.2 n
        have h := hmono hmn _ hn
        rw [map_sub, sub_eq_zero] at h
        rw [h, ih]
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (tate22_isPrecomplete (T := T)) (f := x) fun {m n} hmn => by
      rw [SModEq.sub_mem]
      refine (hker m _).1 ?_
      rw [map_sub, hlev m m le_rfl, hlev m n hmn, sub_self]
    refine ⟨L, Subtype.ext (funext fun n => ?_)⟩
    have h := (hker n _).2 (SModEq.sub_mem.1 (hL n))
    rw [map_sub, sub_eq_zero] at h
    rw [tate22LimMap_apply, ← h, hlev n n le_rfl]

end LatticeAlg

section LatticeTop

open IsLocalRing

/-- In `ℤ₂`, `𝔪ⁿ` is the closed ball of radius `2⁻ⁿ`. -/
theorem tate22_mem_pow_iff_norm (n : ℕ) (r : ℤ_[2]) :
    r ∈ maximalIdeal ℤ_[2] ^ n ↔ ‖r‖ ≤ ((2 : ℕ) : ℝ) ^ (-(n : ℤ)) := by
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow, PadicInt.norm_le_pow_iff_mem_span_pow]

variable {G : Type} [Group G] {M : ℕ → Type} [∀ k, AddCommGroup (M k)] [∀ k, DistribMulAction G (M k)]
  [∀ k, TopologicalSpace (M k)] [∀ k, DiscreteTopology (M k)]
  {T : Type} [AddCommGroup T] [Module ℤ_[2] T] [DistribMulAction G T] [TopologicalSpace T] [IsTopologicalAddGroup T]
  [IsModuleTopology ℤ_[2] T] {π : ∀ k, T →+[G] M k}

/-- **The topology of a finite free `T` is induced by the levels** (PROVED): the kernels `𝔪ᵏ T` are open and form a basis
of neighbourhoods of `0`. -/
theorem tate22_isInducing_of_free [Module.Free ℤ_[2] T] [Module.Finite ℤ_[2] T]
    (hker : ∀ k x, π k x = 0 ↔ x ∈ (maximalIdeal ℤ_[2] ^ k • ⊤ : Submodule ℤ_[2] T)) :
    Topology.IsInducing (fun x : T => fun k => π k x) := by
  classical
  let b := Module.Free.chooseBasis ℤ_[2] T
  let e := b.equivFun
  have he : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  have he' : Continuous e.symm := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
  let H : T ≃ₜ (Module.Free.ChooseBasisIndex ℤ_[2] T → ℤ_[2]) :=
    { e.toEquiv with continuous_toFun := he, continuous_invFun := he' }
  have hU : ∀ n : ℕ, ((maximalIdeal ℤ_[2] ^ n • ⊤ : Submodule ℤ_[2] T) : Set T) =
      H ⁻¹' (Set.univ.pi fun _ => Metric.closedBall (0 : ℤ_[2]) (((2 : ℕ) : ℝ) ^ (-(n : ℤ)))) := by
    intro n
    ext y
    rw [SetLike.mem_coe, tate22_mem_smul_top_iff_repr b, Set.mem_preimage, Set.mem_univ_pi]
    exact forall_congr' fun i => (tate22_mem_pow_iff_norm n _).trans mem_closedBall_zero_iff.symm
  have hopen : ∀ n, IsOpen ((maximalIdeal ℤ_[2] ^ n • ⊤ : Submodule ℤ_[2] T) : Set T) := by
    intro n
    rw [hU n]
    exact (isOpen_set_pi Set.finite_univ fun i _ =>
      IsUltrametricDist.isOpen_closedBall (0 : ℤ_[2]) (ne_of_gt (by positivity))).preimage H.continuous
  have hbasis : ∀ s ∈ nhds (0 : T), ∃ n, ((maximalIdeal ℤ_[2] ^ n • ⊤ : Submodule ℤ_[2] T) : Set T) ⊆ s := by
    intro s hs
    have hs' : H '' s ∈ nhds (0 : Module.Free.ChooseBasisIndex ℤ_[2] T → ℤ_[2]) := by
      have h := H.isOpenMap.image_mem_nhds hs
      rwa [show H 0 = 0 from map_zero e] at h
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hs'
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2⁻¹ : ℝ) < 1)
    refine ⟨n, fun y hy => ?_⟩
    have hyW : H y ∈ Metric.ball (0 : Module.Free.ChooseBasisIndex ℤ_[2] T → ℤ_[2]) ε := by
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro i
      rw [Pi.zero_apply, dist_zero_right]
      have h1 : ‖H y i‖ ≤ ((2 : ℕ) : ℝ) ^ (-(n : ℤ)) :=
        (tate22_mem_pow_iff_norm n _).1 ((tate22_mem_smul_top_iff_repr b n y).1 hy i)
      have h2 : ((2 : ℕ) : ℝ) ^ (-(n : ℤ)) = (2⁻¹ : ℝ) ^ n := by
        rw [zpow_neg, zpow_natCast, inv_pow]
        norm_num
      exact lt_of_le_of_lt (h1.trans h2.le) hn
    obtain ⟨z, hz, hzy⟩ := hball hyW
    rw [← H.injective hzy]
    exact hz
  have hπc : ∀ k, Continuous (π k) := fun k => continuous_discrete_rng.2 fun m => by
    rw [isOpen_iff_mem_nhds]
    intro x0 hx0
    have hO : {y : T | y - x0 ∈ ((maximalIdeal ℤ_[2] ^ k • ⊤ : Submodule ℤ_[2] T) : Set T)} ∈ nhds x0 :=
      ((hopen k).preimage (continuous_id.sub continuous_const)).mem_nhds (by
        change x0 - x0 ∈ (maximalIdeal ℤ_[2] ^ k • ⊤ : Submodule ℤ_[2] T)
        rw [sub_self]
        exact zero_mem _)
    refine Filter.mem_of_superset hO fun y hy => ?_
    have h := (hker k _).2 hy
    rw [map_sub, sub_eq_zero] at h
    exact h.trans hx0
  have hcont : Continuous (fun x : T => fun k => π k x) := continuous_pi fun k => hπc k
  rw [Topology.isInducing_iff_nhds]
  intro x
  refine le_antisymm (hcont.tendsto x).le_comap fun s hs => ?_
  rw [Filter.mem_comap]
  have hxc : Continuous (fun y : T => x + y) := continuous_const.add continuous_id
  have hs0 : (fun y => x + y) ⁻¹' s ∈ nhds (0 : T) :=
    hxc.continuousAt.preimage_mem_nhds (by simp only [add_zero]; exact hs)
  obtain ⟨n, hn⟩ := hbasis _ hs0
  refine ⟨(fun v : ∀ k, M k => v n) ⁻¹' {π n x},
    ((isOpen_discrete {π n x}).preimage (continuous_apply n)).mem_nhds (Set.mem_singleton (π n x)), fun y hy => ?_⟩
  have h : π n (y - x) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact hy
  have h2 : x + (y - x) ∈ s := hn ((hker n _).1 h)
  rwa [add_sub_cancel] at h2

/-- The levels of a finite free `T` are continuous. -/
theorem tate22_continuous_of_free [Module.Free ℤ_[2] T] [Module.Finite ℤ_[2] T]
    (hker : ∀ k x, π k x = 0 ↔ x ∈ (maximalIdeal ℤ_[2] ^ k • ⊤ : Submodule ℤ_[2] T)) (k : ℕ) :
    Continuous (π k) :=
  (continuous_apply k).comp (tate22_isInducing_of_free hker).continuous

end LatticeTop

section LatticeH1

open IsLocalRing

variable {G : Type} [Group G] [TopologicalSpace G]
  {M : ℕ → Type} [∀ k, AddCommGroup (M k)] [∀ k, TopologicalSpace (M k)] [∀ k, DiscreteTopology (M k)]
  [∀ k, IsTopologicalAddGroup (M k)] [∀ k, DistribMulAction G (M k)] [∀ k, ContinuousSMul G (M k)]
  {t : ∀ k, M (k + 1) →+[G] M k}
  {T : Type} [AddCommGroup T] [TopologicalSpace T] [IsTopologicalAddGroup T] [DistribMulAction G T]
  [ContinuousSMul G T] [Module ℤ_[2] T] [Module.Free ℤ_[2] T] [Module.Finite ℤ_[2] T] [IsModuleTopology ℤ_[2] T]
  {π : ∀ k, T →+[G] M k} (hπt : ∀ k x, t k (π (k + 1) x) = π k x)
  (hsurjπ : ∀ k, Function.Surjective (π k))
  (hker : ∀ k x, π k x = 0 ↔ x ∈ (maximalIdeal ℤ_[2] ^ k • ⊤ : Submodule ℤ_[2] T))

/-- **Tate 1976 (2.2) in degree one for a finite free `ℤ₂`-module** (PROVED): for finite levels `M k = T/2ᵏT`,
`H¹(G, T) ≃ lim_k H¹(G, M k)` on the explicit model. -/
noncomputable def tate22H1Free (hfin : ∀ k, Finite (M k)) :
    H1 G T ≃+ invLim (fun k => H1 G (M k)) (tate22Trans M t) :=
  tate22H1 (tate22_continuous_of_free hker) hπt (tate22_trans_surjective M t T π hπt hsurjπ)
    (tate22LimMap_bijective_of_free hπt hsurjπ hker) (tate22_isInducing_of_free hker) hfin

theorem tate22H1Free_apply (hfin : ∀ k, Finite (M k)) (c : H1 G T) (k : ℕ) :
    ((tate22H1Free hπt hsurjπ hker hfin c : invLim (fun k => H1 G (M k)) (tate22Trans M t)) : ∀ k, H1 G (M k)) k =
      explicitCoeff1 G T (π k) (tate22_continuous_of_free hker k) c :=
  rfl

/-- **Tate 1976 (2.2) in degree one for a finite free `ℤ₂`-module, canonical finite levels** (PROVED). -/
noncomputable def tate22H1FreeCont [IsTopologicalGroup G] (hfin : ∀ k, Finite (M k)) :
    H1 G T ≃+ invLim (fun k => continuousCohomology 1 (TauCeti.ofDiscreteModule ℤ G (M k))) (tate22TransCont t) :=
  tate22H1Cont (tate22_continuous_of_free hker) hπt (tate22_trans_surjective M t T π hπt hsurjπ)
    (tate22LimMap_bijective_of_free hπt hsurjπ hker) (tate22_isInducing_of_free hker) hfin

theorem tate22H1FreeCont_apply [IsTopologicalGroup G] (hfin : ∀ k, Finite (M k)) (c : H1 G T) (k : ℕ) :
    ((tate22H1FreeCont hπt hsurjπ hker hfin c :
      invLim (fun k => continuousCohomology 1 (TauCeti.ofDiscreteModule ℤ G (M k))) (tate22TransCont t)) :
        ∀ k, continuousCohomology 1 (TauCeti.ofDiscreteModule ℤ G (M k))) k =
      explicitH1AddEquivContinuousCohomology G (M k) (explicitCoeff1 G T (π k) (tate22_continuous_of_free hker k) c) :=
  rfl

end LatticeH1

end ZInQ.Contrib.Tate22
