import ZInQKernel.Contrib.OneProof.Ms7Mx.Q2.InflLift

/-!
# Q2′, part 12: base change of continuous cochains with profinite coefficients

The identification `Rz s ⊗_{ℤ₂} Cⁿ_cont(G, T) ≅ Cⁿ_cont(G, T/2^s T)`, `b ⊗ f ↦ b • (q ∘ f)`, for a
compact Hausdorff `ℤ₂`-module `T` without `2`-torsion and a continuous `ℤ₂`-semilinear surjection
`q : T → N` onto a discrete `Rz s`-module with kernel `2^s T` (so `N ≅ T/2^s T`). The map is
`natLiftF` of `inflAdd (id) q` (`InflLift.lean`).

* `profiniteCochainBaseChange` (PROVED): the map is bijective in every degree `n : ℕ`.

The statement was first a row (rated LEAF by a reader, with this elementary proof).
It is now proved, with the hypotheses the proof does
not use dropped: `G` compact, Hausdorff, totally disconnected; `T` totally disconnected; `T` a
topological group.

Proof sketch.
* `Rz s ⊗_{ℤ₂} M = M/2^s M`: every element is `1 ⊗ f`.
* Injective: `q ∘ f = 0` gives `f = 2^s • g`. `g` is continuous because `t ↦ 2^s • t` is a closed
  embedding (continuous and injective from compact `T` into Hausdorff `T`). Then
  `1 ⊗ f = 2^s ⊗ g = 0`.
* Surjective: a continuous `F : Gⁿ → N` (`N` discrete) lifts along any set-theoretic section of `q`.

Fidelity notes.
* The statement is degreewise. With `G`-equivariant `q`, the components commute with the
  differentials (`inflC_d`), so `inflLiftHom (id) q` is an isomorphism of complexes.
* At the consumer the instances are as follows.
  * `G = G_{K,S₀(s)}`, `T` the Tate module restricted along inflation.
  * Or `G = G_{K_v}`, `T` restricted along `locMap`.
  * `q = θ`.
* The consumer must supply: compactness and Hausdorffness of the `ResMod` synonyms, the
  surjectivity of `projLev`, and the bijectivity of `θ` on `T/2^s T`.

Kind: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.Q2

open ZInQ.Contrib.OneProof.MsHeegnerStages (Rz)
open ZInQ.Manuscript.RC.SelmerComplex (contCochains)
open TensorProduct

/-- `2^k • t = 0 → t = 0` without `2`-torsion. PROVED. -/
theorem two_pow_smul_eq_zero {T : Type} [AddCommGroup T] [Module ℤ_[2] T]
    (htf : ∀ t : T, (2 : ℤ_[2]) • t = 0 → t = 0) :
    ∀ (k : ℕ) (t : T), (2 : ℤ_[2]) ^ k • t = 0 → t = 0
  | 0, t, h => by rwa [pow_zero, one_smul] at h
  | k + 1, t, h => by
    rw [pow_succ', mul_smul] at h
    exact two_pow_smul_eq_zero htf k t (htf _ h)

/-- **Base change of continuous cochains with profinite coefficients.** For a topological group
`G`, a compact Hausdorff `ℤ₂`-module `T` without `2`-torsion (continuous `G`-action), and a
continuous `ℤ₂`-semilinear surjection `q : T → N` onto a discrete `Rz s`-module with kernel
`2^s T`, the map `Rz s ⊗_{ℤ₂} Cⁿ_cont(G, T) → Cⁿ_cont(G, N)`, `b ⊗ f ↦ b • (q ∘ f)`, is
bijective. PROVED. -/
theorem profiniteCochainBaseChange (s : ℕ) {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G]
    {T : Type} [AddCommGroup T] [Module ℤ_[2] T] [DistribMulAction G T] [SMulCommClass G ℤ_[2] T]
    [TopologicalSpace T] [ContinuousAdd T] [ContinuousConstSMul ℤ_[2] T] [ContinuousSMul G T]
    [CompactSpace T] [T2Space T]
    {N : Type} [AddCommGroup N] [Module (Rz s) N] [DistribMulAction G N]
    [SMulCommClass G (Rz s) N] [TopologicalSpace N] [DiscreteTopology N] [ContinuousAdd N]
    [ContinuousConstSMul (Rz s) N] [ContinuousSMul G N]
    (q : T →+ N) (hqc : Continuous q)
    (hqa : ∀ (c : ℤ_[2]) (t : T), q (c • t) = algebraMap ℤ_[2] (Rz s) c • q t)
    (htf : ∀ t : T, (2 : ℤ_[2]) • t = 0 → t = 0) (hsurj : Function.Surjective q)
    (hker : ∀ t : T, q t = 0 ↔ ∃ u : T, t = (2 : ℤ_[2]) ^ s • u) (n : ℕ) :
    Function.Bijective
      (natLiftF (B := Rz s) (fun m => inflAdd (ContinuousMonoidHom.id G) q hqc m)
        (fun m c _ => inflC_smul (ContinuousMonoidHom.id G) q hqc hqa m c _) n) := by
  have hΦt : ∀ (b : Rz s) (f : (contCochains ℤ_[2] G T).X n),
      natLiftF (B := Rz s) (fun m => inflAdd (ContinuousMonoidHom.id G) q hqc m)
        (fun m c _ => inflC_smul (ContinuousMonoidHom.id G) q hqc hqa m c _) n (b ⊗ₜ f) =
      b • inflAdd (ContinuousMonoidHom.id G) q hqc n f := fun b f => natLiftF_tmul _ _ n b f
  have hone : ∀ z : Rz s ⊗[ℤ_[2]] (contCochains ℤ_[2] G T).X n,
      ∃ f, z = (1 : Rz s) ⊗ₜ[ℤ_[2]] f := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul b f =>
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective b
      refine ⟨c • f, ?_⟩
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      rfl
    | add x y hx hy =>
      obtain ⟨f, rfl⟩ := hx
      obtain ⟨g, rfl⟩ := hy
      exact ⟨f + g, (TensorProduct.tmul_add _ _ _).symm⟩
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨f, rfl⟩ := hone z
    rw [hΦt, one_smul] at hz
    have hpt : ∀ x : Fin n → G, q (f.1 x) = 0 := fun x =>
      congrArg (fun F : (contCochains (Rz s) G N).X n => F.1 x) hz
    let m : T → T := fun t => (2 : ℤ_[2]) ^ s • t
    have hm : Topology.IsClosedEmbedding m := by
      refine (continuous_const_smul _).isClosedEmbedding fun a b hab => ?_
      have h0 : (2 : ℤ_[2]) ^ s • (a - b) = 0 := by
        rw [smul_sub]
        exact sub_eq_zero.2 hab
      exact sub_eq_zero.1 (two_pow_smul_eq_zero htf s _ h0)
    have hex : ∀ x : Fin n → G, ∃ u : T, f.1 x = m u := fun x => (hker _).1 (hpt x)
    let g : (Fin n → G) → T := fun x => Classical.choose (hex x)
    have hg : ∀ x, m (g x) = f.1 x := fun x => (Classical.choose_spec (hex x)).symm
    have hgc : Continuous g := by
      refine hm.isEmbedding.continuous_iff.2 ?_
      have e : m ∘ g = f.1 := funext hg
      rw [e]
      exact f.2
    have hfg : f = (2 : ℤ_[2]) ^ s • (⟨g, hgc⟩ : (contCochains ℤ_[2] G T).X n) :=
      Subtype.ext (funext fun x => (hg x).symm)
    have h2 : (2 : ℤ_[2]) ^ s • (1 : Rz s) = 0 := by
      rw [Algebra.smul_def, mul_one]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
    rw [hfg]
    exact (TensorProduct.smul_tmul _ _ _).symm.trans
      ((congrArg (fun r : Rz s => r ⊗ₜ[ℤ_[2]] (⟨g, hgc⟩ : (contCochains ℤ_[2] G T).X n)) h2).trans
        (TensorProduct.zero_tmul _ _))
  · intro F
    have hσ : ∀ y, q (Function.surjInv hsurj y) = y := Function.surjInv_eq hsurj
    have hcont : Continuous (fun x => Function.surjInv hsurj (F.1 x)) :=
      (continuous_of_discreteTopology (f := Function.surjInv hsurj)).comp F.2
    refine ⟨(1 : Rz s) ⊗ₜ[ℤ_[2]]
      (⟨fun x => Function.surjInv hsurj (F.1 x), hcont⟩ : (contCochains ℤ_[2] G T).X n), ?_⟩
    exact (hΦt 1 _).trans ((one_smul _ _).trans (Subtype.ext (funext fun x => hσ _)))

end ZInQ.Contrib.OneProof.Ms7Mx.Q2
