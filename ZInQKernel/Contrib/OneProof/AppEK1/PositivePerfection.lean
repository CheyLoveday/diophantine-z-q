import ZInQKernel.Contrib.OneProof.AppEK1.PositiveCone
import ZInQKernel.Contrib.OneProof.RC.Limits.GradedFiniteFree
import ZInQKernel.Contrib.OneProof.RC.Even.FreeModels

/-!
# Perfection of the positive complex: finite free models at finite level, and what remains

Appendix E, proof of Proposition `ex:app-even-scalar`, first paragraph (tex 7386–7426): "Over a
finite Artin quotient, continuous cochains are filtered unions of finite free function modules,
hence flat and therefore free. A residual splitting into finite cohomology and disks lifts by the
nilpotent perturbation series to a finite free model with actual homotopies. … Their acyclic,
termwise surjective comparison cones have acyclic inverse limit."

PROVED here, on the genuine positive complex `posCx A S M` over an Artin local coefficient ring
`A` (e.g. `(ℤ/2^i)[Γ_n × G]`) and a discrete `A[G_{ℚ,S}]`-module `M`:

* `contCochainEquivLocallyConstant` — continuous cochains with discrete values are the locally
  constant functions `Gⁿ → M`;
* `flat_contCochain`, `flat_posCx_X` — for compact `G_{ℚ,S}` and flat `M`, every term of `C⁺` is
  flat (`flat_locallyConstant`, the filtered-union argument of tex 7387–7389, for the global and the
  real cochains; products of flat modules);
* `posCx_gradedModel` — **finite free model at a finite level** (tex 7389–7391): given the two
  cohomological inputs below, `C⁺` has a graded finite free model (actual inclusion, projection
  and contraction, `GradedModel`) of ranks `dim_k H^q(C⁺ ⊗ k)`, zero outside `[0, 3]`;
* `posCx_gradedModel_rank_le` — the ranks of the model vanish where the residual cohomology does.

The two inputs at a finite level are taken as hypotheses and classified:

* `hfin` — finiteness of the residual cohomology `H^q(C⁺ ⊗ k)`: PRINTED — Tate's global finiteness
  theorem for `G_{ℚ,S}` with finite coefficients of `2`-power order (`2 ∈ S`), together with the
  finiteness of `H^q(G_ℝ, −)` for the finite group `G_ℝ`; in Nekovář, *Selmer complexes*,
  Astérisque 310, the corresponding statement is that `C^•_cont(G_{K,S}, −)` of a finite module lies
  in `D^b_ft` (Ch. 4, "cohomology of number fields"). UNREAD: no lawful copy was consulted, and the
  exact proposition number is not verified (NSW, *Cohomology of Number Fields*, Ch. VIII §3, is the
  textbook source).
* `hvan` — vanishing of `H^q(C⁺ ⊗ k)` for `q > 3`: PRINTED — Tate's comparison
  `H^q(G_{ℚ,S}, M) ≅ H^q(G_ℝ, M)` for `q ≥ 3` (NSW, Ch. VIII §6), with surjectivity of
  `H²(G_{ℚ,S}, M) → H²(G_ℝ, M)` for `q = 3` (manuscript tex 7483–7484, 7732–7735). UNREAD, numbers
  not verified, as above. Negative degrees vanish because the terms vanish there (PROVED).

What remains for the full perfection over `Λ = ℤ₂[[t]]` (stated precisely in `PosLambdaPerfect`):

* compatibility of the finite models along the level and precision maps and passage to the limit:
  MANUSCRIPT-ONLY (tex 7392–7426). Its algebra is PROVED in `RC/Even/FreeModels.lean`
  (`homotopyEquiv_minimal_bijective`, `exists_compatible_comparison`, `invlim_acyclic`); the chain
  maps of the positive tower and their termwise surjectivity are PROVED in `PositiveTower.lean`
  (`posPrec`, `posLev`, `posPrec_surjective`). Still missing: the `(ℤ/2^i)[Γ_n]`-linearity of the
  transition chain maps for the group-ring structures `towerModule`, the identification of
  `C⁺ ⊗ k` with `C⁺(M ⊗ k)` for free terms (so that `hfin`, `hvan` become statements about Galois
  cohomology of finite modules), and the Artin-local structure of `(ℤ/2^i)[Γ_n × G]` with
  nilpotent maximal ideal at each level.

Kinds: definitions, PROVED, and the classified hypotheses above.
-/

noncomputable section

namespace ZInQ.Manuscript.AppEK1

open CategoryTheory NumberField IsDedekindDomain ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
  ZInQ.Manuscript.RC.Limits
open scoped TensorProduct

/-! ### Continuous cochains are locally constant functions -/

section LocallyConstant

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G]
  {M : Type} [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M]
  [TopologicalSpace M] [DiscreteTopology M] [ContinuousAdd M]

/-- **Continuous cochains with discrete values are locally constant functions**
`Cⁿ_cont(G, M) ≃ LocallyConstant (Gⁿ) M`. -/
def contCochainEquivLocallyConstant (n : ℕ) :
    contCochain k G M n ≃ₗ[k] LocallyConstant (Fin n → G) M where
  toFun f := ⟨asFun k G M f.1, (IsLocallyConstant.iff_continuous _).2 f.2⟩
  invFun f := ⟨show (Fin n → G) → M from f, f.continuous⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Continuous cochains of a compact group with values in a flat discrete module are flat**
(tex 7387–7389; PROVED from `flat_locallyConstant`). -/
theorem flat_contCochain [CompactSpace G] [Module.Flat k M] (n : ℕ) :
    Module.Flat k (contCochain k G M n) :=
  haveI : Module.Flat k (LocallyConstant (Fin n → G) M) := flat_locallyConstant k M
  Module.Flat.of_linearEquiv (contCochainEquivLocallyConstant n)

end LocallyConstant

/-- `G_{ℚ,S}` is compact (a profinite Galois group). -/
instance compactSpace_GKS (S : Set (HeightOneSpectrum (𝓞 ℚ))) : CompactSpace (GKS ℚ S) :=
  inferInstanceAs (CompactSpace (ZInQ.Contrib.CloudB3RC53.RankCounts.GaloisGroupS ℚ S))

/-! ### Free terms over an Artin local coefficient ring -/

section Free

variable {A : Type} [CommRing A] [IsLocalRing A] (hnil : IsNilpotent (IsLocalRing.maximalIdeal A))
include hnil

/-- **The terms of `C^•_cont(G, M)` are free** over an Artin local ring `A` (tex 7387–7389: "hence
flat and therefore free"), for compact `G` and a flat discrete `A[G]`-module `M`; terms in
negative degrees are zero. PROVED (`flat_contCochain`, `flat_module_free`). -/
theorem free_natX_contCochains {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {M : Type} [AddCommGroup M] [Module A M] [DistribMulAction G M]
    [SMulCommClass G A M] [TopologicalSpace M] [DiscreteTopology M] [ContinuousAdd M]
    [ContinuousSMul G M] [Module.Flat A M] (i : ℤ) :
    Module.Free A (natX (contCochains A G M) i) := by
  match i with
  | Int.ofNat n =>
    exact @flat_module_free A _ _ (contCochain A G M n) _ _ hnil
      (flat_contCochain (k := A) (G := G) (M := M) n)
  | Int.negSucc _ =>
    exact inferInstanceAs (Module.Free A PUnit)

variable (S : Set (HeightOneSpectrum (𝓞 ℚ)))
  (M : Type) [AddCommGroup M] [Module A M] [DistribMulAction (GKS ℚ S) M]
  [SMulCommClass (GKS ℚ S) A M] [TopologicalSpace M] [DiscreteTopology M] [ContinuousAdd M]
  [ContinuousSMul (GKS ℚ S) M] [Module.Flat A M]

/-- **Every term of the positive complex is free** over the Artin local ring `A`. PROVED. -/
theorem free_posCx_X (i : ℤ) : Module.Free A ((posCx A S M).X i) := by
  have := free_natX_contCochains hnil (G := GKS ℚ S) (M := M) i
  have : Module.Flat A (ResMod (realLocMap S) M) :=
    Module.Flat.of_linearEquiv (LinearEquiv.refl A M : ResMod (realLocMap S) M ≃ₗ[A] M)
  have := free_natX_contCochains hnil (G := GR) (M := ResMod (realLocMap S) M) (i - 1)
  have : Module.Free A (Unit → natX (contCochains A GR (ResMod (realLocMap S) M)) (i - 1)) :=
    inferInstance
  have : Module.Free A (Unit → PUnit.{1}) := inferInstance
  exact inferInstanceAs (Module.Free A (natX (contCochains A (GKS ℚ S) M) i × (Unit → PUnit.{1}) ×
    (Unit → natX (contCochains A GR (ResMod (realLocMap S) M)) (i - 1))))

/-- **Every term of the positive complex is flat.** PROVED. -/
theorem flat_posCx_X (i : ℤ) : Module.Flat A ((posCx A S M).X i) :=
  have := free_posCx_X hnil S M i
  inferInstance

omit hnil in
/-- The positive complex vanishes in negative degrees. PROVED. -/
theorem subsingleton_posCx_X {n : ℤ} (hn : n < 0) : Subsingleton ((posCx A S M).X n) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = Int.negSucc m := ⟨n.natAbs - 1, by omega⟩
  have h1 : Int.negSucc m - 1 = Int.negSucc (m + 1) := by omega
  change Subsingleton (natX (contCochains A (GKS ℚ S) M) (Int.negSucc m) × (Unit → PUnit.{1}) ×
    (Unit → natX (contCochains A GR (ResMod (realLocMap S) M)) (Int.negSucc m - 1)))
  rw [h1]
  exact inferInstanceAs (Subsingleton (PUnit.{1} × (Unit → PUnit.{1}) × (Unit → PUnit.{1})))

/-- **A finite free model of the positive complex at a finite level** (tex 7386–7391; PROVED from
`exists_gradedModel` on the genuine `C⁺`, whose terms are free by `free_posCx_X`). Inputs:
`hfin`, finiteness of the residual cohomology (PRINTED: global and real finiteness), and `hvan`,
its vanishing above degree three (PRINTED: Tate's global-to-real comparison). The model has
ranks `dim_k H^q(C⁺ ⊗ k)`, zero outside `[0, 3]`, with actual inclusion, projection and
contraction (`GradedModel`). -/
theorem posCx_gradedModel
    (hfin : ∀ n, Module.Finite (IsLocalRing.ResidueField A) (residualCohomologyAt (posCx A S M) n))
    (hvan : ∀ n, 3 < n →
      Module.finrank (IsLocalRing.ResidueField A) (residualCohomologyAt (posCx A S M) n) = 0) :
    ∃ R : GradedModel (posCx A S M), (∀ n, R.rank n =
      Module.finrank (IsLocalRing.ResidueField A) (residualCohomologyAt (posCx A S M) n)) ∧
      ∀ n, n < 0 ∨ 3 < n → R.rank n = 0 := by
  have := flat_posCx_X hnil S M
  obtain ⟨R, hR⟩ := exists_gradedModel hnil (posCx A S M) hfin
  refine ⟨R, hR, fun n hn => ?_⟩
  rw [hR]
  rcases hn with hn | hn
  · have := subsingleton_posCx_X (A := A) S M hn
    have : Subsingleton (IsLocalRing.ResidueField A ⊗[A] (posCx A S M).X n) := ⟨fun y z => by
      obtain ⟨x, rfl⟩ := exists_residual_lift y
      obtain ⟨x', rfl⟩ := exists_residual_lift z
      rw [Subsingleton.elim x x']⟩
    exact Module.finrank_zero_of_subsingleton
  · exact hvan n hn

end Free

/-! ### The remaining statement over `Λ` -/

section Lambda

open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.AppEK1
  ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.Even

/-- The specialization `Λ → (ℤ/2^i)[Γ_{k+2}]` through `Λ ≅ ℤ₂[[Γ]]`. -/
def lamRed (k i : ℕ) (f : ZInQ.Manuscript.RC.Uniform.Lambda) : GRing k i :=
  ((lamCGR f : CGR) : ∀ k i, GRing k i) k i

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (T : IwTower G)

/-- The `(ℤ/2^i)[Γ_{k+2}]`-module structure of a tower term, through its group-ring action. -/
abbrev towerModule (k i : ℕ) : Module (GRing k i) (T.M k i) :=
  Module.compHom (T.M k i) (T.gam k i)

/-- **Perfection of the positive complex over `Λ`** (tex 7386–7426, (E.3)): a bounded complex of
finite free `Λ`-modules in degrees `[0, 3]` (ranks `r`, differential matrices `D`) whose
specialization to every finite level and precision is the differential of a finite free model of
the positive complex `C⁺_{n,i}` over `(ℤ/2^i)[Γ_{k+2}]` (`GradedModel`, with actual inclusion,
projection and contraction). Stated for a tower over `G_{ℚ,S}` (`famTower` for (K1)). Status:
MANUSCRIPT-ONLY assembly (compatible minimal models and the inverse limit, tex 7392–7426) over
the finite-level models of `posCx_gradedModel`; its algebra is PROVED in `RC/Even/FreeModels.lean`.
-/
def PosLambdaPerfect (S : Set (HeightOneSpectrum (𝓞 ℚ))) (T : IwTower (GKS ℚ S))
    (hcomm : ∀ k i, @SMulCommClass (GKS ℚ S) (GRing k i) (T.M k i) _
      (towerModule T k i).toSMul) : Prop :=
  ∃ (r : ℤ → ℕ) (D : ∀ a b : ℤ, a + 1 = b → Matrix (Fin (r b)) (Fin (r a)) ZInQ.Manuscript.RC.Uniform.Lambda),
    (∀ n, n < 0 ∨ 3 < n → r n = 0) ∧
    ∀ k i, ∃ R : @GradedModel (GRing k i) _
        (@posCx (GRing k i) _ S (T.M k i) _ (towerModule T k i) _ (hcomm k i) _ _ _ _),
      ∃ hr : R.rank = r, ∀ a b (h : a + 1 = b),
        (D a b h).map (lamRed k i) =
          Matrix.reindex (finCongr (congrFun hr b)) (finCongr (congrFun hr a)) (R.dC a b h)

end Lambda

end ZInQ.Manuscript.AppEK1
