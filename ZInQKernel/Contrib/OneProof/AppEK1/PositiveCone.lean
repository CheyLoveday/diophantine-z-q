import ZInQKernel.Contrib.OneProof.AppEK1.RealPlace
import ZInQKernel.Contrib.OneProof.AppEK1.IwasawaCohomology

/-!
# (E.3): the positive complex `C⁺` on the genuine continuous cochains

Appendix E, Proposition `ex:app-even-scalar` (tex 7367–7385, 7386–7391, 7466–7484): "Let `C⁺` be
the fiber of ordinary global cochains to ordinary real cochains. Real `H⁰` is included."

In Nekovář's formalism (*Selmer complexes*, Astérisque 310, 6.1.1–6.1.3, as implemented in the
tree's `selData`) this is the Selmer complex with the single local place `∞`, local group
`G_ℝ`, localization `p_∞ : G_ℝ → G_{ℚ,S}`, and the strict condition `U_∞ = 0`:
`C⁺ = Cone(C^•_cont(G_{ℚ,S}, M) → C^•_cont(G_ℝ, M))[−1]`. Since `U_∞ = 0`, real degree zero is
retained (nothing is quotiented out at the real place). This file defines:

* `posData k S M`, `posCx k S M` (a `GCx k`), `posCC` (a Mathlib cochain complex over `ℤ`) and
  `posH k S M q = H^q(C⁺)`, for a discrete `k[G_{ℚ,S}]`-module `M` (finite torsion coefficients);
* `posFiberIso` — `C⁺` is the fiber (`compactCx`) of `res_∞`; PROVED (`strictIso`);
* `posSES`, `posSES_shortExact` — the triangle `C(G_ℝ)[−1] → C⁺ → C(G_{ℚ,S}) →` (Nekovář 6.1.3)
  is a short exact sequence of complexes; its long exact sequence is the "long exact sequence of
  the positive cone" used at tex 7466–7484 and 7553–7559; PROVED;
* `posToGlobal` — `C⁺ → C^•_cont(G_{ℚ,S}, M)`;
* `famPosCx`, `famPosH` — the positive complex on the genuine family coefficients
  `M_{n,i} = ℤ[Γ_n × G](χ₀ψκ⁻¹) ⊗ E[2^i]` of (K1) (the modules of `IwH`), at every finite level
  and precision; `primPosCx` on the constituent coefficients (the modules of `IwHPrim`);
* `contCochainsMap_surjective` — reduction of continuous cochains along a surjection of discrete
  coefficient modules is termwise surjective (tex 7404–7409: "Since reduction of continuous cochains
  is termwise surjective"); PROVED by composing with a set-theoretic section, which is continuous
  because the coefficients are discrete. This is the hypothesis of `exists_compatible_comparison`
  and `invlim_acyclic` in `RC/Even/FreeModels.lean`.

Only finite (discrete) coefficient modules are used; no cohomology of a rational module is formed.
Kinds: genuine definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Manuscript.AppEK1

open CategoryTheory NumberField IsDedekindDomain ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
  ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.AppEK1 ZInQ.Manuscript.RC.LambdaCoef
  ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.Even

/-! ### The real place as the index of the local conditions -/

/-- The local groups of the positive complex: one place, the real place, with group `G_ℝ`. -/
abbrev realGroups : Unit → Type := fun _ => GR

/-- The localization at the real place, `p_∞ : G_ℝ → G_{ℚ,S}`. -/
abbrev realLoc (S : Set (HeightOneSpectrum (𝓞 ℚ))) : ∀ v : Unit, realGroups v →ₜ* GKS ℚ S :=
  fun _ => realLocMap S

section Generic

variable (k : Type) [CommRing k] (S : Set (HeightOneSpectrum (𝓞 ℚ)))
  (M : Type) [AddCommGroup M] [Module k M] [DistribMulAction (GKS ℚ S) M]
  [SMulCommClass (GKS ℚ S) k M] [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul k M]
  [ContinuousSMul (GKS ℚ S) M]

/-- **The positive local condition**: the strict condition `U_∞ = 0` at the real place. -/
abbrev posConditions : LocalConditions k (GKS ℚ S) realGroups (realLoc S) M :=
  strictConditions k (GKS ℚ S) realGroups (realLoc S) M

/-- **The Selmer data of the positive complex**:
`C^•_cont(G_{ℚ,S}, M) --res_∞--> C^•_cont(G_ℝ, M) <-- 0`. -/
abbrev posData : SelData k :=
  selData k (GKS ℚ S) realGroups (realLoc S) M (posConditions k S M)

/-- **The positive complex** `C⁺ = Cone(C^•_cont(G_{ℚ,S}, M) → C^•_cont(G_ℝ, M))[−1]`
(tex 7367–7391, (E.3)). -/
abbrev posCx : GCx k := selCx (posData k S M)

/-- The positive complex as a Mathlib cochain complex. -/
abbrev posCC : CochainComplex (ModuleCat.{0} k) ℤ := (posCx k S M).toCC

/-- **`H^q(C⁺)`.** -/
abbrev posH (q : ℤ) : ModuleCat.{0} k := (posCC k S M).homology q

/-- **`C⁺` is the fiber of the restriction to the real place** (the compactly supported cochains
at `∞`, Nekovář 5.3.1.1). PROVED (`strictIso`). -/
def posFiberIso : posCC k S M ≅ (compactCx (posData k S M)).toCC :=
  strictIso

/-- **The triangle of the positive cone** `C(G_ℝ, M)[−1] → C⁺ → C(G_{ℚ,S}, M) →`
(Nekovář 6.1.3), as a short complex of cochain complexes. -/
abbrev posSES : ShortComplex (CochainComplex (ModuleCat.{0} k) ℤ) :=
  sesTop (posData k S M)

/-- **The positive-cone sequence is short exact**; its long exact cohomology sequence
`⋯ → H^{q−1}(ℝ, M) → H^q(C⁺) → H^q(G_{ℚ,S}, M) → H^q(ℝ, M) → ⋯` is the one used at
tex 7466–7484 and 7553–7559. PROVED. -/
theorem posSES_shortExact : (posSES k S M).ShortExact :=
  sesTop_shortExact (posData k S M)

/-- **The projection** `C⁺ → C^•_cont(G_{ℚ,S}, M)`. -/
abbrev posToGlobal : GHom (posCx k S M) (posData k S M).G :=
  projG (posData k S M)

end Generic

/-! ### The positive complex on the genuine family coefficients -/

section Family

variable (E : WeierstrassCurve ℚ) {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)

/-- **The positive complex of the family** at level `n = k + 2` and precision `2^i`, on the
genuine coefficients `M_{n,i}` of `IwH` (`famTower`). -/
abbrev famPosCx (k i : ℕ) : GCx ℤ :=
  posCx ℤ (familyPlaces fam) ((famTower E fam hN).M k i)

/-- **`H^q(C⁺_{n,i})`** of the family. -/
abbrev famPosH (q : ℤ) (k i : ℕ) : ModuleCat.{0} ℤ :=
  posH ℤ (familyPlaces fam) ((famTower E fam hN).M k i) q

variable (x : Fin fam.b → ZMod 2)

/-- **The positive complex of the constituent `x`** at level `k + 2` and precision `2^i`, on the
coefficients of `IwHPrim` (`primTower`). -/
abbrev primPosCx (k i : ℕ) : GCx ℤ :=
  posCx ℤ (familyPlaces fam) ((primTower E fam hN x).M k i)

end Family

/-! ### Termwise surjectivity of reduction of continuous cochains (tex 7404–7409) -/

section Surjective

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M]
  [TopologicalSpace M] [DiscreteTopology M] [ContinuousAdd M] [ContinuousSMul G M]
  {M' : Type} [AddCommGroup M'] [Module k M'] [DistribMulAction G M'] [SMulCommClass G k M']
  [TopologicalSpace M'] [DiscreteTopology M'] [ContinuousAdd M'] [ContinuousSMul G M']

/-- **Reduction of continuous cochains is termwise surjective** (tex 7404–7409; PROVED): for a
surjective equivariant map `f : M → M'` of discrete modules, every continuous cochain with values
in `M'` is `f` composed with a continuous cochain with values in `M` (compose with a section of
`f`; it is continuous since `M'` is discrete). -/
theorem contCochainsMap_surjective (f : M →ₗ[k] M') (hf : Function.Surjective f)
    (hfc : ∀ (g : G) (m : M), f ((ContinuousMonoidHom.id G) g • m) = g • f m) (n : ℕ) :
    Function.Surjective ((contCochainsMap (ContinuousMonoidHom.id G) f
      continuous_of_discreteTopology hfc).f n).hom := by
  intro c
  let c₀ : (groupCohomology.inhomogeneousCochains (rep k G M')).X n :=
    ((contSubCx k G M').el c : contCochain k G M' n)
  have hc₀ : Continuous (asFun k G M' c₀) := ((contSubCx k G M').el c).2
  let b₀ : (groupCohomology.inhomogeneousCochains (rep k G M)).X n :=
    show (Fin n → G) → M from fun x => Function.surjInv hf (asFun k G M' c₀ x)
  have hb₀ : b₀ ∈ contCochain k G M n :=
    (continuous_of_discreteTopology (f := Function.surjInv hf)).comp hc₀
  refine ⟨(contSubCx k G M).ofSub ⟨b₀, hb₀⟩, ?_⟩
  apply Subtype.ext
  funext x
  change f (Function.surjInv hf (asFun k G M' c₀ x)) = asFun k G M' c₀ x
  exact Function.surjInv_eq hf _

end Surjective

end ZInQ.Manuscript.AppEK1
