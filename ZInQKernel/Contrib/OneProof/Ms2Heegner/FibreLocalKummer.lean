import ZInQKernel.Contrib.OneProof.Ms2Heegner.FibreLocalAlgebra
import ZInQKernel.Contrib.OneProof.RC.CoefModules.Kummer

/-!
# The two local facts of the fibre at a cocycle condition, and at a Kummer condition

Manuscript `diophantine_zq.tex`, tex 3917–3918 ("the local degree-zero maps are onto and the
degree-one maps inject"), at the old places carrying the Kummer condition (tex 3413–3438:
`[C⁰_cont(G_v, M) → Z ⊔ B¹]`, `Z` the span of the extended Kummer cocycles), for the fibre
modulo `τ` (tex 3912–3916).

The inclusion of a cocycle condition is not `τ`-pure in degree one; the local facts modulo `τ`
instead come from a degree-zero projection of the coefficients: an additive `G`-equivariant
`π₀ : M → M` killing `τ M` with `m ≡ π₀ m` modulo `τ`, preserving `Z` modulo `τ`. At a place above
`2N` the moving character is trivial on the decomposition group (tex 2729, 3430–3432), so
`M = (E[2^i] ⊗ A_i)(χ_h)` there is the base extension of a `ℤ/2^i`-module and `π₀` is
"constant coefficient ⊗ id" (`FibreLocalKummerStage.lean`).

* `postP π₀ n` (definition): `π₀` applied to the values of continuous `n`-cochains;
  `postP_d` (PROVED): it commutes with the cochain differential.
* **`FibreLocal.cocycleCondition`** (PROVED): the local facts modulo `τ` for the inclusion of a
  cocycle condition, from a degree-zero projection of the cochains.
* **`FibreLocal.cocycleCondition_of_proj`** (PROVED): the same from a degree-zero projection of
  the coefficients.
* **`FibreLocal.kummerConditionIn`** (PROVED): the local facts modulo `τ` for the extended
  Kummer condition, from a projection `π₀` and a coefficient projection `πk` with
  `π₀ (a • ι x) = πk a • ι x` and `a ≡ πk a` modulo `τ`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Heegner

open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules

section Cocycle

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [ContinuousMul G]
  {M : Type} [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M]
  [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul k M] [ContinuousSMul G M]

/-- **The local facts modulo `τ` for a cocycle condition** `[C⁰ → Z ⊔ B¹]` (tex 3413–3438), from
additive maps `P₀ n` of the continuous cochains commuting with the differential, killing `τ`,
with `c ≡ P₀ c` modulo `τ` in degree zero and `z ≡ P₀ z` modulo `τ Z` on `Z`. PROVED. -/
theorem FibreLocal.cocycleCondition (τ : k) (Z : Submodule k (contCochain k G M 1))
    (hZ : ∀ z ∈ Z, contD k G M 1 z = 0)
    (P₀ : ∀ n, contCochain k G M n →+ contCochain k G M n)
    (hd : ∀ (n : ℕ) (c : contCochain k G M n),
      P₀ (n + 1) (contD k G M n c) = contD k G M n (P₀ n c))
    (hτ : ∀ (n : ℕ) (c : contCochain k G M n), P₀ n (τ • c) = 0)
    (h0 : ∀ c : contCochain k G M 0, ∃ c' : contCochain k G M 0, c - P₀ 0 c = τ • c')
    (hZπ : ∀ z ∈ Z, ∃ z' ∈ Z, z - P₀ 1 z = τ • z') :
    FibreLocal τ (cocycleConditionι Z hZ) where
  onto c := by
    rintro ⟨ℓ, hℓ⟩
    let c₀ : contCochain k G M 0 := c
    have hℓ' : contD k G M 0 c₀ = τ • (ℓ : contCochain k G M 1) := hℓ
    obtain ⟨c', hc'⟩ := h0 c₀
    have key : contD k G M 0 c₀ = τ • contD k G M 0 c' := by
      have e1 : c₀ = P₀ 0 c₀ + τ • c' := by rw [← hc', add_sub_cancel]
      have e2 : contD k G M 0 (P₀ 0 c₀) = 0 := by
        rw [← hd 0 c₀, hℓ']
        exact hτ 1 _
      conv_lhs => rw [e1]
      rw [map_add, e2]
      exact (zero_add _).trans (map_smul _ _ _)
    refine ⟨ofCondZero Z hZ c₀, ⟨ofCondOne Z hZ ⟨contD k G M 0 c',
      Submodule.mem_sup_right (LinearMap.mem_range.2 ⟨c', rfl⟩)⟩, ?_⟩, ⟨0, ?_⟩⟩
    · apply Subtype.ext
      exact (cocycleCondition_d₀ Z hZ (ofCondZero Z hZ c₀)).trans key
    · rw [smul_zero, sub_eq_zero]
      rfl
  inj u := by
    rintro ⟨c, ℓ, hℓ⟩
    let c₀ : contCochain k G M 0 := c
    let u₁ : contCochain k G M 1 := (condOne Z hZ u : contCochain k G M 1)
    let ℓ₁ : contCochain k G M 1 := ℓ
    have hℓ' : u₁ - contD k G M 0 c₀ = τ • ℓ₁ := hℓ
    have hPu : P₀ 1 u₁ = contD k G M 0 (P₀ 0 c₀) := by
      have h1 : P₀ 1 (u₁ - contD k G M 0 c₀) = 0 := by rw [hℓ']; exact hτ 1 ℓ₁
      rw [map_sub, sub_eq_zero] at h1
      exact h1.trans (hd 0 c₀)
    obtain ⟨z, hz, y, hy, hzy⟩ := Submodule.mem_sup.1 (condOne Z hZ u).2
    obtain ⟨b, rfl⟩ := LinearMap.mem_range.1 hy
    obtain ⟨z', hz', hzz'⟩ := hZπ z hz
    obtain ⟨b', hbb'⟩ := h0 b
    have key : u₁ - contD k G M 0 (P₀ 0 c₀) = τ • (z' + contD k G M 0 b') := by
      rw [← hPu, show u₁ = z + contD k G M 0 b from hzy.symm]
      have e3 : P₀ 1 (contD k G M 0 b) = contD k G M 0 (P₀ 0 b) := hd 0 b
      rw [map_add, e3, smul_add, ← hzz', ← map_smul, ← hbb', map_sub]
      abel
    refine ⟨ofCondZero Z hZ (P₀ 0 c₀), ofCondOne Z hZ ⟨z' + contD k G M 0 b',
      Submodule.add_mem _ (Submodule.mem_sup_left hz')
        (Submodule.mem_sup_right (LinearMap.mem_range.2 ⟨b', rfl⟩))⟩, ?_⟩
    apply Subtype.ext
    change u₁ - (condOne Z hZ ((ZInQ.Manuscript.RC.CoefModules.cocycleCondition Z hZ).d 0 1 rfl
      (ofCondZero Z hZ (P₀ 0 c₀))) : contCochain k G M 1) = _
    rw [cocycleCondition_d₀]
    exact key

variable [DiscreteTopology M]

/-- **An additive map of the coefficients applied to the values of a continuous cochain**
(continuous since `M` is discrete). Kind: definition. -/
def postP (π₀ : M →+ M) (n : ℕ) : contCochain k G M n →+ contCochain k G M n where
  toFun c := ⟨(fun x => π₀ (asFun k G M (c : (groupCohomology.inhomogeneousCochains
      (rep k G M)).X n) x) : (Fin n → G) → M),
    (continuous_of_discreteTopology (f := π₀)).comp c.2⟩
  map_zero' := by
    apply Subtype.ext
    funext x
    exact map_zero π₀
  map_add' c c' := by
    apply Subtype.ext
    funext x
    exact map_add π₀ _ _

omit [ContinuousMul G] [ContinuousSMul G M] in
theorem postP_apply (π₀ : M →+ M) (n : ℕ) (c : contCochain k G M n) (x : Fin n → G) :
    asFun k G M ((postP π₀ n c : contCochain k G M n) :
      (groupCohomology.inhomogeneousCochains (rep k G M)).X n) x =
      π₀ (asFun k G M (c : (groupCohomology.inhomogeneousCochains (rep k G M)).X n) x) :=
  rfl

omit [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul k M] [DiscreteTopology M] in
/-- An additive map commutes with the signs `(−1)^j • −`. PROVED. -/
theorem addHom_neg_one_pow_smul (π₀ : M →+ M) (j : ℕ) (m : M) :
    π₀ ((-1 : k) ^ j • m) = (-1 : k) ^ j • π₀ m := by
  rcases neg_one_pow_eq_or k j with h | h <;> rw [h]
  · rw [one_smul, one_smul]
  · rw [neg_smul, one_smul, neg_smul, one_smul, map_neg]

/-- **`postP π₀` commutes with the cochain differential** for a `G`-equivariant `π₀`. PROVED. -/
theorem postP_d (π₀ : M →+ M) (hg : ∀ (g : G) (m : M), π₀ (g • m) = g • π₀ m) (n : ℕ)
    (c : contCochain k G M n) :
    postP π₀ (n + 1) (contD k G M n c) = contD k G M n (postP π₀ n c) := by
  apply Subtype.ext
  funext g
  have h1 := contCochains_d_apply (k := k) (G := G) (M := M) n c g
  have h2 := contCochains_d_apply (k := k) (G := G) (M := M) n (postP π₀ n c) g
  refine (congrArg π₀ h1).trans (Eq.trans ?_ h2.symm)
  rw [map_add, hg, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  exact addHom_neg_one_pow_smul π₀ _ _

/-- **The local facts modulo `τ` for a cocycle condition from a degree-zero projection of the
coefficients**: an additive `G`-equivariant `π₀ : M → M` with `π₀ (τ m) = 0`, `m ≡ π₀ m` modulo
`τ`, and `z ≡ π₀ ∘ z` modulo `τ Z` on `Z`. PROVED. -/
theorem FibreLocal.cocycleCondition_of_proj (τ : k) (Z : Submodule k (contCochain k G M 1))
    (hZ : ∀ z ∈ Z, contD k G M 1 z = 0) (π₀ : M →+ M)
    (hg : ∀ (g : G) (m : M), π₀ (g • m) = g • π₀ m) (hτ : ∀ m : M, π₀ (τ • m) = 0)
    (hm : ∀ m : M, ∃ m' : M, m - π₀ m = τ • m')
    (hZπ : ∀ z ∈ Z, ∃ z' ∈ Z, z - postP π₀ 1 z = τ • z') :
    FibreLocal τ (cocycleConditionι Z hZ) := by
  refine FibreLocal.cocycleCondition τ Z hZ (postP π₀) (postP_d π₀ hg) (fun n c => ?_)
    (fun c => ?_) hZπ
  · apply Subtype.ext
    funext x
    exact hτ _
  · choose m' hm' using hm
    refine ⟨⟨(fun x => m' (asFun k G M (c : (groupCohomology.inhomogeneousCochains
      (rep k G M)).X 0) x) : (Fin 0 → G) → M),
        continuous_of_const fun x y => by rw [Subsingleton.elim x y]⟩, ?_⟩
    apply Subtype.ext
    funext x
    exact hm' _

end Cocycle

section KummerIn

variable {F : Type} [Field F] [CharZero F] [DecidableEq F] {B : WeierstrassCurve F} [B.IsElliptic]
  {m : ℕ} [NeZero m]
  {k : Type} [CommRing k] {M : Type} [AddCommGroup M] [Module k M]
  [DistribMulAction (Field.absoluteGaloisGroup F) M]
  [SMulCommClass (Field.absoluteGaloisGroup F) k M] [TopologicalSpace M] [DiscreteTopology M]
  [ContinuousSMul (Field.absoluteGaloisGroup F) M]
  (ι : TorsAlg F B m →+ M)

omit [ContinuousSMul (Field.absoluteGaloisGroup F) M] in
/-- **A degree-zero projection preserves the extended Kummer cocycles modulo `τ`**: if
`π₀ (a • ι x) = πk a • ι x` and `a ≡ πk a` modulo `τ`, then every `z ∈ kummerZ' k ι` has
`z − π₀ ∘ z ∈ τ · kummerZ' k ι`. PROVED. -/
theorem kummerZ'_proj (τ : k) (π₀ : M →+ M) (πk : k → k)
    (hπ : ∀ (a : k) (x : TorsAlg F B m), π₀ (a • ι x) = πk a • ι x)
    (hk : ∀ a : k, ∃ q : k, a - πk a = τ * q) :
    ∀ z ∈ kummerZ' k ι, ∃ z' ∈ kummerZ' k ι, z - postP π₀ 1 z = τ • z' := by
  intro z hz
  have hz' : z ∈ (kummerZ' k ι).toAddSubmonoid := hz
  rw [Submodule.span_eq_closure] at hz'
  clear hz
  induction hz' using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨c, -, y, ⟨⟨a, P⟩, rfl⟩, rfl⟩ := Set.mem_smul.1 hx
    obtain ⟨q, hq⟩ := hk (c * a)
    refine ⟨kummerCocycleIn ι q P, kummerCocycleIn_mem ι q P, ?_⟩
    apply Subtype.ext
    funext g
    change c • (a • ι (kummerFun F B m P (g 0))) - π₀ (c • (a • ι (kummerFun F B m P (g 0)))) =
      τ • (q • ι (kummerFun F B m P (g 0)))
    rw [smul_smul, hπ, ← sub_smul, hq, mul_smul]
  | zero => exact ⟨0, Submodule.zero_mem _, by rw [map_zero, sub_zero, smul_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨x', hx', hxx'⟩ := hx
    obtain ⟨y', hy', hyy'⟩ := hy
    refine ⟨x' + y', Submodule.add_mem _ hx' hy', ?_⟩
    rw [map_add, smul_add, ← hxx', ← hyy']
    abel

variable (hι : ∀ (σ : Field.absoluteGaloisGroup F) (t : TorsAlg F B m), ι (σ • t) = σ • ι t)

/-- **The local facts modulo `τ` for the extended Kummer condition** (tex 3413–3438, 3917–3918),
from an additive Galois-equivariant `π₀ : M → M` killing `τ M` with `m ≡ π₀ m` modulo `τ`, and a
coefficient projection `πk` with `π₀ (a • ι x) = πk a • ι x` and `a ≡ πk a` modulo `τ`.
PROVED. -/
theorem FibreLocal.kummerConditionIn (τ : k) (π₀ : M →+ M)
    (hg : ∀ (g : Field.absoluteGaloisGroup F) (x : M), π₀ (g • x) = g • π₀ x)
    (hτ : ∀ x : M, π₀ (τ • x) = 0) (hm : ∀ x : M, ∃ x' : M, x - π₀ x = τ • x')
    (πk : k → k) (hπ : ∀ (a : k) (x : TorsAlg F B m), π₀ (a • ι x) = πk a • ι x)
    (hk : ∀ a : k, ∃ q : k, a - πk a = τ * q) :
    FibreLocal τ (kummerConditionInι k ι hι) :=
  FibreLocal.cocycleCondition_of_proj τ _ _ π₀ hg hτ hm (kummerZ'_proj ι τ π₀ πk hπ hk)

end KummerIn

end ZInQ.Contrib.OneProof.Ms2Heegner
