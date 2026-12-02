import ZInQKernel.Contrib.OneProof.Ms3StageMaps.StagePin
import ZInQKernel.Contrib.RC53Assist.ResidualFiniteness.StageResidual
import ZInQKernel.Contrib.OneProof.RC.KummerMaps.Iota
import ZInQKernel.Contrib.RC53Assist.CentralKummer.RationalKummer
import ZInQKernel.Contrib.CloudB3E2Norm.H20PresStage

/-!
# Q2′, part 9: base change of cocycle conditions (the local Kummer comparison, row R-K)

Lemma 8.8 (M: tex 3413–3438, 3470–3499) at the places `v ∣ 2N` of the no-chain slots. A cocycle
condition `[C⁰ → Z ⊔ B¹]` over `A` with coefficients `M` (the `C_K` Kummer condition) is carried to
a cocycle condition over `A'` with coefficients `M'` (the stage Kummer condition) by postcomposition
with a semilinear equivariant `κ : M → M'`; after base change to a common `B` this is the comparison
`B ⊗_A U → B ⊗_{A'} U'` whose cohomology the row R-K controls.

* `natBCHom` (definition): a chain map `B ⊗_A C → B ⊗_{A'} D` of extended-by-zero complexes from
  its components and their compatibility with the differentials.
* `GHomBound` (definition): a chain map is an isomorphism on cohomology up to `μ`.
* `kapC` (definition) and `condBC` (definition): postcomposition with `κ` on cochains and the
  induced map of base-changed cocycle conditions.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.Q2

open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx GHom)
open ZInQ.Manuscript.RC.SelmerComplex (natCx natX natD contCochains contCochain asFun contSubCx
  contCochains_d_apply ofNat_add_one_ne_negSucc)
open ZInQ.Manuscript.RC.CoefModules (cocycleCondition condP condSubCx contD contB1 cfun)
open ZInQ.Contrib.OneProof.MsHeegnerStages (bcCx)
open TensorProduct

/-! ### Chain maps between base changes -/

section NatBC

variable {A A' B : Type} [CommRing A] [CommRing A'] [CommRing B] [Algebra A B] [Algebra A' B]
  {K : CochainComplex (ModuleCat.{0} A) ℕ} {L : CochainComplex (ModuleCat.{0} A') ℕ}
  (ψ : ∀ n : ℕ, B ⊗[A] K.X n →ₗ[B] B ⊗[A'] L.X n)

/-- The components on the complexes extended by zero. Definition. -/
def natBCF : ∀ i : ℤ, B ⊗[A] natX K i →ₗ[B] B ⊗[A'] natX L i
  | Int.ofNat n => ψ n
  | Int.negSucc _ => 0

variable (hψ : ∀ (n : ℕ) (z : B ⊗[A] K.X n),
  ψ (n + 1) ((K.d n (n + 1)).hom.baseChange B z) = (L.d n (n + 1)).hom.baseChange B (ψ n z))

include hψ in
theorem natBCF_comm :
    ∀ (i j : ℤ) (h : i + 1 = j) (x : B ⊗[A] natX K i),
      natBCF ψ j ((natD K i j h).baseChange B x) = (natD L i j h).baseChange B (natBCF ψ i x)
  | Int.ofNat n, Int.ofNat m, h, x => by
    obtain rfl : m = n + 1 := by
      have h' := h
      simp only [Int.ofNat_eq_natCast] at h'
      omega
    exact hψ n x
  | Int.negSucc a, j, h, x => by
    have e1 : natD K (Int.negSucc a) j h = 0 := rfl
    have e2 : natD L (Int.negSucc a) j h = 0 := rfl
    simp only [e1, e2, LinearMap.baseChange_zero, LinearMap.zero_apply, map_zero]
  | Int.ofNat n, Int.negSucc m, h, _ => absurd h (ofNat_add_one_ne_negSucc n m)

/-- **A chain map `B ⊗_A C → B ⊗_{A'} D`** of complexes extended by zero, from its components.
Definition. -/
def natBCHom : GHom (bcCx B (natCx K)) (bcCx B (natCx L)) where
  f i j h := by
    subst h
    exact natBCF ψ i
  comm i i₁ j j₁ hij h₁ h₂ hj x := by
    subst hij hj
    exact natBCF_comm ψ hψ i i₁ h₁ x

end NatBC

/-! ### Isomorphisms on cohomology up to a scalar -/

/-- **A chain map is an isomorphism on cohomology up to `μ`**: a cycle whose image is a boundary
becomes a boundary after multiplication by `μ`, and `μ` times a cycle of the target is the image of
a cycle up to a boundary (in every degree). For `μ = 1` this says that the map is an isomorphism
on cohomology in every degree. Definition. -/
def GHomBound {R : Type} [CommRing R] {C D : GCx R} (f : GHom C D) (μ : R) : Prop :=
  (∀ (i j : ℤ) (h : i + 1 = j) (x : C.X j), C.d j (j + 1) rfl x = 0 →
      (∃ y : D.X i, f.f j j rfl x = D.d i j h y) → ∃ x' : C.X i, C.d i j h x' = μ • x) ∧
  (∀ (i j : ℤ) (h : i + 1 = j) (y : D.X j), D.d j (j + 1) rfl y = 0 →
      ∃ (x : C.X j) (y' : D.X i), C.d j (j + 1) rfl x = 0 ∧ f.f j j rfl x + D.d i j h y' = μ • y)

/-! ### Postcomposition on cochains and the induced map of cocycle conditions -/

section CondBC

variable {A A' B : Type} [CommRing A] [CommRing A'] [CommRing B] [Algebra A A'] [Algebra A B]
  [Algebra A' B] [IsScalarTower A A' B] [SMulCommClass A' A B]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module A M] [DistribMulAction G M] [SMulCommClass G A M]
  [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul A M] [ContinuousSMul G M]
  {M' : Type} [AddCommGroup M'] [Module A' M'] [DistribMulAction G M'] [SMulCommClass G A' M']
  [TopologicalSpace M'] [ContinuousAdd M'] [ContinuousConstSMul A' M'] [ContinuousSMul G M']
  (κ : M →+ M') (hκc : Continuous κ)

variable (A') in
/-- **Postcomposition with `κ`** on continuous `n`-cochains. Definition. -/
def kapC (n : ℕ) (f : contCochain A G M n) : contCochain A' G M' n :=
  ⟨(fun x => κ (cfun f x) : (Fin n → G) → M'), hκc.comp f.2⟩

omit [Algebra A A'] [IsTopologicalGroup G] [ContinuousSMul G M] [ContinuousSMul G M'] in
theorem kapC_apply (n : ℕ) (f : contCochain A G M n) (x : Fin n → G) :
    cfun (kapC A' κ hκc n f) x = κ (cfun f x) := rfl

omit [Algebra A A'] [IsTopologicalGroup G] [ContinuousSMul G M] [ContinuousSMul G M'] in
theorem kapC_zero (n : ℕ) : kapC A' κ hκc n (0 : contCochain A G M n) = 0 := by
  apply Subtype.ext
  funext x
  exact map_zero κ

omit [Algebra A A'] [IsTopologicalGroup G] [ContinuousSMul G M] [ContinuousSMul G M'] in
theorem kapC_add (n : ℕ) (f g : contCochain A G M n) :
    kapC A' κ hκc n (f + g) = kapC A' κ hκc n f + kapC A' κ hκc n g := by
  apply Subtype.ext
  funext x
  exact map_add κ _ _

variable (hκa : ∀ (a : A) (m : M), κ (a • m) = algebraMap A A' a • κ m)
  (hκg : ∀ (g : G) (m : M), κ (g • m) = g • κ m)

omit [IsTopologicalGroup G] [ContinuousSMul G M] [ContinuousSMul G M'] in
include hκa in
theorem kapC_smul (n : ℕ) (a : A) (f : contCochain A G M n) :
    kapC A' κ hκc n (a • f) = algebraMap A A' a • kapC A' κ hκc n f := by
  apply Subtype.ext
  funext x
  exact hκa a _

omit [IsTopologicalGroup G] [ContinuousSMul G M] [ContinuousSMul G M'] in
include hκa in
/-- **Postcomposition with `κ` carries a span into a submodule** once it carries the
generators. PROVED. -/
theorem kapC_mem_span {T : Submodule A' (contCochain A' G M' 1)}
    {s : Set (contCochain A G M 1)} (hs : ∀ z ∈ s, kapC A' κ hκc 1 z ∈ T)
    (z : contCochain A G M 1) (hz : z ∈ Submodule.span A s) : kapC A' κ hκc 1 z ∈ T := by
  induction hz using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero => rw [kapC_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [kapC_add]; exact add_mem hx hy
  | smul c x _ hx => rw [kapC_smul κ hκc hκa]; exact Submodule.smul_mem _ _ hx

include hκa hκg in
/-- **Postcomposition with `κ` commutes with the differentials.** PROVED. -/
theorem kapC_d (n : ℕ) (f : contCochain A G M n) :
    kapC A' κ hκc (n + 1) (contD A G M n f) = contD A' G M' n (kapC A' κ hκc n f) := by
  apply Subtype.ext
  funext g
  change κ (asFun A G M ((contSubCx A G M).el (((contCochains A G M).d n (n + 1)).hom
      ((contSubCx A G M).ofSub f)) : contCochain A G M (n + 1)) g) =
    asFun A' G M' ((contSubCx A' G M').el (((contCochains A' G M').d n (n + 1)).hom
      ((contSubCx A' G M').ofSub (kapC A' κ hκc n f))) : contCochain A' G M' (n + 1)) g
  rw [contCochains_d_apply, contCochains_d_apply, map_add, hκg, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hκa, map_pow, map_neg, map_one]
  rfl

variable {Z : Submodule A (contCochain A G M 1)} (hZ : ∀ z ∈ Z, contD A G M 1 z = 0)
  {Z' : Submodule A' (contCochain A' G M' 1)} (hZ' : ∀ z ∈ Z', contD A' G M' 1 z = 0)
  (hZZ : ∀ z ∈ Z, kapC A' κ hκc 1 z ∈ Z' ⊔ contB1 A' G M')

include hκa hκg hZZ in
/-- Postcomposition with `κ` preserves the terms of the cocycle conditions. PROVED. -/
theorem kapC_mem (n : ℕ) (x : contCochain A G M n) (hx : x ∈ condP Z n) :
    kapC A' κ hκc n x ∈ condP Z' n := by
  rcases n with _ | _ | n
  · exact Submodule.mem_top
  · obtain ⟨z, hz, w, hw, rfl⟩ := Submodule.mem_sup.1 hx
    rw [kapC_add]
    refine Submodule.add_mem _ (hZZ z hz) (Submodule.mem_sup_right ?_)
    obtain ⟨c, rfl⟩ := LinearMap.mem_range.1 hw
    exact ⟨kapC A' κ hκc 0 c, (kapC_d κ hκc hκa hκg 0 c).symm⟩
  · have hx0 : x = 0 := (Submodule.mem_bot A).1 hx
    subst hx0
    rw [kapC_zero]
    exact zero_mem _

/-- `κ` on a term of the cocycle condition. Definition. -/
def kapP (n : ℕ) (u : condP Z n) : condP Z' n :=
  ⟨kapC A' κ hκc n u.1, kapC_mem κ hκc hκa hκg hZZ n u.1 u.2⟩

/-- The components before base change, `u ↦ 1 ⊗ κ ∘ u`. Definition. -/
def condL (n : ℕ) : condP Z n →ₗ[A] B ⊗[A'] condP Z' n where
  toFun u := (1 : B) ⊗ₜ[A'] kapP κ hκc hκa hκg hZZ n u
  map_add' u w := by
    rw [← TensorProduct.tmul_add]
    congr 1
    exact Subtype.ext (kapC_add κ hκc n u.1 w.1)
  map_smul' a u := by
    have e : kapP κ hκc hκa hκg hZZ n (a • u) =
        algebraMap A A' a • kapP κ hκc hκa hκg hZZ n u :=
      Subtype.ext (kapC_smul κ hκc hκa n a u.1)
    rw [RingHom.id_apply, TensorProduct.smul_tmul', e, ← TensorProduct.smul_tmul,
      Algebra.smul_def, Algebra.smul_def, mul_one, mul_one, ← IsScalarTower.algebraMap_apply]

/-- The components, `b ⊗ u ↦ b ⊗ κ ∘ u`. Definition. -/
def condPsi (n : ℕ) :
    B ⊗[A] (condSubCx Z hZ).toCx.X n →ₗ[B] B ⊗[A'] (condSubCx Z' hZ').toCx.X n :=
  (LinearMap.liftBaseChange B (condL κ hκc hκa hκg hZZ n) :
    B ⊗[A] condP Z n →ₗ[B] B ⊗[A'] condP Z' n)

theorem condPsi_tmul (n : ℕ) (b : B) (u : (condSubCx Z hZ).toCx.X n) :
    condPsi κ hκc hκa hκg hZ hZ' hZZ n (b ⊗ₜ[A] u) =
      b ⊗ₜ[A'] (show (condSubCx Z' hZ').toCx.X n from
        kapP κ hκc hκa hκg hZZ n (show condP Z n from u)) := by
  change LinearMap.liftBaseChange B (condL κ hκc hκa hκg hZZ n)
    (b ⊗ₜ[A] (show condP Z n from u)) = _
  rw [LinearMap.liftBaseChange_tmul]
  change b • ((1 : B) ⊗ₜ[A'] kapP κ hκc hκa hκg hZZ n (show condP Z n from u)) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rfl

/-- `κ` commutes with the differentials of the cocycle conditions. PROVED. -/
theorem kapP_d (n : ℕ) (u : (condSubCx Z hZ).toCx.X n) :
    (show (condSubCx Z' hZ').toCx.X (n + 1) from kapP κ hκc hκa hκg hZZ (n + 1)
      (show condP Z (n + 1) from ((condSubCx Z hZ).toCx.d n (n + 1)).hom u)) =
      ((condSubCx Z' hZ').toCx.d n (n + 1)).hom (show (condSubCx Z' hZ').toCx.X n from
        kapP κ hκc hκa hκg hZZ n (show condP Z n from u)) := by
  apply Subtype.ext
  have h1 : (show condP Z (n + 1) from ((condSubCx Z hZ).toCx.d n (n + 1)).hom u).1 =
      contD A G M n (show condP Z n from u).1 :=
    ZInQ.Manuscript.RC.SelmerComplex.SubCx.toCx_d_apply (condSubCx Z hZ) n u
  have h2 : (show condP Z' (n + 1) from ((condSubCx Z' hZ').toCx.d n (n + 1)).hom
      (show (condSubCx Z' hZ').toCx.X n from
        kapP κ hκc hκa hκg hZZ n (show condP Z n from u))).1 =
        contD A' G M' n (kapP κ hκc hκa hκg hZZ n (show condP Z n from u)).1 :=
    ZInQ.Manuscript.RC.SelmerComplex.SubCx.toCx_d_apply (condSubCx Z' hZ') n _
  change kapC A' κ hκc (n + 1)
      (show condP Z (n + 1) from ((condSubCx Z hZ).toCx.d n (n + 1)).hom u).1 =
    (show condP Z' (n + 1) from ((condSubCx Z' hZ').toCx.d n (n + 1)).hom
      (show (condSubCx Z' hZ').toCx.X n from
        kapP κ hκc hκa hκg hZZ n (show condP Z n from u))).1
  rw [h1, h2]
  exact kapC_d κ hκc hκa hκg n _

theorem condPsi_comm (n : ℕ) (z : B ⊗[A] (condSubCx Z hZ).toCx.X n) :
    condPsi κ hκc hκa hκg hZ hZ' hZZ (n + 1)
        (((condSubCx Z hZ).toCx.d n (n + 1)).hom.baseChange B z) =
      ((condSubCx Z' hZ').toCx.d n (n + 1)).hom.baseChange B
        (condPsi κ hκc hκa hκg hZ hZ' hZZ n z) := by
  induction z using TensorProduct.inductionOn with
  | tmul b u =>
    rw [LinearMap.baseChange_tmul, condPsi_tmul κ hκc hκa hκg hZ hZ' hZZ,
      condPsi_tmul κ hκc hκa hκg hZ hZ' hZZ, LinearMap.baseChange_tmul,
      kapP_d κ hκc hκa hκg hZ hZ' hZZ]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- **The base change of a map of cocycle conditions**: `B ⊗_A U → B ⊗_{A'} U'`,
`b ⊗ u ↦ b ⊗ κ ∘ u`, for `U = [C⁰ → Z ⊔ B¹]`, `U' = [C⁰ → Z' ⊔ B¹]` and `κ(Z) ⊆ Z' ⊔ B¹`.
Definition. -/
def condBC :
    GHom (bcCx B (cocycleCondition Z hZ)) (bcCx B (cocycleCondition Z' hZ')) :=
  natBCHom (condPsi κ hκc hκa hκg hZ hZ' hZZ) (condPsi_comm κ hκc hκa hκg hZ hZ' hZZ)

end CondBC

end ZInQ.Contrib.OneProof.Ms7Mx.Q2
