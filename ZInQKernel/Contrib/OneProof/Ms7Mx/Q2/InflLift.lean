import ZInQKernel.Contrib.OneProof.Ms7Mx.Q2.KummerFibre

/-!
# Q2′, part 11: inflation with a change of coefficients, after base change

Lemma 8.8 (M: tex 3470–3499, 5315–5324). The stage comparison sends a continuous cochain `f` of
`G_{K,S}` with coefficients in the Tate module to `κ ∘ f ∘ φⁿ`, a cochain of `G_{K,S₀(s)}` (or of a
decomposition group) with coefficients in the fibre `t = 0` of the stage coefficients, where `φ` is
inflation (or the identity) and `κ` the twist dictionary read in the fibre. After base change to
`Rz s` this is a chain map `Rz s ⊗_{ℤ₂} C^•(G, T) → C^•(H, Rz s ⊗ M_s)`.

* `inflC` (definition), `inflC_d` (PROVED): `f ↦ κ ∘ f ∘ φⁿ` on continuous cochains and its
  compatibility with the differentials.
* `natLiftF` (definition): `B ⊗_A X → Y`, `b ⊗ x ↦ b • ψ x`, for an `A`-semilinear additive
  `ψ : X → Y` into a `B`-module (no `A`-module structure on `Y` needed).
* `natLiftHom` (definition): the induced chain map `B ⊗_A C → D` of complexes extended by zero;
  `inflLiftHom` (definition): the case of `inflC`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.Q2

open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx GHom)
open ZInQ.Manuscript.RC.SelmerComplex (natCx natX natD contCochains contCochain asFun contSubCx
  contCochains_d_apply ofNat_add_one_ne_negSucc)
open ZInQ.Manuscript.RC.CoefModules (contD cfun)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (gcxBaseChange)
open TensorProduct

/-! ### Inflation with a change of coefficients on cochains -/

section Infl

variable {A A' : Type} [CommRing A] [CommRing A'] [Algebra A A']
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {M : Type} [AddCommGroup M] [Module A M] [DistribMulAction G M] [SMulCommClass G A M]
  [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul A M] [ContinuousSMul G M]
  {M' : Type} [AddCommGroup M'] [Module A' M'] [DistribMulAction H M'] [SMulCommClass H A' M']
  [TopologicalSpace M'] [ContinuousAdd M'] [ContinuousConstSMul A' M'] [ContinuousSMul H M']
  (φ : H →ₜ* G) (κ : M →+ M') (hκc : Continuous κ)

variable (A') in
/-- **Inflation along `φ` with coefficients changed by `κ`**, `f ↦ κ ∘ f ∘ φⁿ`, on continuous
`n`-cochains. Definition. -/
def inflC (n : ℕ) (f : contCochain A G M n) : contCochain A' H M' n :=
  ⟨(fun x => κ (cfun f (φ ∘ x)) : (Fin n → H) → M'),
    hκc.comp (f.2.comp (continuous_pi fun i => φ.continuous.comp (continuous_apply i)))⟩

omit [Algebra A A'] [IsTopologicalGroup G] [IsTopologicalGroup H] [ContinuousSMul G M]
  [ContinuousSMul H M'] in
theorem inflC_apply (n : ℕ) (f : contCochain A G M n) (x : Fin n → H) :
    cfun (inflC A' φ κ hκc n f) x = κ (cfun f (φ ∘ x)) := rfl

omit [Algebra A A'] [IsTopologicalGroup G] [IsTopologicalGroup H] [ContinuousSMul G M]
  [ContinuousSMul H M'] in
theorem inflC_zero (n : ℕ) : inflC A' φ κ hκc n (0 : contCochain A G M n) = 0 := by
  apply Subtype.ext
  funext x
  exact map_zero κ

omit [Algebra A A'] [IsTopologicalGroup G] [IsTopologicalGroup H] [ContinuousSMul G M]
  [ContinuousSMul H M'] in
theorem inflC_add (n : ℕ) (f g : contCochain A G M n) :
    inflC A' φ κ hκc n (f + g) = inflC A' φ κ hκc n f + inflC A' φ κ hκc n g := by
  apply Subtype.ext
  funext x
  exact map_add κ _ _

variable (hκa : ∀ (a : A) (m : M), κ (a • m) = algebraMap A A' a • κ m)
  (hκg : ∀ (h : H) (m : M), κ (φ h • m) = h • κ m)

omit [IsTopologicalGroup G] [IsTopologicalGroup H] [ContinuousSMul G M] [ContinuousSMul H M'] in
include hκa in
theorem inflC_smul (n : ℕ) (a : A) (f : contCochain A G M n) :
    inflC A' φ κ hκc n (a • f) = algebraMap A A' a • inflC A' φ κ hκc n f := by
  apply Subtype.ext
  funext x
  exact hκa a _

include hκa hκg in
/-- **Inflation with a change of coefficients commutes with the differentials.** PROVED. -/
theorem inflC_d (n : ℕ) (f : contCochain A G M n) :
    inflC A' φ κ hκc (n + 1) (contD A G M n f) = contD A' H M' n (inflC A' φ κ hκc n f) := by
  apply Subtype.ext
  funext g
  change κ (asFun A G M ((contSubCx A G M).el (((contCochains A G M).d n (n + 1)).hom
      ((contSubCx A G M).ofSub f)) : contCochain A G M (n + 1)) (φ ∘ g)) =
    asFun A' H M' ((contSubCx A' H M').el (((contCochains A' H M').d n (n + 1)).hom
      ((contSubCx A' H M').ofSub (inflC A' φ κ hκc n f))) : contCochain A' H M' (n + 1)) g
  rw [contCochains_d_apply, contCochains_d_apply, map_add, map_sum]
  congr 1
  · exact hκg (g 0) _
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [hκa, map_pow, map_neg, map_one]
    change _ • κ (cfun f _) = _ • κ (cfun f _)
    congr 3
    funext i
    simp only [Function.comp_apply, Fin.contractNth]
    split_ifs <;> simp [map_mul]

end Infl

/-! ### Chain maps `B ⊗_A C → D` from semilinear components -/

section NatLift

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
  {K : CochainComplex (ModuleCat.{0} A) ℕ} {L : CochainComplex (ModuleCat.{0} B) ℕ}
  (ψ : ∀ n : ℕ, K.X n →+ L.X n)
  (hψa : ∀ (n : ℕ) (a : A) (x : K.X n), ψ n (a • x) = algebraMap A B a • ψ n x)

include hψa in
/-- **`B ⊗_A X → Y`, `b ⊗ x ↦ b • ψ x`** (`Y` an `A`-module through `A → B`). Definition. -/
def natLiftF (n : ℕ) : B ⊗[A] K.X n →ₗ[B] L.X n :=
  letI : Module A (L.X n) := Module.compHom (L.X n) (algebraMap A B)
  haveI : IsScalarTower A B (L.X n) :=
    ⟨fun a b x => by
      change (a • b) • x = algebraMap A B a • (b • x)
      rw [Algebra.smul_def, mul_smul]⟩
  LinearMap.liftBaseChange B
    { toFun := ψ n
      map_add' := map_add (ψ n)
      map_smul' := fun a x => hψa n a x }

theorem natLiftF_tmul (n : ℕ) (b : B) (x : K.X n) :
    natLiftF ψ hψa n (b ⊗ₜ[A] x) = b • ψ n x :=
  rfl

/-- The components on the complexes extended by zero. Definition. -/
def natLiftFull : ∀ i : ℤ, B ⊗[A] natX K i →ₗ[B] natX L i
  | Int.ofNat n => natLiftF ψ hψa n
  | Int.negSucc _ => 0

variable (hψd : ∀ (n : ℕ) (x : K.X n),
  ψ (n + 1) ((K.d n (n + 1)).hom x) = (L.d n (n + 1)).hom (ψ n x))

include hψd in
theorem natLiftF_comm (n : ℕ) (z : B ⊗[A] K.X n) :
    natLiftF ψ hψa (n + 1) ((K.d n (n + 1)).hom.baseChange B z) =
      (L.d n (n + 1)).hom (natLiftF ψ hψa n z) := by
  induction z using TensorProduct.inductionOn with
  | tmul b y => rw [LinearMap.baseChange_tmul, natLiftF_tmul, natLiftF_tmul, hψd, map_smul]
  | add t t' ht ht' => rw [map_add, map_add, ht, ht', map_add, map_add]

include hψd in
theorem natLiftFull_comm :
    ∀ (i j : ℤ) (h : i + 1 = j) (x : B ⊗[A] natX K i),
      natLiftFull ψ hψa j ((natD K i j h).baseChange B x) = natD L i j h (natLiftFull ψ hψa i x)
  | Int.ofNat n, Int.ofNat m, h, x => by
    obtain rfl : m = n + 1 := by
      have h' := h
      simp only [Int.ofNat_eq_natCast] at h'
      omega
    exact natLiftF_comm ψ hψa hψd n x
  | Int.negSucc a, j, h, x => by
    have e1 : natD K (Int.negSucc a) j h = 0 := rfl
    have e2 : natLiftFull ψ hψa (Int.negSucc a) = 0 := rfl
    rw [e1, e2, LinearMap.baseChange_zero, LinearMap.zero_apply, map_zero, LinearMap.zero_apply,
      map_zero]
  | Int.ofNat n, Int.negSucc m, h, _ => absurd h (ofNat_add_one_ne_negSucc n m)

/-- **The chain map `B ⊗_A C → D`** of complexes extended by zero, from semilinear components.
Definition. -/
def natLiftHom : GHom (gcxBaseChange B (natCx K)) (natCx L) where
  f i j h := by
    subst h
    exact natLiftFull ψ hψa i
  comm i i₁ j j₁ hij h₁ h₂ hj x := by
    subst hij hj
    exact natLiftFull_comm ψ hψa hψd i i₁ h₁ x

theorem natLiftHom_tmul (n : ℕ) (b : B) (x : K.X n) :
    (natLiftHom ψ hψa hψd).f n n rfl (b ⊗ₜ[A] x : B ⊗[A] natX K n) = b • ψ n x :=
  natLiftF_tmul ψ hψa n b x

end NatLift

/-! ### The base-changed inflation -/

section InflLift

variable {A A' : Type} [CommRing A] [CommRing A'] [Algebra A A']
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {M : Type} [AddCommGroup M] [Module A M] [DistribMulAction G M] [SMulCommClass G A M]
  [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul A M] [ContinuousSMul G M]
  {M' : Type} [AddCommGroup M'] [Module A' M'] [DistribMulAction H M'] [SMulCommClass H A' M']
  [TopologicalSpace M'] [ContinuousAdd M'] [ContinuousConstSMul A' M'] [ContinuousSMul H M']
  (φ : H →ₜ* G) (κ : M →+ M') (hκc : Continuous κ)
  (hκa : ∀ (a : A) (m : M), κ (a • m) = algebraMap A A' a • κ m)
  (hκg : ∀ (h : H) (m : M), κ (φ h • m) = h • κ m)

/-- The components of `inflC` on the terms of the cochain complexes. Definition. -/
def inflAdd (n : ℕ) : (contCochains A G M).X n →+ (contCochains A' H M').X n where
  toFun f := (contSubCx A' H M').ofSub (inflC A' φ κ hκc n ((contSubCx A G M).el f))
  map_zero' := inflC_zero φ κ hκc n
  map_add' _ _ := inflC_add φ κ hκc n _ _

include hκa hκg in
/-- **The base-changed inflation** `A' ⊗_A C^•(G, M) → C^•(H, M')`,
`a' ⊗ f ↦ a' • (κ ∘ f ∘ φⁿ)`. Definition. -/
def inflLiftHom : GHom (gcxBaseChange A' (natCx (contCochains A G M)))
    (natCx (contCochains A' H M')) :=
  natLiftHom (inflAdd φ κ hκc) (fun n a _ => inflC_smul φ κ hκc hκa n a _)
    (fun n f => inflC_d φ κ hκc hκa hκg n ((contSubCx A G M).el f))

theorem inflLiftHom_tmul (n : ℕ) (a : A') (f : (contCochains A G M).X n) :
    (inflLiftHom φ κ hκc hκa hκg).f n n rfl
        (a ⊗ₜ[A] f : A' ⊗[A] natX (contCochains A G M) n) =
      a • (contSubCx A' H M').ofSub (inflC A' φ κ hκc n ((contSubCx A G M).el f)) :=
  natLiftHom_tmul _ _ _ n a f

end InflLift

end ZInQ.Contrib.OneProof.Ms7Mx.Q2
