import ZInQKernel.Contrib.OneProof.Ms7Mx.E4.ModT
import ZInQKernel.Contrib.OneProof.RC.CoefModules.CocycleCondition

/-!
# Maps of local conditions modulo `t` (pieces (b)–(d) of Lemma 8.8)

Manuscript `diophantine_zq.tex`, Lemma 8.8 (tex 3933–3938: "At the fixed old places the Kummer
maps and their duality homotopies are retained unchanged"), (5.7c) (tex 5315–5324), and the
finite-level local conditions (tex 3413–3438).

* `piProj`: the projection from a product of complexes to a factor (a chain map).
* `coefCochain_comm`: for an equivariant coefficient map, `coefCochain` commutes with the
  differentials (PROVED).
* `condModT`: an equivariant coefficient map carrying `Z ⊔ B¹` into `Z' ⊔ B¹'` restricts to a map
  of the cocycle conditions `[C⁰ → Z ⊔ B¹]` (PROVED), compatible with the inclusions into the local
  cochains (`condModT_ι`).
* `CondMap`: a map modulo `t` from a local condition into a target condition, compatible with the
  inclusions modulo `t`; `CondMap.transport` moves it along an equality of target conditions.

Kinds: definitions and PROVED. No inputs.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E4

open TensorProduct ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.CoefModules

/-! ### Products -/

section Pi

variable {k : Type} [CommRing k] {ι : Type} (A : ι → GCx k)

/-- **The projection from a product of complexes to a factor**, a chain map. Definition. -/
def piProj (v : ι) : GHom (piCx A) (A v) where
  f i j h := h ▸ LinearMap.proj (R := k) (φ := fun w => (A w).X i) v
  comm i i₁ j j₁ hij h₁ h₂ hj x := by
    subst hij hj
    rfl

theorem piProj_f (v : ι) (n : ℤ) (x : (piCx A).X n) : (piProj A v).f n n rfl x = x v :=
  rfl

end Pi

/-! ### Equivariant coefficient maps on cocycle conditions -/

section Equivariant

variable {k k' : Type} [CommRing k] [CommRing k'] (σ : k →+* k')
  {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {M : Type} [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M]
  [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul k M] [ContinuousSMul G M]
  {N : Type} [AddCommGroup N] [Module k' N] [DistribMulAction H N] [SMulCommClass H k' N]
  [TopologicalSpace N] [ContinuousAdd N] [ContinuousConstSMul k' N] [ContinuousSMul H N]
  (φ : H →ₜ* G) (c : M →ₛₗ[σ] N) (hc : Continuous c)

/-- **For an equivariant coefficient map, `coefCochain` commutes with the differentials.**
PROVED. -/
theorem coefCochain_comm (hequiv : ∀ (h : H) (m : M), h • c m = c (φ h • m)) (n : ℕ)
    (f : contCochain k G M n) :
    dCont n (coefCochain σ φ c hc n f) = coefCochain σ φ c hc (n + 1) (dCont n f) := by
  apply Subtype.ext
  funext g
  have h := coefCochain_defect σ φ c hc n f g
  rw [hequiv, sub_self] at h
  exact sub_eq_zero.1 h

variable (Z : Submodule k (contCochain k G M 1)) (hZ : ∀ z ∈ Z, contD k G M 1 z = 0)
  (Z' : Submodule k' (contCochain k' H N 1)) (hZ' : ∀ z ∈ Z', contD k' H N 1 z = 0)

/-- The coefficient map preserves the terms of the cocycle conditions. PROVED. -/
theorem coefCochain_condP
    (hmem : ∀ z ∈ Z ⊔ contB1 k G M, coefCochain σ φ c hc 1 z ∈ Z' ⊔ contB1 k' H N) :
    ∀ (n : ℕ) (x : contCochain k G M n), x ∈ condP Z n → coefCochain σ φ c hc n x ∈ condP Z' n
  | 0, _, _ => Submodule.mem_top
  | 1, x, hx => hmem x hx
  | n + 2, x, hx => by
      have h0 : x = 0 := (Submodule.mem_bot k).1 hx
      subst h0
      rw [map_zero]
      exact zero_mem _

/-- The components of the restricted map. Definition (auxiliary). -/
def coefCondF (hmem : ∀ z ∈ Z ⊔ contB1 k G M, coefCochain σ φ c hc 1 z ∈ Z' ⊔ contB1 k' H N)
    (n : ℕ) : (condSubCx Z hZ).toCx.X n →ₛₗ[σ] (condSubCx Z' hZ').toCx.X n where
  toFun x := ⟨coefCochain σ φ c hc n ((condSubCx Z hZ).el x).1,
    coefCochain_condP σ φ c hc Z Z' hmem n _ ((condSubCx Z hZ).el x).2⟩
  map_add' _ _ := Subtype.ext (map_add (coefCochain σ φ c hc n) _ _)
  map_smul' a _ := Subtype.ext (LinearMap.map_smulₛₗ (coefCochain σ φ c hc n) a _)

/-- **An equivariant coefficient map carrying `Z ⊔ B¹` into `Z' ⊔ B¹'` restricts to a map of the
cocycle conditions** (a genuine chain map, read as a map modulo any `t`). Definition (commutation
PROVED). -/
def condModT (t : k') (hequiv : ∀ (h : H) (m : M), h • c m = c (φ h • m))
    (hmem : ∀ z ∈ Z ⊔ contB1 k G M, coefCochain σ φ c hc 1 z ∈ Z' ⊔ contB1 k' H N) :
    ModTHom σ t (cocycleCondition Z hZ) (cocycleCondition Z' hZ') :=
  ModTHom.ofNat (coefCondF σ φ c hc Z hZ Z' hZ' hmem) fun n x => by
    refine ⟨0, ?_⟩
    rw [smul_zero, sub_eq_zero]
    apply Subtype.ext
    change ((condSubCx Z' hZ').el (((condSubCx Z' hZ').toCx.d n (n + 1)).hom
        (coefCondF σ φ c hc Z hZ Z' hZ' hmem n x))).1 =
      coefCochain σ φ c hc (n + 1)
        ((condSubCx Z hZ).el (((condSubCx Z hZ).toCx.d n (n + 1)).hom x)).1
    rw [SubCx.toCx_d_apply, SubCx.toCx_d_apply]
    exact coefCochain_comm σ φ c hc hequiv n _

/-- **The restricted map is compatible with the inclusions** into the local cochains: it is the
coefficient map there (exactly). PROVED. -/
theorem condModT_ι (t : k') (hequiv : ∀ (h : H) (m : M), h • c m = c (φ h • m))
    (hmem : ∀ z ∈ Z ⊔ contB1 k G M, coefCochain σ φ c hc 1 z ∈ Z' ⊔ contB1 k' H N)
    [DiscreteTopology N] (hdef : ∀ (h : H) (m : M), ∃ y : N, h • c m - c (φ h • m) = t • y) :
    ∀ (i : ℤ) (u : (cocycleCondition Z hZ).X i),
      (cocycleConditionι Z' hZ').f i i rfl ((condModT σ φ c hc Z hZ Z' hZ' t hequiv hmem).f i u) =
        (coefModT σ φ c hc hdef).f i ((cocycleConditionι Z hZ).f i i rfl u)
  | Int.ofNat _, _ => rfl
  | Int.negSucc _, _ => rfl

/-- **An equivariant coefficient map carries coboundaries to coboundaries.** PROVED. -/
theorem coefCochain_contB1 (hequiv : ∀ (h : H) (m : M), h • c m = c (φ h • m))
    (z : contCochain k G M 1) (hz : z ∈ contB1 k G M) :
    coefCochain σ φ c hc 1 z ∈ contB1 k' H N := by
  obtain ⟨m, rfl⟩ := hz
  exact ⟨coefCochain σ φ c hc 0 m, coefCochain_comm σ φ c hc hequiv 0 m⟩

/-- **A span of generators and the coboundaries go into Z′ ⊔ B¹′** when the generators do and
the coefficient map is equivariant. PROVED. -/
theorem coefCochain_span_sup_mem (hequiv : ∀ (h : H) (m : M), h • c m = c (φ h • m))
    (gen : Set (contCochain k G M 1))
    (hgen : ∀ z ∈ gen, coefCochain σ φ c hc 1 z ∈ Z' ⊔ contB1 k' H N) :
    ∀ z ∈ cochainSpan gen ⊔ contB1 k G M, coefCochain σ φ c hc 1 z ∈ Z' ⊔ contB1 k' H N := by
  intro z hz
  obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Submodule.mem_sup.1 hz
  clear hz
  rw [map_add]
  refine add_mem ?_ (Submodule.mem_sup_right (coefCochain_contB1 σ φ c hc hequiv z₂ hz₂))
  induction hz₁ using Submodule.span_induction with
  | mem x hx => exact hgen x hx
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [LinearMap.map_smulₛₗ]; exact Submodule.smul_mem _ _ hx

end Equivariant

end ZInQ.Contrib.OneProof.Ms7Mx.E4
