import ZInQKernel.Contrib.OneProof.K16BadPlaceCone

/-!
# K16 bad places, B3/B4: splitting the bad-place cone into free part × torsion part

Under the explicit hypothesis `S : TorsSplit W Fr` (an `Fr`-equivariant section of
`W → W ⧸ W_tors`), the bad-place cone splits:

* **`TorsSplit.lamEquiv S : Λ ⊗ W ≃ₗ[Λ] (Λ ⊗ W_free) × (Λ ⊗ W_tors)`**, and
  **`TorsSplit.lamEquiv_cone`**: it carries `cycCone Fr σ` to
  `(cycCone (badFreeFr W Fr) σ).prodMap (torsCone W Fr σ)`;
* **`TorsSplit.levelEquiv S n : ℤ/2ⁿ[Γ_n] ⊗[Λ] (Λ ⊗ W) ≃ₗ[Λ]
  (ℤ/2ⁿ[Γ_n] ⊗[Λ] (Λ ⊗ W_free)) × torsLevel W n`**, carrying the level cone
  `(cycCone Fr σ).lTensor _` to the product of the level cones (`levelEquiv_cone`) and the
  transitions `(cycTransLin n).rTensor _` to the product of the transitions (`levelEquiv_trans`).
* Kernels and cokernels of a product: `kerProdEquiv`, `cokProdEquiv` (Λ-linear), with transitions
  (`kerProdEquiv_trans`, `cokProdEquiv_trans`). Composing a natural identification of `H¹`/`H²` of
  the local cone with `ker`/`coker` of the product level cone gives exactly the
  `(cone part) × E n` shape of `ofEtaleCycWithActive`, with `E = torsKerSystem`/`torsCokSystem`.
-/

universe u v

noncomputable section

open TensorProduct ZInQ.Manuscript.RC.IwasawaLimit

namespace ZInQ.Contrib.K16LocalCone

section KerCok

variable {O : Type} [CommRing O] {A B : ℕ → Type} [∀ n, AddCommGroup (A n)]
  [∀ n, Module O (A n)] [∀ n, AddCommGroup (B n)] [∀ n, Module O (B n)]

/-- `ker (f × g) ≃ ker f × ker g`. -/
def kerProdEquiv {X Y : Type} [AddCommGroup X] [Module O X] [AddCommGroup Y] [Module O Y]
    (f : X →ₗ[O] X) (g : Y →ₗ[O] Y) :
    LinearMap.ker (f.prodMap g) ≃ₗ[O] LinearMap.ker f × LinearMap.ker g where
  toFun z := (⟨z.1.1, congrArg Prod.fst z.2⟩, ⟨z.1.2, congrArg Prod.snd z.2⟩)
  invFun p := ⟨(p.1.1, p.2.1), Prod.ext p.1.2 p.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The forward map `coker (f × g) → coker f × coker g`. -/
def cokProdFwd {X Y : Type} [AddCommGroup X] [Module O X] [AddCommGroup Y] [Module O Y]
    (f : X →ₗ[O] X) (g : Y →ₗ[O] Y) :
    ((X × Y) ⧸ LinearMap.range (f.prodMap g)) →ₗ[O]
      (X ⧸ LinearMap.range f) × (Y ⧸ LinearMap.range g) :=
  (LinearMap.range (f.prodMap g)).liftQ
    (((LinearMap.range f).mkQ ∘ₗ LinearMap.fst O X Y).prod
      ((LinearMap.range g).mkQ ∘ₗ LinearMap.snd O X Y))
    (by
      rintro _ ⟨⟨x, y⟩, rfl⟩
      rw [LinearMap.mem_ker]
      refine Prod.ext ?_ ?_
      · exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
      · exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨y, rfl⟩)

/-- The backward map `coker f × coker g → coker (f × g)`. -/
def cokProdBwd {X Y : Type} [AddCommGroup X] [Module O X] [AddCommGroup Y] [Module O Y]
    (f : X →ₗ[O] X) (g : Y →ₗ[O] Y) :
    (X ⧸ LinearMap.range f) × (Y ⧸ LinearMap.range g) →ₗ[O]
      ((X × Y) ⧸ LinearMap.range (f.prodMap g)) :=
  LinearMap.coprod
    ((LinearMap.range f).liftQ ((LinearMap.range (f.prodMap g)).mkQ ∘ₗ LinearMap.inl O X Y)
      (by
        rintro _ ⟨x, rfl⟩
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact ⟨(x, 0), by simp⟩))
    ((LinearMap.range g).liftQ ((LinearMap.range (f.prodMap g)).mkQ ∘ₗ LinearMap.inr O X Y)
      (by
        rintro _ ⟨y, rfl⟩
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact ⟨(0, y), by simp⟩))

/-- `coker (f × g) ≃ coker f × coker g`. -/
def cokProdEquiv {X Y : Type} [AddCommGroup X] [Module O X] [AddCommGroup Y] [Module O Y]
    (f : X →ₗ[O] X) (g : Y →ₗ[O] Y) :
    ((X × Y) ⧸ LinearMap.range (f.prodMap g)) ≃ₗ[O]
      (X ⧸ LinearMap.range f) × (Y ⧸ LinearMap.range g) :=
  { cokProdFwd f g with
    invFun := cokProdBwd f g
    left_inv := by
      intro z
      obtain ⟨⟨x, y⟩, rfl⟩ := Submodule.mkQ_surjective _ z
      change Submodule.Quotient.mk ((x, 0) + (0, y)) = Submodule.Quotient.mk (x, y)
      simp
    right_inv := by
      rintro ⟨z, z'⟩
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ z
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ z'
      change (Submodule.Quotient.mk (x + 0), Submodule.Quotient.mk (0 + y)) =
        ((Submodule.Quotient.mk x : X ⧸ LinearMap.range f),
          (Submodule.Quotient.mk y : Y ⧸ LinearMap.range g))
      simp }

theorem cokProdEquiv_mk {X Y : Type} [AddCommGroup X] [Module O X] [AddCommGroup Y]
    [Module O Y] (f : X →ₗ[O] X) (g : Y →ₗ[O] Y) (x : X) (y : Y) :
    cokProdEquiv f g (Submodule.Quotient.mk (x, y)) =
      (Submodule.Quotient.mk x, Submodule.Quotient.mk y) := rfl

variable (v : ∀ n, A (n + 1) →ₗ[O] A n) (w : ∀ n, B (n + 1) →ₗ[O] B n)
  (ψ : ∀ n, A n →ₗ[O] A n) (φ : ∀ n, B n →ₗ[O] B n) (hψ : IsSeqHom v v ψ)
  (hφ : IsSeqHom w w φ)

/-- The transitions of a product system. -/
def prodVTrans (n : ℕ) : A (n + 1) × B (n + 1) →ₗ[O] A n × B n := (v n).prodMap (w n)

/-- The product cones. -/
def prodCone (n : ℕ) : A n × B n →ₗ[O] A n × B n := (ψ n).prodMap (φ n)

include hψ hφ in
theorem prodCone_isSeqHom : IsSeqHom (prodVTrans v w) (prodVTrans v w) (prodCone ψ φ) :=
  fun n x => Prod.ext (hψ n x.1) (hφ n x.2)

include hψ hφ in
theorem kerProdEquiv_trans (n : ℕ) (z : LinearMap.ker (prodCone ψ φ (n + 1))) :
    kerProdEquiv (ψ n) (φ n)
        (kerTrans (prodVTrans v w) (prodCone ψ φ) (prodCone_isSeqHom v w ψ φ hψ hφ) n z) =
      ((kerTrans v ψ hψ n).prodMap (kerTrans w φ hφ n)) (kerProdEquiv (ψ (n + 1)) (φ (n + 1)) z) :=
  rfl

include hψ hφ in
theorem cokProdEquiv_trans (n : ℕ) (z : cokFam (prodCone ψ φ) (n + 1)) :
    cokProdEquiv (ψ n) (φ n)
        (cokTrans (prodVTrans v w) (prodCone ψ φ) (prodCone_isSeqHom v w ψ φ hψ hφ) n z) =
      ((cokTrans v ψ hψ n).prodMap (cokTrans w φ hφ n))
        (cokProdEquiv (ψ (n + 1)) (φ (n + 1)) z) := by
  obtain ⟨⟨x, y⟩, rfl⟩ := Submodule.mkQ_surjective _ z
  rfl

end KerCok

section Split

variable {W : Type} [AddCommGroup W] [Module ℤ_[2] W] {Fr : W →ₗ[ℤ_[2]] W}
  (S : TorsSplit W Fr) (σ : cycIwasawaRingˣ)

namespace TorsSplit

/-- **`Λ ⊗ W ≃ (Λ ⊗ W_free) × (Λ ⊗ W_tors)`.** -/
def lamEquiv : TensorProduct ℤ_[2] cycIwasawaRing W ≃ₗ[cycIwasawaRing]
    TensorProduct ℤ_[2] cycIwasawaRing (badFree W) × torsLam W :=
  S.equiv.baseChange ℤ_[2] cycIwasawaRing _ _ ≪≫ₗ
    TensorProduct.prodRight ℤ_[2] cycIwasawaRing cycIwasawaRing (badTors W) (badFree W) ≪≫ₗ
    LinearEquiv.prodComm cycIwasawaRing _ _

theorem lamEquiv_tmul (l : cycIwasawaRing) (x : W) :
    S.lamEquiv (l ⊗ₜ x) = (l ⊗ₜ (S.equiv x).2, l ⊗ₜ (S.equiv x).1) := rfl

/-- **The splitting carries the bad-place cone to the product of the free and torsion
cones.** -/
theorem lamEquiv_cone (x : TensorProduct ℤ_[2] cycIwasawaRing W) :
    S.lamEquiv (cycCone Fr σ x) =
      ((cycCone (badFreeFr W Fr) σ).prodMap (torsCone W Fr σ)) (S.lamEquiv x) := by
  induction x using TensorProduct.inductionOn with
  | tmul l x =>
    simp only [cycCone, torsCone, LinearMap.sub_apply, Module.End.one_apply,
      LinearMap.smul_apply, LinearMap.baseChange_tmul, map_sub, map_smul, lamEquiv_tmul,
      LinearMap.prodMap_apply, S.equiv_frob]
    rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy, ← map_add, ← map_add]

/-- **The level splitting** `ℤ/2ⁿ[Γ_n] ⊗ (Λ ⊗ W) ≃ (ℤ/2ⁿ[Γ_n] ⊗ (Λ ⊗ W_free)) × torsLevel W n`. -/
def levelEquiv (n : ℕ) :
    cycLevel n ⊗[cycIwasawaRing] TensorProduct ℤ_[2] cycIwasawaRing W ≃ₗ[cycIwasawaRing]
      (cycLevel n ⊗[cycIwasawaRing] TensorProduct ℤ_[2] cycIwasawaRing (badFree W)) ×
        torsLevel W n :=
  LinearEquiv.lTensor (cycLevel n) S.lamEquiv ≪≫ₗ
    TensorProduct.prodRight cycIwasawaRing cycIwasawaRing (cycLevel n) _ _

theorem levelEquiv_tmul (n : ℕ) (c : cycLevel n) (y : TensorProduct ℤ_[2] cycIwasawaRing W) :
    S.levelEquiv n (c ⊗ₜ y) = (c ⊗ₜ (S.lamEquiv y).1, c ⊗ₜ (S.lamEquiv y).2) := rfl

/-- The level splitting carries the level cone to the product of the level cones. -/
theorem levelEquiv_cone (n : ℕ)
    (z : cycLevel n ⊗[cycIwasawaRing] TensorProduct ℤ_[2] cycIwasawaRing W) :
    S.levelEquiv n ((cycCone Fr σ).lTensor (cycLevel n) z) =
      (((cycCone (badFreeFr W Fr) σ).lTensor (cycLevel n)).prodMap (torsConeN W Fr σ n))
        (S.levelEquiv n z) := by
  induction z using TensorProduct.inductionOn with
  | tmul c y =>
    rw [LinearMap.lTensor_tmul, levelEquiv_tmul, levelEquiv_tmul, lamEquiv_cone]
    rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy, ← map_add, ← map_add]

/-- The level splitting carries the transitions to the product of the transitions. -/
theorem levelEquiv_trans (n : ℕ)
    (z : cycLevel (n + 1) ⊗[cycIwasawaRing] TensorProduct ℤ_[2] cycIwasawaRing W) :
    S.levelEquiv n ((cycTransLin n).rTensor _ z) =
      (((cycTransLin n).rTensor _).prodMap (torsLevelTrans W n)) (S.levelEquiv (n + 1) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul c y => rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy, ← map_add, ← map_add]

end TorsSplit

end Split

section FreeLevel

variable {κ : Type} [Fintype κ] [DecidableEq κ] {V : Type} [AddCommGroup V] [Module ℤ_[2] V]
  (b : Module.Basis κ ℤ_[2] V) (Fr : V →ₗ[ℤ_[2]] V) (σ : cycIwasawaRingˣ)

/-- **The free level**: `ℤ/2ⁿ[Γ_n] ⊗[Λ] (Λ ⊗ V) ≃ cycConeLevel κ n` through the basis `b`. -/
def freeLevelEquiv (n : ℕ) :
    cycLevel n ⊗[cycIwasawaRing] TensorProduct ℤ_[2] cycIwasawaRing V ≃ₗ[cycIwasawaRing]
      cycConeLevel κ n :=
  LinearEquiv.lTensor (cycLevel n) (Algebra.TensorProduct.basis cycIwasawaRing b).equivFun ≪≫ₗ
    TensorProduct.piScalarRight cycIwasawaRing cycIwasawaRing (cycLevel n) κ

theorem freeLevelEquiv_tmul (n : ℕ) (c : cycLevel n) (y : TensorProduct ℤ_[2] cycIwasawaRing V) :
    freeLevelEquiv b n (c ⊗ₜ y) =
      fun i => (Algebra.TensorProduct.basis cycIwasawaRing b).equivFun y i • c := by
  simp [freeLevelEquiv]

/-- The free level identification carries the level cone to `cycConeN b Fr σ n`. -/
theorem freeLevelEquiv_cone (n : ℕ)
    (z : cycLevel n ⊗[cycIwasawaRing] TensorProduct ℤ_[2] cycIwasawaRing V) :
    freeLevelEquiv b n ((cycCone Fr σ).lTensor (cycLevel n) z) =
      cycConeN b Fr σ n (freeLevelEquiv b n z) := by
  induction z using TensorProduct.inductionOn with
  | tmul c y =>
    rw [LinearMap.lTensor_tmul, freeLevelEquiv_tmul, freeLevelEquiv_tmul]
    funext i
    rw [cycConeN, cycLevelCone_apply]
    have hc : (Algebra.TensorProduct.basis cycIwasawaRing b).equivFun (cycCone Fr σ y) =
        (Algebra.TensorProduct.basis cycIwasawaRing b).equivFun y -
          ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) •
            (cycFrMatrix b Fr).mulVec ((Algebra.TensorProduct.basis cycIwasawaRing b).equivFun y) := by
      rw [cycCone, LinearMap.sub_apply, Module.End.one_apply, LinearMap.smul_apply, map_sub,
        map_smul, cycBasis_equivFun_baseChange]
    rw [hc]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cycLevel_smul, Matrix.mulVec,
      dotProduct, Matrix.map_apply, map_sub, map_mul, map_sum, Finset.mul_sum, Finset.sum_mul,
      sub_mul, mul_assoc]
  | add x y hx hy => rw [map_add, map_add, hx, hy, ← map_add, ← map_add]

/-- The free level identification carries the transitions to `cycConeTrans`. -/
theorem freeLevelEquiv_trans (n : ℕ)
    (z : cycLevel (n + 1) ⊗[cycIwasawaRing] TensorProduct ℤ_[2] cycIwasawaRing V) :
    freeLevelEquiv b n ((cycTransLin n).rTensor _ z) =
      cycConeTrans κ n (freeLevelEquiv b (n + 1) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul c y =>
    rw [LinearMap.rTensor_tmul, freeLevelEquiv_tmul, freeLevelEquiv_tmul]
    funext i
    rw [cycConeTrans_apply]
    exact ((cycTransLin n).map_smul _ c).symm
  | add x y hx hy => rw [map_add, map_add, hx, hy, ← map_add, ← map_add]

end FreeLevel

end ZInQ.Contrib.K16LocalCone
