import ZInQKernel.Contrib.OneProof.K16BadPlaceSplit

/-!
# K16 bad places, B4: the per-place level identifications in `ofEtaleCycWithActive` shape

For `W = coker (F_I - 1 | T^N)` (finitely generated over `ℤ₂`), its Frobenius `Fr`, a twist
`σ` and an equivariant splitting `S : TorsSplit W Fr`, with the free part
`(κ, b, Fr_free) = (badFreeIdx W, badFreeBasis W, badFreeFr W Fr)`:

* `badCone W Fr σ n = (cycCone Fr σ).lTensor (ℤ/2ⁿ[Γ_n])`, the level cone on
  `ℤ/2ⁿ[Γ_n] ⊗[Λ] (Λ ⊗ W) = W/2ⁿ ⊗ ℤ/2ⁿ[Γ_n]`, with transitions `badTrans`
  (`badCone_isSeqHom`);
* **`fullLevelEquiv S n : ℤ/2ⁿ[Γ_n] ⊗[Λ] (Λ ⊗ W) ≃ₗ[Λ] cycConeLevel κ n × torsLevel W n`**,
  carrying `badCone` to `cycConeN b Fr_free σ n × torsConeN` (`fullLevelEquiv_cone`) and
  `badTrans` to `cycConeTrans × torsLevelTrans` (`fullLevelEquiv_trans`);
* **`badLevelKerEquiv S n : ker (badCone n) ≃ₗ[Λ] ker (cycConeN b Fr_free σ n) × E¹ n`** and
  **`badLevelCokEquiv S n : coker (badCone n) ≃ₗ[Λ] coker (cycConeN b Fr_free σ n) × E² n`**,
  where `E¹ = torsKerSystem W Fr σ`, `E² = torsCokSystem W Fr σ` are killed by `2 ^ torsExp W`;
  both are compatible with the transitions (`badLevelKerEquiv_trans`, `badLevelCokEquiv_trans`)
  in exactly the `prodTrans (kerTrans …) pE` / `prodTrans (cokTrans …) pE` form of L3's
  `heOne` / `heTwo`.
* Generic transport: `kerConj`, `cokConj` (kernels and cokernels along a linear equivalence
  intertwining two endomorphisms) with transitions `kerConj_trans`, `cokConj_trans`.
-/

universe u v

noncomputable section

open TensorProduct ZInQ.Manuscript.RC.IwasawaLimit

namespace ZInQ.Contrib.K16LocalCone

section Conj

variable {O : Type} [CommRing O] {X Y : Type} [AddCommGroup X] [Module O X] [AddCommGroup Y]
  [Module O Y]

/-- Kernels along an equivalence intertwining `f` and `g`. -/
def kerConj (e : X ≃ₗ[O] Y) (f : X →ₗ[O] X) (g : Y →ₗ[O] Y) (h : ∀ x, e (f x) = g (e x)) :
    LinearMap.ker f ≃ₗ[O] LinearMap.ker g where
  toFun z := ⟨e z, by rw [LinearMap.mem_ker, ← h, LinearMap.mem_ker.mp z.2, map_zero]⟩
  invFun w := ⟨e.symm w, by
    rw [LinearMap.mem_ker]
    apply e.injective
    rw [h, e.apply_symm_apply, LinearMap.mem_ker.mp w.2, map_zero]⟩
  map_add' _ _ := Subtype.ext (map_add e _ _)
  map_smul' _ _ := Subtype.ext (map_smul e _ _)
  left_inv z := Subtype.ext (e.symm_apply_apply z)
  right_inv w := Subtype.ext (e.apply_symm_apply w)

theorem kerConj_coe (e : X ≃ₗ[O] Y) (f : X →ₗ[O] X) (g : Y →ₗ[O] Y)
    (h : ∀ x, e (f x) = g (e x)) (z : LinearMap.ker f) :
    ((kerConj e f g h z : LinearMap.ker g) : Y) = e z := rfl

theorem map_range_conj (e : X ≃ₗ[O] Y) (f : X →ₗ[O] X) (g : Y →ₗ[O] Y)
    (h : ∀ x, e (f x) = g (e x)) :
    (LinearMap.range f).map e.toLinearMap = LinearMap.range g := by
  ext y
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨e x, (h x).symm⟩
  · rintro ⟨y', rfl⟩
    exact ⟨f (e.symm y'), ⟨_, rfl⟩, by
      change e (f (e.symm y')) = g y'
      rw [h, e.apply_symm_apply]⟩

/-- Cokernels along an equivalence intertwining `f` and `g`. -/
def cokConj (e : X ≃ₗ[O] Y) (f : X →ₗ[O] X) (g : Y →ₗ[O] Y) (h : ∀ x, e (f x) = g (e x)) :
    (X ⧸ LinearMap.range f) ≃ₗ[O] (Y ⧸ LinearMap.range g) :=
  Submodule.Quotient.equiv _ _ e (map_range_conj e f g h)

theorem cokConj_mk (e : X ≃ₗ[O] Y) (f : X →ₗ[O] X) (g : Y →ₗ[O] Y)
    (h : ∀ x, e (f x) = g (e x)) (x : X) :
    cokConj e f g h (Submodule.Quotient.mk x) = Submodule.Quotient.mk (e x) := rfl

variable {A B : ℕ → Type} [∀ n, AddCommGroup (A n)] [∀ n, Module O (A n)]
  [∀ n, AddCommGroup (B n)] [∀ n, Module O (B n)]
  (v : ∀ n, A (n + 1) →ₗ[O] A n) (w : ∀ n, B (n + 1) →ₗ[O] B n)
  (ψ : ∀ n, A n →ₗ[O] A n) (φ : ∀ n, B n →ₗ[O] B n) (hψ : IsSeqHom v v ψ)
  (hφ : IsSeqHom w w φ) (e : ∀ n, A n ≃ₗ[O] B n) (he : ∀ n x, e n (ψ n x) = φ n (e n x))
  (het : ∀ n x, e n (v n x) = w n (e (n + 1) x))

include het in
theorem kerConj_trans (n : ℕ) (z : LinearMap.ker (ψ (n + 1))) :
    kerConj (e n) (ψ n) (φ n) (he n) (kerTrans v ψ hψ n z) =
      kerTrans w φ hφ n (kerConj (e (n + 1)) (ψ (n + 1)) (φ (n + 1)) (he (n + 1)) z) :=
  Subtype.ext (het n z)

include het in
theorem cokConj_trans (n : ℕ) (z : cokFam ψ (n + 1)) :
    cokConj (e n) (ψ n) (φ n) (he n) (cokTrans v ψ hψ n z) =
      cokTrans w φ hφ n (cokConj (e (n + 1)) (ψ (n + 1)) (φ (n + 1)) (he (n + 1)) z) := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ z
  change Submodule.Quotient.mk (e n (v n x)) = Submodule.Quotient.mk (w n (e (n + 1) x))
  rw [het]

end Conj

section Bad

variable (W : Type) [AddCommGroup W] [Module ℤ_[2] W] (Fr : W →ₗ[ℤ_[2]] W)
  (σ : cycIwasawaRingˣ)

/-- The bad-place level cone on `ℤ/2ⁿ[Γ_n] ⊗[Λ] (Λ ⊗ W)`. -/
def badCone (n : ℕ) :
    cycLevel n ⊗[cycIwasawaRing] TensorProduct ℤ_[2] cycIwasawaRing W →ₗ[cycIwasawaRing]
      cycLevel n ⊗[cycIwasawaRing] TensorProduct ℤ_[2] cycIwasawaRing W :=
  (cycCone Fr σ).lTensor (cycLevel n)

/-- The transitions of the bad-place levels. -/
def badTrans (n : ℕ) :
    cycLevel (n + 1) ⊗[cycIwasawaRing] TensorProduct ℤ_[2] cycIwasawaRing W →ₗ[cycIwasawaRing]
      cycLevel n ⊗[cycIwasawaRing] TensorProduct ℤ_[2] cycIwasawaRing W :=
  (cycTransLin n).rTensor _

theorem badCone_isSeqHom : IsSeqHom (badTrans W) (badTrans W) (badCone W Fr σ) := by
  intro n x
  change ((cycCone Fr σ).lTensor (cycLevel n) ∘ₗ (cycTransLin n).rTensor _) x =
    ((cycTransLin n).rTensor _ ∘ₗ (cycCone Fr σ).lTensor (cycLevel (n + 1))) x
  rw [LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]

variable [Module.Finite ℤ_[2] W] {W} {Fr} (S : TorsSplit W Fr)

/-- **The full level splitting** `W/2ⁿ ⊗ ℤ/2ⁿ[Γ_n] ≃ cycConeLevel κ n × torsLevel W n`. -/
def fullLevelEquiv (n : ℕ) :
    cycLevel n ⊗[cycIwasawaRing] TensorProduct ℤ_[2] cycIwasawaRing W ≃ₗ[cycIwasawaRing]
      cycConeLevel (badFreeIdx W) n × torsLevel W n :=
  S.levelEquiv n ≪≫ₗ (freeLevelEquiv (badFreeBasis W) n).prodCongr (LinearEquiv.refl _ _)

theorem fullLevelEquiv_cone (n : ℕ)
    (z : cycLevel n ⊗[cycIwasawaRing] TensorProduct ℤ_[2] cycIwasawaRing W) :
    fullLevelEquiv S n (badCone W Fr σ n z) =
      prodCone (cycConeN (badFreeBasis W) (badFreeFr W Fr) σ) (torsConeN W Fr σ) n
        (fullLevelEquiv S n z) := by
  change ((freeLevelEquiv (badFreeBasis W) n).prodCongr (LinearEquiv.refl _ _))
      (S.levelEquiv n ((cycCone Fr σ).lTensor (cycLevel n) z)) = _
  rw [S.levelEquiv_cone σ n z]
  refine Prod.ext ?_ rfl
  exact freeLevelEquiv_cone (badFreeBasis W) (badFreeFr W Fr) σ n _

theorem fullLevelEquiv_trans (n : ℕ)
    (z : cycLevel (n + 1) ⊗[cycIwasawaRing] TensorProduct ℤ_[2] cycIwasawaRing W) :
    fullLevelEquiv S n (badTrans W n z) =
      prodVTrans (cycConeTrans (badFreeIdx W)) (torsLevelTrans W) n
        (fullLevelEquiv S (n + 1) z) := by
  change ((freeLevelEquiv (badFreeBasis W) n).prodCongr (LinearEquiv.refl _ _))
      (S.levelEquiv n ((cycTransLin n).rTensor _ z)) = _
  rw [S.levelEquiv_trans n z]
  refine Prod.ext ?_ rfl
  exact freeLevelEquiv_trans (badFreeBasis W) n _

/-- **The kernel identification at a bad place**:
`ker (badCone n) ≃ ker (cycConeN b Fr_free σ n) × E¹ n`. -/
def badLevelKerEquiv (n : ℕ) :
    LinearMap.ker (badCone W Fr σ n) ≃ₗ[cycIwasawaRing]
      LinearMap.ker (cycConeN (badFreeBasis W) (badFreeFr W Fr) σ n) ×
        (torsKerSystem W Fr σ).E n :=
  kerConj (fullLevelEquiv S n) (badCone W Fr σ n)
      (prodCone (cycConeN (badFreeBasis W) (badFreeFr W Fr) σ) (torsConeN W Fr σ) n)
      (fullLevelEquiv_cone σ S n) ≪≫ₗ
    kerProdEquiv _ _

/-- **The cokernel identification at a bad place**:
`coker (badCone n) ≃ coker (cycConeN b Fr_free σ n) × E² n`. -/
def badLevelCokEquiv (n : ℕ) :
    cokFam (badCone W Fr σ) n ≃ₗ[cycIwasawaRing]
      cokFam (cycConeN (badFreeBasis W) (badFreeFr W Fr) σ) n × (torsCokSystem W Fr σ).E n :=
  cokConj (fullLevelEquiv S n) (badCone W Fr σ n)
      (prodCone (cycConeN (badFreeBasis W) (badFreeFr W Fr) σ) (torsConeN W Fr σ) n)
      (fullLevelEquiv_cone σ S n) ≪≫ₗ
    cokProdEquiv _ _

/-- The kernel identifications are compatible with the transitions (`heOne` shape). -/
theorem badLevelKerEquiv_trans (n : ℕ) (z : LinearMap.ker (badCone W Fr σ (n + 1))) :
    badLevelKerEquiv σ S n (kerTrans (badTrans W) (badCone W Fr σ) (badCone_isSeqHom W Fr σ) n z) =
      prodTrans (A := fun n => LinearMap.ker (cycConeN (badFreeBasis W) (badFreeFr W Fr) σ n))
        (B := (torsKerSystem W Fr σ).E)
        (kerTrans (cycConeTrans (badFreeIdx W)) (cycConeN (badFreeBasis W) (badFreeFr W Fr) σ)
          (cycConeN_isSeqHom (badFreeBasis W) (badFreeFr W Fr) σ))
        (torsKerSystem W Fr σ).p n (badLevelKerEquiv σ S (n + 1) z) := by
  have h := fullLevelEquiv_trans S n (z : cycLevel (n + 1) ⊗[cycIwasawaRing]
    TensorProduct ℤ_[2] cycIwasawaRing W)
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

/-- The cokernel identifications are compatible with the transitions (`heTwo` shape). -/
theorem badLevelCokEquiv_trans (n : ℕ) (z : cokFam (badCone W Fr σ) (n + 1)) :
    badLevelCokEquiv σ S n (cokTrans (badTrans W) (badCone W Fr σ) (badCone_isSeqHom W Fr σ) n z) =
      prodTrans (A := fun n => cokFam (cycConeN (badFreeBasis W) (badFreeFr W Fr) σ) n)
        (B := (torsCokSystem W Fr σ).E)
        (cokTrans (cycConeTrans (badFreeIdx W)) (cycConeN (badFreeBasis W) (badFreeFr W Fr) σ)
          (cycConeN_isSeqHom (badFreeBasis W) (badFreeFr W Fr) σ))
        (torsCokSystem W Fr σ).p n (badLevelCokEquiv σ S (n + 1) z) := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ z
  have h := fullLevelEquiv_trans S n x
  refine Prod.ext ?_ ?_
  · exact congrArg (fun t => (Submodule.Quotient.mk t.1 :
      cokFam (cycConeN (badFreeBasis W) (badFreeFr W Fr) σ) n)) h
  · exact congrArg (fun t => (Submodule.Quotient.mk t.2 : (torsCokSystem W Fr σ).E n)) h

end Bad

end ZInQ.Contrib.K16LocalCone
