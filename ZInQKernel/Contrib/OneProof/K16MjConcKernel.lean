import ZInQKernel.Contrib.OneProof.K16CoeffConcrete
import ZInQKernel.Contrib.OneProof.MjTorsionFreeEtale
import ZInQKernel.Contrib.OneProof.KatoK16IwasawaPowerSeries
import ZInQKernel.Contrib.OneProof.RC.Even.EllipticTateLevels

/-! # Pro-zero kernels of `a ∈ Λ` on the concrete coefficient system (input `hK`)

For the concrete system `M_k = E[2ᵏ](χ) ⊗ ℤ/2ᵏ[Γ_k]` (`concS`), on which `r ∈ ℤ/2ᵏ[Γ_k]` acts by
`1 ⊗ (r ·)`, and `a ∈ Λ = cycIwasawaRing` nonzero:

* `concCoordφ b k i : M_k →+ ℤ/2ᵏ[Γ_k]`, `P ⊗ p ↦ e_i(P) • p`, from the coordinates `e_i` of
  `E[2ᵏ] ≃ (ℤ/2ᵏ)^ι` of a `ℤ₂`-basis `b` of `T₂E`. It commutes with the transitions
  (`concCoordφ_trans`) and with the action (`concCoordφ_act`), and the `φ_i` jointly detect zero
  (`concCoord_decomp`).
* `conc_kernel_limit_zero`: a compatible family of `a`-torsion elements of the `M_k` is zero.
  Its images under `φ_i` form elements of `Λ` killed by `a`, and `Λ ≅ ℤ₂[[t]]` is a domain.
* `conc_kernel_proZero`: hence (`proZero_of_limit_zero`, the `M_k` being finite) for every `n`
  there is `m` with `τ^m (M_{n+m}[a]) = 0`.
* **`conc_hK`**: the glue's `hK` for `X = concX`. The coefficient functor `η_* ∘ inflation`
  preserves kernels (inflation is exact and `η_*` is a right adjoint), so
  `ker(a on X_k) = η_*(M_k[a])` and the module statement transports.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TensorProduct
open ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even
  ZInQ.Contrib.HochschildSerre ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.K16LocalCone
  ZInQ.Contrib.MjTorsionFree

noncomputable section

namespace ZInQ.Contrib.K16CoeffSheaf

section Lambda

/-- `Λ` is a domain (`Λ ≅ ℤ₂[[t]]`). -/
instance cycIwasawaRing_isDomain : IsDomain cycIwasawaRing :=
  MulEquiv.isDomain (PowerSeries ℤ_[2]) ZInQ.Manuscript.RC.K16Shapiro.iwasawaEquiv.symm.toMulEquiv

end Lambda

section Coords

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (χ : Gal(Qb/ℚ) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ)))
  {ι : Type} [Fintype ι] (b : Module.Basis ι ℤ_[2] (ellTate E Qb))

/-- `M_k` as an abelian group. -/
abbrev concMk (k : ℕ) : Type := ellTorsionTwist E Qb k χ ⊗[ℤ] cycLevelDeck Qb k

/-- The point of a twisted torsion point, additively. -/
def twistPt (k : ℕ) : ellTorsionTwist E Qb k χ →+ ellTorsion E Qb k where
  toFun P := P.pt
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The coordinate `e_i : E[2ᵏ](χ) → ℤ/2ᵏ`. -/
def concCoord (k : ℕ) (i : ι) : ellTorsionTwist E Qb k χ →+ ZMod (2 ^ k) :=
  (Pi.evalAddMonoidHom (fun _ : ι => ZMod (2 ^ k)) i).comp
    ((ellTorsionCoordEquiv b k).toAddMonoidHom.comp (twistPt E χ k))

/-- The basis vector `δ_i ∈ E[2ᵏ](χ)` with coordinates `Pi.single i 1`. -/
def concDelta [DecidableEq ι] (k : ℕ) (i : ι) : ellTorsionTwist E Qb k χ :=
  ellTorsionTwist.mk ((ellTorsionCoordEquiv b k).symm (Pi.single i 1))

theorem concCoord_trans (k : ℕ) (i : ι) (P : ellTorsionTwist E Qb (k + 1) χ) :
    concCoord E χ b k i (ellTorsionTwistTransition k χ P) =
      cycCoeffReduction k (concCoord E χ b (k + 1) i P) := by
  obtain ⟨t, ht⟩ := ellTateProj_surjective E Qb (k + 1) P.pt
  have h1 : (ellTorsionTwistTransition k χ P).pt = ellTateProj E Qb k t := by
    rw [← ellTorsionTransition_ellTateProj, ht]
    rfl
  change ellTorsionCoordEquiv b k (ellTorsionTwistTransition k χ P).pt i =
    cycCoeffReduction k (ellTorsionCoordEquiv b (k + 1) P.pt i)
  rw [h1, ← ht, ellTorsionCoordEquiv_ellTateProj, ellTorsionCoordEquiv_ellTateProj,
    cycCoeffReduction, ZMod.castHom_apply, PadicInt.cast_toZModPow _ _ (Nat.le_succ k)]

/-- The bilinear map `(P, p) ↦ e_i(P) • p`. -/
def concCoordBil (k : ℕ) (i : ι) :
    ellTorsionTwist E Qb k χ →ₗ[ℤ] cycLevelDeck Qb k →ₗ[ℤ] cycLevel k :=
  LinearMap.mk₂ ℤ (fun P p => concCoord E χ b k i P • p.val)
    (fun P P' p => by rw [map_add, add_smul])
    (fun z P p => by rw [map_zsmul, smul_assoc])
    (fun P p p' => by rw [cycLevelDeck.val_add, smul_add])
    (fun z P p => by
      change concCoord E χ b k i P • (z • p.val) = z • (concCoord E χ b k i P • p.val)
      rw [smul_comm])

/-- **`φ_i : M_k → ℤ/2ᵏ[Γ_k]`.** -/
def concCoordφ (k : ℕ) (i : ι) : concMk E χ k →+ cycLevel k :=
  (TensorProduct.lift (concCoordBil E χ b k i)).toAddMonoidHom

theorem concCoordφ_tmul (k : ℕ) (i : ι) (P : ellTorsionTwist E Qb k χ) (p : cycLevelDeck Qb k) :
    concCoordφ E χ b k i (P ⊗ₜ p) = concCoord E χ b k i P • p.val := rfl

theorem cycTransition_smul (k : ℕ) (c : ZMod (2 ^ (k + 1))) (x : cycLevel (k + 1)) :
    cycTransition k (c • x) = cycCoeffReduction k c • cycTransition k x := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]
  congr 1
  simp only [cycTransition, RingHom.coe_comp, Function.comp_apply, MonoidAlgebra.coe_algebraMap,
    Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply, MonoidAlgebra.mapRingHom_single,
    MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single, map_one]

/-- **The `φ_i` detect zero**: `x = Σ_i δ_i ⊗ φ_i(x)`. -/
theorem concCoord_decomp [DecidableEq ι] (k : ℕ) (x : concMk E χ k) :
    x = ∑ i, concDelta E χ b k i ⊗ₜ cycLevelDeck.mk (Qbar := Qb) (concCoordφ E χ b k i x) := by
  induction x using TensorProduct.inductionOn with
  | tmul P p =>
    have hval : ∀ c : ZMod (2 ^ k), cycLevelDeck.mk (Qbar := Qb) (c • p.val) =
        ((c.val : ℕ) : ℤ) • p := by
      intro c
      apply cycLevelDeck.ext
      rw [cycLevelDeck.val_mk]
      change c • p.val = ((c.val : ℕ) : ℤ) • p.val
      rw [natCast_zsmul, ← Nat.cast_smul_eq_nsmul (ZMod (2 ^ k)), ZMod.natCast_zmod_val]
    simp only [concCoordφ_tmul, hval, ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul]
    congr 1
    have key : (P.pt : ellTorsion E Qb k) = ∑ i, (((concCoord E χ b k i P).val : ℕ) : ℤ) •
        (ellTorsionCoordEquiv b k).symm (Pi.single i 1) := by
      apply (ellTorsionCoordEquiv b k).injective
      funext j
      rw [map_sum, Finset.sum_apply]
      simp only [map_zsmul, AddEquiv.apply_symm_apply, Pi.smul_apply, Pi.single_apply, smul_ite,
        smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, zsmul_eq_mul, mul_one,
        Int.cast_natCast, ZMod.natCast_zmod_val]
      rfl
    exact key
  | add x y hx hy =>
    conv_lhs => rw [hx, hy]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← TensorProduct.tmul_add, map_add]
    rfl

end Coords

section Limit

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (χ : Gal(Qb/ℚ) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ)))

/-- The underlying map of the action of `r` on `M_k`. -/
abbrev concActFun (k : ℕ) (r : cycLevel k) : concMk E χ k →+ concMk E χ k :=
  ((concS E χ hχ).act k r).asHom.hom.hom.hom

/-- The underlying map of the transition `M_{k+1} → M_k`. -/
abbrev concTransFun (k : ℕ) : concMk E χ (k + 1) →+ concMk E χ k :=
  ((concS E χ hχ).trans k).hom.hom.hom

variable {ι : Type} [Fintype ι] (b : Module.Basis ι ℤ_[2] (ellTate E Qb))

theorem concCoordφ_transFun (k : ℕ) (i : ι) (x : concMk E χ (k + 1)) :
    concCoordφ E χ b k i (concTransFun E χ hχ k x) =
      cycTransition k (concCoordφ E χ b (k + 1) i x) := by
  induction x using TensorProduct.inductionOn with
  | tmul P p =>
    change concCoordφ E χ b k i (ellTorsionTwistTransition k χ P ⊗ₜ cycLevelDeckTransition k p) =
      cycTransition k (concCoordφ E χ b (k + 1) i (P ⊗ₜ p))
    rw [concCoordφ_tmul, concCoordφ_tmul, cycTransition_smul, concCoord_trans,
      cycLevelDeckTransition_apply]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add, map_add]

theorem concCoordφ_actFun (k : ℕ) (i : ι) (r : cycLevel k) (x : concMk E χ k) :
    concCoordφ E χ b k i (concActFun E χ hχ k r x) = r * concCoordφ E χ b k i x := by
  induction x using TensorProduct.inductionOn with
  | tmul P p =>
    change concCoordφ E χ b k i (P ⊗ₜ cycLevelDeckMul k r p) = r * concCoordφ E χ b k i (P ⊗ₜ p)
    rw [concCoordφ_tmul, concCoordφ_tmul]
    change concCoord E χ b k i P • (r * p.val) = r * (concCoord E χ b k i P • p.val)
    rw [mul_smul_comm]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add, mul_add]

/-- **Compatible families of `a`-torsion elements are zero.** -/
theorem conc_kernel_limit_zero {a : cycIwasawaRing} (ha : a ≠ 0)
    (x : ∀ k, concMk E χ k)
    (hx : ∀ k, concActFun E χ hχ k (seqRingLimProj cycTransition k a) (x k) = 0)
    (hc : ∀ k, concTransFun E χ hχ k (x (k + 1)) = x k) : ∀ k, x k = 0 := by
  let b := Module.Free.chooseBasis ℤ_[2] (ellTate E Qb)
  have : DecidableEq (Module.Free.ChooseBasisIndex ℤ_[2] (ellTate E Qb)) := Classical.decEq _
  have hy : ∀ i k, concCoordφ E χ b k i (x k) = 0 := by
    intro i
    let y : cycIwasawaRing := ⟨fun k => concCoordφ E χ b k i (x k), fun k => by
      change cycTransition k (concCoordφ E χ b (k + 1) i (x (k + 1))) = concCoordφ E χ b k i (x k)
      rw [← concCoordφ_transFun E χ hχ b, hc]⟩
    have hay : a * y = 0 := by
      apply Subtype.ext
      funext k
      change seqRingLimProj cycTransition k a * concCoordφ E χ b k i (x k) = 0
      rw [← concCoordφ_actFun E χ hχ b, hx]
      exact (concCoordφ E χ b k i).map_zero
    have hy0 : y = 0 := (mul_eq_zero.mp hay).resolve_left ha
    intro k
    exact congrFun (congrArg Subtype.val hy0) k
  intro k
  rw [concCoord_decomp E χ b k (x k)]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hy i k]
  exact TensorProduct.tmul_zero _ _

/-- The `a`-torsion of `M_k`. -/
abbrev concKer (a : cycIwasawaRing) (k : ℕ) : AddSubgroup (concMk E χ k) :=
  (concActFun E χ hχ k (seqRingLimProj cycTransition k a)).ker

omit [E.IsElliptic] in
theorem concTransFun_mem_ker (a : cycIwasawaRing) (k : ℕ) (x : concMk E χ (k + 1))
    (hx : x ∈ concKer E χ hχ a (k + 1)) : concTransFun E χ hχ k x ∈ concKer E χ hχ a k := by
  rw [AddMonoidHom.mem_ker] at hx ⊢
  have h := (concS E χ hχ).compat k (seqRingLimProj cycTransition (k + 1) a)
  rw [seqRingLimProj_compat] at h
  have h' := congrArg (fun f => f.hom.hom.hom x) h
  change concTransFun E χ hχ k (concActFun E χ hχ (k + 1) _ x) =
    concActFun E χ hχ k _ (concTransFun E χ hχ k x) at h'
  rw [← h', hx, map_zero]

/-- The restricted transitions on the `a`-torsion. -/
def concKerTrans (a : cycIwasawaRing) (k : ℕ) : concKer E χ hχ a (k + 1) →+ concKer E χ hχ a k where
  toFun x := ⟨concTransFun E χ hχ k x, concTransFun_mem_ker E χ hχ a k x x.2⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

instance concKer_finite (a : cycIwasawaRing) (k : ℕ) : Finite (concKer E χ hχ a k) := by
  have : Finite (concMk E χ k) := concFinite E χ hχ k
  exact Subtype.finite

/-- **The kernels are pro-zero** (module level). -/
theorem conc_kernel_proZero {a : cycIwasawaRing} (ha : a ≠ 0) :
    ∀ n, ∃ m, ∀ y : concKer E χ hχ a (n + m), iterT' (A := fun k => concKer E χ hχ a k) (concKerTrans E χ hχ a) m n y = 0 := by
  refine proZero_of_limit_zero (A := fun k => concKer E χ hχ a k) (concKerTrans E χ hχ a)
    fun x hx k => ?_
  have h0 := conc_kernel_limit_zero E χ hχ ha (fun k => (x k : concMk E χ k))
    (fun k => (x k).2) (fun k => congrArg Subtype.val (hx k)) k
  exact Subtype.ext h0

omit [E.IsElliptic] in
/-- `iterT'` of the restricted transitions is the underlying map of `iterMor` of the transitions. -/
theorem coe_iterT'_concKerTrans (a : cycIwasawaRing) :
    ∀ m n (y : concKer E χ hχ a (n + m)),
      ((iterT' (A := fun k => concKer E χ hχ a k) (concKerTrans E χ hχ a) m n y : concKer E χ hχ a n) : concMk E χ n) =
        (iterMor (concS E χ hχ).trans m n).hom.hom.hom (y : concMk E χ (n + m))
  | 0, n, y => rfl
  | m + 1, n, y => by
    change ((iterT' (A := fun k => concKer E χ hχ a k) (concKerTrans E χ hχ a) m n (concKerTrans E χ hχ a (n + m) y) :
      concKer E χ hχ a n) : concMk E χ n) = _
    rw [coe_iterT'_concKerTrans a m n]
    rfl

end Limit

section Generic

variable {C : Type*} [Category* C] [Preadditive C] [HasKernels C]

/-- `iterMor` of the induced kernel maps, followed by the inclusion. -/
theorem iterMor_kernel_ι {X : ℕ → C} (f : ∀ n, X n ⟶ X n) (τ : ∀ n, X (n + 1) ⟶ X n)
    (w : ∀ n, f (n + 1) ≫ τ n = τ n ≫ f n) :
    ∀ m n, iterMor (A := fun n => kernel (f n)) (fun n => kernel.map (f (n + 1)) (f n) (τ n) (τ n) (w n))
        m n ≫ kernel.ι (f n) = kernel.ι (f (n + m)) ≫ iterMor τ m n
  | 0, n => by
    change 𝟙 _ ≫ kernel.ι (f n) = kernel.ι (f n) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
  | m + 1, n => by
    change (kernel.map (f (n + m + 1)) (f (n + m)) (τ (n + m)) (τ (n + m)) (w (n + m)) ≫
        iterMor (A := fun n => kernel (f n)) (fun n => kernel.map (f (n + 1)) (f n) (τ n) (τ n) (w n))
          m n) ≫ kernel.ι (f n) = kernel.ι (f (n + m + 1)) ≫ (τ (n + m) ≫ iterMor τ m n)
    rw [Category.assoc, iterMor_kernel_ι f τ w m n, ← Category.assoc, kernel.map, kernel.lift_ι,
      Category.assoc]

omit [Preadditive C] [HasKernels C] in
/-- `iterMor` commutes with a functor. -/
theorem iterMor_functor_map {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D) {X : ℕ → C}
    (τ : ∀ n, X (n + 1) ⟶ X n) :
    ∀ m n, iterMor (A := fun n => F.obj (X n)) (fun n => F.map (τ n)) m n = F.map (iterMor τ m n)
  | 0, n => (F.map_id _).symm
  | m + 1, n => by
    change F.map (τ (n + m)) ≫ iterMor (A := fun n => F.obj (X n)) (fun n => F.map (τ n)) m n =
      F.map (τ (n + m) ≫ iterMor τ m n)
    rw [iterMor_functor_map F τ m n, F.map_comp]

end Generic

section Sheaf

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (χ : Gal(Qb/ℚ) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ))) {M : ℕ} [NeZero M]

/-- `η_* ∘ inflation` preserves finite limits. -/
instance coeffFunctorQ_preservesFiniteLimits :
    PreservesFiniteLimits (coeffFunctor (K := ℚ) (M := M) Qb (MonoidHom.id _) continuous_id) := by
  have : PreservesLimitsOfSize (etaleDirectImage (coeffEta (K := ℚ) (M := M)) AddCommGrpCat) :=
    (etaleInverseImageAdjunction (coeffEta (K := ℚ) (M := M))).rightAdjoint_preservesLimits
  have : PreservesFiniteLimits (ZInQ.Contrib.EtaleGaloisComparison.galoisSheaf
      (coeffEta (K := ℚ) (M := M)) Qb) := comp_preservesFiniteLimits _ _
  exact comp_preservesFiniteLimits _ _

/-- The module-level statement for the categorical kernel in discrete modules. -/
theorem conc_mod_ker_iter {a : cycIwasawaRing} (ha : a ≠ 0) (n : ℕ) :
    ∃ m, kernel.ι ((concS E χ hχ).act (n + m) (seqRingLimProj cycTransition (n + m) a)).asHom ≫
      iterMor (concS E χ hχ).trans m n = 0 := by
  obtain ⟨m, hm⟩ := conc_kernel_proZero E χ hχ ha n
  refine ⟨m, ?_⟩
  apply ObjectProperty.hom_ext
  apply Action.Hom.ext
  ext z
  have hz : concActFun E χ hχ (n + m) (seqRingLimProj cycTransition (n + m) a)
      ((kernel.ι ((concS E χ hχ).act (n + m) (seqRingLimProj cycTransition (n + m) a)).asHom).hom.hom.hom z) = 0 := by
    have h := congrArg (fun g => g.hom.hom.hom z)
      (kernel.condition ((concS E χ hχ).act (n + m) (seqRingLimProj cycTransition (n + m) a)).asHom)
    exact h
  have h1 := hm ⟨_, hz⟩
  have h2 := congrArg Subtype.val h1
  rw [coe_iterT'_concKerTrans] at h2
  exact h2

/-- **`hK` for the concrete system.** -/
theorem conc_hK {a : cycIwasawaRing} (ha : a ≠ 0) :
    ∀ n, ∃ m, iterMor (A := fun n => kernel (actMor (act := coeffAct (K := ℚ) (M := M) Qb
        (MonoidHom.id _) continuous_id (concS E χ hχ)) a n))
      (fun n => kernel.map (actMor (act := coeffAct (K := ℚ) (M := M) Qb (MonoidHom.id _)
          continuous_id (concS E χ hχ)) a (n + 1))
        (actMor (act := coeffAct (K := ℚ) (M := M) Qb (MonoidHom.id _) continuous_id
          (concS E χ hχ)) a n)
        (coeffτ (K := ℚ) (M := M) Qb (MonoidHom.id _) continuous_id (concS E χ hχ) n)
        (coeffτ (K := ℚ) (M := M) Qb (MonoidHom.id _) continuous_id (concS E χ hχ) n)
        (actMor_comm (conc_hc (M := M) E χ hχ) a n)) m n = 0 := by
  intro n
  obtain ⟨m, hm⟩ := conc_mod_ker_iter E χ hχ ha n
  refine ⟨m, ?_⟩
  rw [← cancel_mono (kernel.ι _), zero_comp, iterMor_kernel_ι]
  set F := coeffFunctor (K := ℚ) (M := M) Qb (MonoidHom.id _) continuous_id
  set f := ((concS E χ hχ).act (n + m) (seqRingLimProj cycTransition (n + m) a)).asHom
  have hτ : iterMor (coeffτ (K := ℚ) (M := M) Qb (MonoidHom.id _) continuous_id (concS E χ hχ)) m n =
      F.map (iterMor (concS E χ hχ).trans m n) :=
    iterMor_functor_map F (concS E χ hχ).trans m n
  have hι : kernel.ι (F.map f) = (PreservesKernel.iso F f).inv ≫ F.map (kernel.ι f) := by
    rw [Iso.eq_inv_comp, PreservesKernel.iso_hom, kernelComparison_comp_ι]
  change kernel.ι (F.map f) ≫ _ = 0
  rw [hτ, hι, Category.assoc, ← F.map_comp, hm, F.map_zero, comp_zero]

end Sheaf

end ZInQ.Contrib.K16CoeffSheaf
