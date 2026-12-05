import ZInQKernel.Contrib.OneProof.Ms3StageInverse.GLam
import ZInQKernel.Contrib.OneProof.Ms7Mx.E4.Genuine

/-!
# The chain places of the stage comparison: a uniform bound on cohomology

Manuscript `diophantine_zq.tex`, Lemma 8.8 (tex 3904–3938), the unramified condition at the places
of the chain (tex 3470–3498) and (5.7c) (tex 5315–5335).

At a place `q = P.pl j` of the chain, the stage comparison of `Ms7Mx.E4` maps the `2`-adic Kummer
condition `[T₂E → Z_q ⊔ B¹]` into the unramified condition `[M_s --(Φ−1)--> M_s]` of the stage,
modulo `t` (`E4.chainCondModT`). After the base change along the fibre `fib0 : A_s → ℤ/2^s`, the
cohomology of both complexes is killed by one scalar `μ_j ∈ ℤ₂`, independent of the stage: the
determinant of `F̃ − 1` on `T₂E`, for the Frobenius lift `F̃ = E4.chnFrob q`. So every chain map
between them is invertible up to `μ_j` on cohomology (`GLamQI`), in particular the base change of
`ch.F j` for every input `ch` of piece (c).

* `adj2` (definition): `(tr g) − g`, the adjugate of an endomorphism of a free module of rank `2`;
  `apply_adj2`, `adj2_apply_comm` (PROVED): `g ∘ adj2 g = det g`.
* `chainMu` (definition): `det (F̃ − 1)` on `T₂E`.
* `chainMu_smul_eq_d` (PROVED): `μ_j` times a cocycle of `Z_q ⊔ B¹` is a coboundary (the cocycle
  vanishes on inertia, so it is determined by its value at `F̃`).
* **`chainCondModT_bc_gLamQI`** (PROVED): the base change of `ch.F j` is invertible up to `μ_j` on
  cohomology in all degrees.

Kinds: definitions and PROVED. No inputs (the hypothesis (c2) is the argument `hleaf`).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3StageInverseChain

open TensorProduct
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.BaseZeroLimit (twoAdicStage)
open ZInQ.Contrib.OneProof.MsHeegnerStages (bcCx bcCx_d Rz fib0)
open ZInQ.Contrib.OneProof.Ms3StageInverse (GLamQI)
open scoped PowerSeries.WithPiTopology

/-! ### Reduction modulo `2^s` -/

section Quot

variable (s : ℕ) {M : Type*} [AddCommGroup M] [Module ℤ_[2] M]

/-- **Every element of `ℤ₂/2^s ⊗ M` is `1 ⊗ m`.** PROVED. -/
theorem exists_one_tmul (z : Rz s ⊗[ℤ_[2]] M) : ∃ m : M, (1 : Rz s) ⊗ₜ[ℤ_[2]] m = z := by
  obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _
    (quotTensorEquivQuotSMul M (twoAdicStage s) z)
  refine ⟨m, ?_⟩
  rw [← quotTensorEquivQuotSMul_symm_mk, hm, LinearEquiv.symm_apply_apply]

/-- **`1 ⊗ m = 0` in `ℤ₂/2^s ⊗ M` only if `m` is divisible by `2^s`.** PROVED. -/
theorem eq_two_pow_smul_of_one_tmul_eq_zero {m : M} (h : (1 : Rz s) ⊗ₜ[ℤ_[2]] m = 0) :
    ∃ m' : M, m = (2 : ℤ_[2]) ^ s • m' := by
  have h1 := congrArg (quotTensorEquivQuotSMul M (twoAdicStage s)) h
  have e1 : (1 : Rz s) = Ideal.Quotient.mk (twoAdicStage s) 1 := (map_one _).symm
  rw [map_zero, e1, quotTensorEquivQuotSMul_mk_tmul, one_smul,
    Submodule.Quotient.mk_eq_zero] at h1
  change m ∈ Ideal.span {(2 : ℤ_[2]) ^ s} • (⊤ : Submodule ℤ_[2] M) at h1
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at h1
  obtain ⟨b, _, hb⟩ := h1
  exact ⟨b, hb.symm⟩

/-- **`1 ⊗ 2^s m = 0`** in `ℤ₂/2^s ⊗ M`. PROVED. -/
theorem one_tmul_two_pow_smul (m : M) :
    (1 : Rz s) ⊗ₜ[ℤ_[2]] ((2 : ℤ_[2]) ^ s • m) = 0 := by
  rw [← TensorProduct.smul_tmul]
  have e : (2 : ℤ_[2]) ^ s • (1 : Rz s) = 0 := by
    rw [Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  rw [e, TensorProduct.zero_tmul]

/-- **`μ • (1 ⊗ m) = 1 ⊗ μ m`** for `μ ∈ ℤ₂`. PROVED. -/
theorem algebraMap_smul_one_tmul (μ : ℤ_[2]) (m : M) :
    algebraMap ℤ_[2] (Rz s) μ • ((1 : Rz s) ⊗ₜ[ℤ_[2]] m) = (1 : Rz s) ⊗ₜ[ℤ_[2]] (μ • m) := by
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← TensorProduct.smul_tmul,
    Algebra.smul_def, mul_one]

end Quot

section Surj

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {N : Type*} [AddCommGroup N]
  [Module A N]

/-- **Along a surjective `A → B`, every element of `B ⊗[A] N` is `1 ⊗ n`.** PROVED. -/
theorem exists_one_tmul_of_surjective (h : Function.Surjective (algebraMap A B))
    (z : B ⊗[A] N) : ∃ n : N, (1 : B) ⊗ₜ[A] n = z := by
  induction z using TensorProduct.inductionOn with
  | tmul b m =>
    obtain ⟨a, rfl⟩ := h b
    refine ⟨a • m, ?_⟩
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
  | add x y hx hy =>
    obtain ⟨n, rfl⟩ := hx
    obtain ⟨n', rfl⟩ := hy
    exact ⟨n + n', TensorProduct.tmul_add _ _ _⟩

/-- **`1 ⊗ r n = r • (1 ⊗ n)`** in `B ⊗[A] N`. PROVED. -/
theorem one_tmul_smul (r : A) (n : N) :
    (1 : B) ⊗ₜ[A] (r • n) = algebraMap A B r • ((1 : B) ⊗ₜ[A] n) := by
  rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, TensorProduct.smul_tmul',
    smul_eq_mul, mul_one]

/-- An element of `B ⊗[A] N` with `N` trivial vanishes. PROVED. -/
theorem tensor_eq_zero_of_subsingleton [Subsingleton N] (z : B ⊗[A] N) : z = 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul b m => rw [Subsingleton.elim m 0, TensorProduct.tmul_zero]
  | add x y hx hy => rw [hx, hy, add_zero]

end Surj

/-! ### The adjugate in rank `2` -/

section Adj

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- **The adjugate `(tr g) − g`** of an endomorphism of a free module of rank `2`. Definition. -/
def adj2 (g : M →ₗ[R] M) : M →ₗ[R] M :=
  LinearMap.trace R M g • LinearMap.id - g

theorem adj2_apply (g : M →ₗ[R] M) (m : M) : adj2 g m = LinearMap.trace R M g • m - g m :=
  rfl

/-- `g` commutes with its adjugate. PROVED. -/
theorem adj2_apply_comm (g : M →ₗ[R] M) (m : M) : adj2 g (g m) = g (adj2 g m) := by
  rw [adj2_apply, adj2_apply, map_sub, map_smul]

/-- **The adjugate argument, abstractly**: if `φ` intertwines `g` with `ψ` and `g ∘ adj g = μ`, then
`φ (g u) = 0` forces `φ (μ u) = 0`. PROVED. -/
theorem map_smul_eq_zero_of_adj2 {S V : Type*} [Semiring S] [AddCommGroup V] [Module S V]
    (g : M →ₗ[R] M) (μ : R) (hμ : ∀ m, g (adj2 g m) = μ • m) (φ : M →+ V) (σ : R → S)
    (hφ : ∀ (a : R) m, φ (a • m) = σ a • φ m)
    (ψ : V →+ V) (hcomm : ∀ m, φ (g m) = ψ (φ m)) (m : M) (h : φ (g m) = 0) :
    φ (μ • m) = 0 := by
  rw [← hμ, ← adj2_apply_comm, adj2_apply, map_sub, hφ, h, smul_zero, zero_sub, hcomm, h,
    map_zero, neg_zero]

/-- **Cayley–Hamilton in rank `2`**: `g (adj g m) = det g • m`. PROVED. -/
theorem apply_adj2 (b : Module.Basis (Fin 2) R M) (g : M →ₗ[R] M) (m : M) :
    g (adj2 g m) = LinearMap.det g • m := by
  have key : LinearMap.toMatrix b b (g ∘ₗ adj2 g) =
      LinearMap.toMatrix b b (LinearMap.det g • LinearMap.id) := by
    have hdet : LinearMap.det g = LinearMap.toMatrix b b g 0 0 * LinearMap.toMatrix b b g 1 1 -
        LinearMap.toMatrix b b g 0 1 * LinearMap.toMatrix b b g 1 0 := by
      rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    rw [LinearMap.toMatrix_comp b b b, adj2, map_sub, map_smul, map_smul, LinearMap.toMatrix_id,
      LinearMap.trace_eq_matrix_trace R b, hdet]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have h := congrArg (fun f => f m) ((LinearMap.toMatrix b b).injective key)
  simpa using h

end Adj

/-! ### The Frobenius lift on `T₂E` and the scalar `μ` -/

section Tate

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Manuscript.RC53Assist.CentralKummer
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.UnramifiedComplex (resUr resUr_surjective frobElt eUr
  closure_frob_eq_top)
open ZInQ.Contrib.OneProof.Ms7Mx.E4 (chnFrob chnFrob_spec chn_cocycle chn_eq_zero_of_eq_add
  chn_inertia_tate chn_vanish)

attribute [local instance] levTop

variable {K : Type} [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))
  (W : WeierstrassCurve K) [W.IsElliptic]

/-- **`T₂E` with `G_{K_q}` acting through `G_{K_q} → G_{K,S}`.** Definition (abbreviation). -/
abbrev Tq (q : HeightOneSpectrum (𝓞 K)) : Type :=
  ResMod (locMap K S q) (TateS K S W)

/-- **The Frobenius lift `F̃` at `q` acting on `T₂E`**, a `ℤ₂`-linear endomorphism. Definition. -/
def frobT (q : HeightOneSpectrum (𝓞 K)) : Tq S W q →ₗ[ℤ_[2]] Tq S W q where
  toFun m := chnFrob q • m
  map_add' := smul_add _
  map_smul' a m := smul_comm _ a m

omit [W.IsElliptic] in
theorem frobT_apply (q : HeightOneSpectrum (𝓞 K)) (m : Tq S W q) :
    frobT S W q m = chnFrob q • m :=
  rfl

/-- **The scalar `μ_q = det(F̃ − 1)` on `T₂E`**, independent of the stage. Definition. -/
def tateMu (q : HeightOneSpectrum (𝓞 K)) : ℤ_[2] :=
  LinearMap.det (frobT S W q - 1)

/-- The identification of `T₂E` with its restriction to `G_{K_q}`. Definition. -/
def tqEquiv (q : HeightOneSpectrum (𝓞 K)) : TateS K S W ≃ₗ[ℤ_[2]] Tq S W q where
  toFun m := m
  invFun m := m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The value `u(g)` of a `1`-cochain with values in `T₂E`. Definition. -/
abbrev evAt {q : HeightOneSpectrum (𝓞 K)} (u : contCochain ℤ_[2] (Gloc K q) (Tq S W q) 1)
    (g : Gloc K q) : Tq S W q :=
  cfun u (fun _ => g)

variable {S W}

omit [W.IsElliptic] in
/-- **A cocycle vanishing on inertia, and at `F̃` modulo `2ⁿ`, vanishes modulo `2ⁿ`**: its zero set
at level `n` is a closed subgroup containing `F̃` and the inertia, and the powers of the Frobenius
are dense in `Gal(K_q^{ur}/K_q) ≃ ℤ̂`. PROVED. -/
theorem proj_cocycle_eq_zero_of_frob (q : HeightOneSpectrum (𝓞 K)) (ev : Gloc K q → Tq S W q)
    (hc : Continuous ev) (hev : ∀ a b : Gloc K q, ev (a * b) = a • ev b + ev a)
    (hI : ∀ σ : Gloc K q, resUr K q σ = 1 → ev σ = 0) (n : ℕ)
    (hF : (projLev n : TateS K S W →+ Lev K S W n) (ev (chnFrob q)) = 0) (g : Gloc K q) :
    (projLev n : TateS K S W →+ Lev K S W n) (ev g) = 0 := by
  let p : Tq S W q →+ Lev K S W n := projLev n
  have hp : ∀ (a : Gloc K q) (m : Tq S W q), p (a • m) = locMap K S q a • p m := fun _ _ => rfl
  have h1 : ev 1 = 0 := by
    have h := hev 1 1
    rw [mul_one, one_smul] at h
    exact chn_eq_zero_of_eq_add h
  let H : Subgroup (Gloc K q) :=
    { carrier := {a | p (ev a) = 0}
      mul_mem' := by
        intro a b ha hb
        change p (ev (a * b)) = 0
        change p (ev a) = 0 at ha
        change p (ev b) = 0 at hb
        rw [hev a b, map_add, hp, hb, ha, smul_zero, add_zero]
      one_mem' := by
        change p (ev 1) = 0
        rw [h1, map_zero]
      inv_mem' := by
        intro a ha
        change p (ev a⁻¹) = 0
        change p (ev a) = 0 at ha
        have h := hev a a⁻¹
        rw [mul_inv_cancel, h1] at h
        have h2 := congrArg p h
        rw [map_zero, map_add, hp, ha, add_zero] at h2
        have h3 := congrArg (fun m => (locMap K S q a)⁻¹ • m) h2
        simp only [smul_zero, inv_smul_smul] at h3
        exact h3.symm }
  have hcl : IsClosed (H : Set (Gloc K q)) := by
    have hc' : Continuous fun a : Gloc K q => p (ev a) := (continuous_projLev n).comp hc
    exact IsClosed.preimage hc' (isClosed_discrete {0})
  have : CompactSpace (Gloc K q) :=
    inferInstanceAs (CompactSpace (AlgebraicClosure (q.adicCompletion K) ≃ₐ[q.adicCompletion K]
      AlgebraicClosure (q.adicCompletion K)))
  have : T2Space (ZInQ.Contrib.CloudB3RC53.RankCounts.GUr K q) := krullTopology_t2
  have himg : IsClosed ((H.map (resUr K q).toMonoidHom :
      Subgroup (ZInQ.Contrib.CloudB3RC53.RankCounts.GUr K q)) :
        Set (ZInQ.Contrib.CloudB3RC53.RankCounts.GUr K q)) := by
    rw [Subgroup.coe_map]
    exact (hcl.isCompact.image (resUr K q).continuous).isClosed
  have hFm : frobElt (eUr K q) ∈ H.map (resUr K q).toMonoidHom := by
    refine ⟨chnFrob q, ?_, chnFrob_spec q⟩
    exact hF
  have htop := Subgroup.topologicalClosure_minimal _
    ((Subgroup.closure_le _).2 (Set.singleton_subset_iff.2 hFm)) himg
  rw [closure_frob_eq_top] at htop
  obtain ⟨h, hH, hρ⟩ := htop (Subgroup.mem_top (resUr K q g))
  have hρ' : resUr K q h = resUr K q g := hρ
  have hIg : h⁻¹ * g ∈ H := by
    change p (ev (h⁻¹ * g)) = 0
    have hres : resUr K q (h⁻¹ * g) = 1 := by
      rw [map_mul, map_inv, hρ', inv_mul_cancel]
    rw [hI _ hres, map_zero]
  have hg := H.mul_mem hH hIg
  rw [mul_inv_cancel_left] at hg
  have hg' : p (ev g) = 0 := hg
  exact hg'

omit [W.IsElliptic] in
/-- **A cocycle vanishing on inertia and at `F̃` vanishes** (all levels of
`proj_cocycle_eq_zero_of_frob`). PROVED. -/
theorem cocycle_eq_zero_of_frob (q : HeightOneSpectrum (𝓞 K)) (ev : Gloc K q → Tq S W q)
    (hc : Continuous ev) (hev : ∀ a b : Gloc K q, ev (a * b) = a • ev b + ev a)
    (hI : ∀ σ : Gloc K q, resUr K q σ = 1 → ev σ = 0)
    (hF : ev (chnFrob q) = 0) (g : Gloc K q) : ev g = 0 :=
  TateS.ext' fun n => congrArg Subtype.val
    (proj_cocycle_eq_zero_of_frob q ev hc hev hI n (by rw [hF]; exact map_zero _) g)

end Tate

/-! ### The stage: `μ_j` kills the cohomology of the Kummer condition -/

section Stage

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Manuscript.RC53Assist.CentralKummer
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.UnramifiedComplex (resUr)
open ZInQ.Contrib.OneProof.Ms7Mx.E4 (chnFrob chn_inertia_tate chn_vanish TateKummerUnramifiedAt)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (basisK)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ) (S : Set (HeightOneSpectrum (𝓞 C.K)))

/-- **The scalar `μ_j = det(F̃ − 1)` on `T₂E` at the place `P.pl j` of the chain**, independent of
the stage. Definition. -/
def chainMu (j : P.ι × Bool) : ℤ_[2] :=
  tateMu S ((Ecurve ℓ).baseChange C.K) (P.pl j)

variable {S}
variable (hFull : ∀ n : ℕ, FullTorsion C.K S ((Ecurve ℓ).baseChange C.K) (2 ^ n))

open scoped Classical in
/-- **`μ_j` times a cocycle of `Z_q ⊔ B¹` is a coboundary**: `μ u(g) = g w − w` with
`w = adj(F̃ − 1) u(F̃)`. Both sides are cocycles vanishing on inertia (the hypothesis (c2) and
`chn_inertia_tate`) with the same value at `F̃` (Cayley–Hamilton in rank `2`). PROVED. -/
theorem chainMu_smul_evAt (s : ℕ) (hSs : S ⊆ P.S s) (j : P.ι × Bool)
    (hleaf : TateKummerUnramifiedAt (S := S) ((Ecurve ℓ).baseChange C.K) hFull (P.pl j))
    (u : contCochain ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 1)
    (hu : u ∈ tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull (P.pl j) ⊔
      contB1 ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)))
    (g : Gloc C.K (P.pl j)) :
    chainMu P S j • evAt S ((Ecurve ℓ).baseChange C.K) u g =
      g • adj2 (frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) - 1)
          (evAt S ((Ecurve ℓ).baseChange C.K) u (chnFrob (P.pl j))) -
        adj2 (frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) - 1)
          (evAt S ((Ecurve ℓ).baseChange C.K) u (chnFrob (P.pl j))) := by
  have : HasFullTwoTorsion C.K S ((Ecurve ℓ).baseChange C.K) := ⟨hFull⟩
  obtain ⟨w, hw⟩ : ∃ w, adj2 (frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) - 1)
      (evAt S ((Ecurve ℓ).baseChange C.K) u (chnFrob (P.pl j))) = w := ⟨_, rfl⟩
  have hFw : frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) w - w =
      chainMu P S j • evAt S ((Ecurve ℓ).baseChange C.K) u (chnFrob (P.pl j)) := by
    have h := apply_adj2 ((basisK S (Ecurve ℓ)).map (tqEquiv S ((Ecurve ℓ).baseChange C.K) (P.pl j)))
      (frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) - 1)
      (evAt S ((Ecurve ℓ).baseChange C.K) u (chnFrob (P.pl j)))
    rw [hw, LinearMap.sub_apply, Module.End.one_apply] at h
    exact h
  rw [hw]
  have hdu : contD ℤ_[2] (Gloc C.K (P.pl j)) (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) 1 u = 0 :=
    (Submodule.mem_bot ℤ_[2]).1
      (condP_d_mem _ (tateKummerZ_cocycle ((Ecurve ℓ).baseChange C.K) hFull (P.pl j)) 1 u hu)
  have hcu : Continuous fun a : Gloc C.K (P.pl j) => evAt S ((Ecurve ℓ).baseChange C.K) u a :=
    (mem_contCochain.1 u.2).comp (continuous_pi fun _ => continuous_id)
  have : ContinuousSub (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) :=
    inferInstanceAs (ContinuousSub (TateS C.K S ((Ecurve ℓ).baseChange C.K)))
  refine sub_eq_zero.1 (cocycle_eq_zero_of_frob (P.pl j)
    (fun a => chainMu P S j • evAt S ((Ecurve ℓ).baseChange C.K) u a - (a • w - w))
    (((continuous_const_smul _).comp hcu).sub ((continuous_id.smul continuous_const).sub
      continuous_const)) ?_ ?_ ?_ g)
  · intro a b
    have hc : evAt S ((Ecurve ℓ).baseChange C.K) u (a * b) =
        a • evAt S ((Ecurve ℓ).baseChange C.K) u b + evAt S ((Ecurve ℓ).baseChange C.K) u a :=
      ZInQ.Contrib.OneProof.Ms7Mx.E4.chn_cocycle u hdu a b
    rw [hc, smul_add, smul_sub, smul_sub, ← smul_comm a (chainMu P S j), mul_smul]
    abel
  · intro σ hσ
    have h0 : evAt S ((Ecurve ℓ).baseChange C.K) u σ = 0 := chn_vanish P hFull s hSs j hleaf u hu σ hσ
    have h1 : σ • w = w := chn_inertia_tate P hFull s hSs j σ hσ w
    rw [h0, smul_zero, h1, sub_self, sub_zero]
  · rw [sub_eq_zero]
    exact hFw.symm

/-! ### The fibre of the stage at a place of the chain -/

open ZInQ.Contrib.OneProof.Ms7Mx.E4 (stageCoefLoc stageCoefLoc_defect stageCoef stageCoef_apply
  chnToX chn_frob_toX famMk famMk_smul famMk_add smul_famM stageTors fib0_t fib0_algebraMap
  tmul_smul_eq_zero)

/-- **`fib0 : A_s → ℤ/2^s` is surjective.** PROVED. -/
theorem fib0_surjective (s : ℕ) : Function.Surjective (fib0 s) := by
  intro b
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact ⟨algebraMap ℤ_[2] (StageRing s) a, fib0_algebraMap s a⟩

/-- **The coefficient map is surjective after the base change to the fibre** (generic form, for
any `A_s`-linear `ψ` out of `M_s`): `1 ⊗ ψ m = 1 ⊗ ψ (c t)` for some `t`, since
`M_s = (A_s ⊗ E[2^s])(α)` and `T₂E → E[2^s]` is onto. PROVED. -/
theorem exists_coef_tmul_aux (s : ℕ) {V : Type*} [AddCommGroup V] [Module (StageRing s) V]
    (ψ : famM P s s →ₗ[StageRing s] V) :
    letI := (fib0 s).toAlgebra
    ∀ m : famM P s s, ∃ t : TateS C.K S ((Ecurve ℓ).baseChange C.K),
      (1 : Rz s) ⊗ₜ[StageRing s] ψ (stageCoef P hFull s t) =
        (1 : Rz s) ⊗ₜ[StageRing s] ψ m := by
  let _ : Algebra (StageRing s) (Rz s) := (fib0 s).toAlgebra
  have : HasFullTwoTorsion C.K S ((Ecurve ℓ).baseChange C.K) := ⟨hFull⟩
  intro m
  obtain ⟨z, rfl⟩ : ∃ z, famMk P s z = m :=
    ⟨(ZInQ.Manuscript.RC.CoefModules.CoefMod.equiv _ _ _).symm m,
      (ZInQ.Manuscript.RC.CoefModules.CoefMod.equiv _ _ _).apply_symm_apply m⟩
  induction z using TensorProduct.inductionOn with
  | tmul a e =>
    obtain ⟨t, ht⟩ : ∃ t : TateS C.K S ((Ecurve ℓ).baseChange C.K),
        stageTors P hFull s (projLev s t) = e := by
      obtain ⟨t, ht⟩ := projLev_surjective (K := C.K) (S := S)
        (W := (Ecurve ℓ).baseChange C.K) s ((stageTors P hFull s).symm e)
      exact ⟨t, by rw [ht, AddEquiv.apply_symm_apply]⟩
    obtain ⟨r, hr⟩ := (ZInQ.Manuscript.RC.Limits.stageEquiv s).surjective a
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (fib0 s r)
    refine ⟨b • t, ?_⟩
    have e1 : famMk P s (a ⊗ₜ[ℤ] e) = r • stageCoef P hFull s t := by
      rw [smul_famM, hr, stageCoef_apply, ht, ← famMk_smul, TensorProduct.smul_tmul', smul_eq_mul,
        mul_one]
    rw [e1, LinearMap.map_smulₛₗ, map_smul, map_smul, one_tmul_smul, one_tmul_smul]
    congr 1
  | add x x' hx hx' =>
    obtain ⟨u, hu⟩ := hx
    obtain ⟨u', hu'⟩ := hx'
    refine ⟨u + u', ?_⟩
    rw [map_add, map_add, TensorProduct.tmul_add, hu, hu', famMk_add P s x x', map_add,
      TensorProduct.tmul_add]

/-- **The coefficient map is surjective after the base change to the fibre**: every element of
`ℤ/2^s ⊗ M_s` is `1 ⊗ c(u)`. PROVED. -/
theorem exists_coef_tmul (s : ℕ) (j : P.ι × Bool) :
    letI := (fib0 s).toAlgebra
    ∀ y : Rz s ⊗[StageRing s] (famX P s s j), ∃ u : Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j),
      (1 : Rz s) ⊗ₜ[StageRing s] chnToX P s j (stageCoefLoc P hFull s (P.pl j) u) = y := by
  let _ : Algebra (StageRing s) (Rz s) := (fib0 s).toAlgebra
  intro y
  obtain ⟨m, rfl⟩ := exists_one_tmul_of_surjective (fib0_surjective s) y
  obtain ⟨t, ht⟩ := exists_coef_tmul_aux P hFull s (chnToX P s j) m
  exact ⟨(tqEquiv S ((Ecurve ℓ).baseChange C.K) (P.pl j)) t, ht⟩

open ZInQ.Contrib.CloudB3RC53.UnramifiedComplex (frob eUr rel01 frobCx isZero_X)
open ZInQ.Contrib.OneProof.Ms7Mx.E4 (chnIn0 chnIn1 chn_d_In0 chn_iso_inv_hom)

/-- **The coefficient map intertwines `F̃` and `Φ` after the base change to the fibre**: the action
defect of `c` lies in `t • M_s` (`stageCoefLoc_defect`), and `t ↦ 0`. PROVED. -/
theorem coef_frob_tmul (s : ℕ) (hh : Fam.h x = 1) (hSs : S ⊆ P.S s) (j : P.ι × Bool)
    (u : Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) :
    letI := (fib0 s).toAlgebra
    (1 : Rz s) ⊗ₜ[StageRing s]
        (frob (eUr C.K (P.place s j).1) (famX P s s j)
            (chnToX P s j (stageCoefLoc P hFull s (P.pl j) u)) -
          chnToX P s j (stageCoefLoc P hFull s (P.pl j) u)) =
      (1 : Rz s) ⊗ₜ[StageRing s] chnToX P s j (stageCoefLoc P hFull s (P.pl j)
        (frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) u - u)) := by
  let _ : Algebra (StageRing s) (Rz s) := (fib0 s).toAlgebra
  obtain ⟨z, hz⟩ := stageCoefLoc_defect P hFull s hh hSs (P.pl j) (chnFrob (P.pl j)) u
  have key : chnFrob (P.pl j) • stageCoefLoc P hFull s (P.pl j) u -
      stageCoefLoc P hFull s (P.pl j) u - stageCoefLoc P hFull s (P.pl j)
        (frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) u - u) =
      ZInQ.Manuscript.RC.Wiring.stageMk s PowerSeries.X • z := by
    rw [map_sub, ← hz, frobT_apply]
    abel
  rw [chn_frob_toX, ← sub_eq_zero, ← TensorProduct.tmul_sub, ← map_sub, ← map_sub, key, map_smul]
  exact tmul_smul_eq_zero (fib0_t s) 1 _

omit [(Ecurve ℓ).IsElliptic] in
/-- `chnIn0` is onto (an isomorphism onto degree `0`). PROVED. -/
theorem chnIn0_surjective (s : ℕ) (j : P.ι × Bool)
    (y : (genuineUq C.K (P.S s) (StageRing s) (P.place s j) (famX P s s j)).X 0) :
    ∃ w, chnIn0 P s j w = y := by
  let e := HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom
    (frob (eUr C.K (P.place s j).1) (famX P s s j) - 1)) rel01
  refine ⟨e.hom.hom y, ?_⟩
  show e.inv.hom (e.hom.hom y) = y
  exact congrArg (fun f => ModuleCat.Hom.hom f y) e.hom_inv_id

omit [(Ecurve ℓ).IsElliptic] in
/-- `chnIn1` is onto (an isomorphism onto degree `1`). PROVED. -/
theorem chnIn1_surjective (s : ℕ) (j : P.ι × Bool)
    (y : (genuineUq C.K (P.S s) (StageRing s) (P.place s j) (famX P s s j)).X 1) :
    ∃ w, chnIn1 P s j w = y := by
  let e := HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom
    (frob (eUr C.K (P.place s j).1) (famX P s s j) - 1)) rel01 (by decide)
  refine ⟨e.hom.hom y, ?_⟩
  show e.inv.hom (e.hom.hom y) = y
  exact congrArg (fun f => ModuleCat.Hom.hom f y) e.hom_inv_id

omit [(Ecurve ℓ).IsElliptic] in
/-- `chnIn1` has a left inverse. PROVED. -/
theorem exists_leftInv_chnIn1 (s : ℕ) (j : P.ι × Bool) :
    ∃ g : (genuineUq C.K (P.S s) (StageRing s) (P.place s j) (famX P s s j)).X 1 →ₗ[StageRing s]
      famX P s s j, ∀ w, g (chnIn1 P s j w) = w := by
  let e := HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom
    (frob (eUr C.K (P.place s j).1) (famX P s s j) - 1)) rel01 (by decide)
  exact ⟨e.hom.hom, fun w => chn_iso_inv_hom e w⟩

/-- **`ℤ₂`-scalars through the coefficient map after the base change**:
`1 ⊗ c(a u) = a • (1 ⊗ c u)`. PROVED. -/
theorem one_tmul_coef_smul (s : ℕ) (j : P.ι × Bool) (a : ℤ_[2])
    (u : Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) :
    letI := (fib0 s).toAlgebra
    (1 : Rz s) ⊗ₜ[StageRing s] chnToX P s j (stageCoefLoc P hFull s (P.pl j) (a • u)) =
      algebraMap ℤ_[2] (Rz s) a •
        ((1 : Rz s) ⊗ₜ[StageRing s] chnToX P s j (stageCoefLoc P hFull s (P.pl j) u)) := by
  let _ : Algebra (StageRing s) (Rz s) := (fib0 s).toAlgebra
  rw [LinearMap.map_smulₛₗ, map_smul, one_tmul_smul]
  congr 1

/-- The fibre `ℤ/2^s` as an `A_s`-algebra through `fib0`. Definition (a local instance). -/
abbrev fibAlg (s : ℕ) : Algebra (StageRing s) (Rz s) := (fib0 s).toAlgebra

attribute [local instance] fibAlg

/-- **The coefficient map after the base change to the fibre**: `u ↦ 1 ⊗ c(u)`. Definition. -/
def coefT (s : ℕ) (j : P.ι × Bool) :
    Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j) →+ Rz s ⊗[StageRing s] famX P s s j where
  toFun u := (1 : Rz s) ⊗ₜ[StageRing s] chnToX P s j (stageCoefLoc P hFull s (P.pl j) u)
  map_zero' := by rw [map_zero, map_zero, TensorProduct.tmul_zero]
  map_add' a b := by rw [map_add, map_add, TensorProduct.tmul_add]

theorem coefT_smul (s : ℕ) (j : P.ι × Bool) (a : ℤ_[2])
    (u : Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) :
    coefT P hFull s j (a • u) = algebraMap ℤ_[2] (Rz s) a • coefT P hFull s j u :=
  one_tmul_coef_smul P hFull s j a u

omit [(Ecurve ℓ).IsElliptic] in
theorem one_tmul_frob_sub (s : ℕ) (j : P.ι × Bool) (v : famX P s s j) :
    (1 : Rz s) ⊗ₜ[StageRing s] (frob (eUr C.K (P.place s j).1) (famX P s s j) v - v) =
      (frob (eUr C.K (P.place s j).1) (famX P s s j) - 1).baseChange (Rz s)
        ((1 : Rz s) ⊗ₜ[StageRing s] v) := by
  rw [LinearMap.baseChange_tmul]
  rfl

/-- **`c` intertwines `F̃ − 1` with `Φ − 1` after the base change.** PROVED. -/
theorem coefT_frob (s : ℕ) (hh : Fam.h x = 1) (hSs : S ⊆ P.S s) (j : P.ι × Bool)
    (u : Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) :
    coefT P hFull s j ((frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) - 1) u) =
      (frob (eUr C.K (P.place s j).1) (famX P s s j) - 1).baseChange (Rz s)
        (coefT P hFull s j u) :=
  (coef_frob_tmul P hFull s hh hSs j u).symm.trans (one_tmul_frob_sub P s j _)

include hFull in
/-- **`(F̃ − 1) ∘ adj(F̃ − 1) = μ_j`** on `T₂E` (Cayley–Hamilton in rank `2`). PROVED. -/
theorem frobT_adj (j : P.ι × Bool) (u : Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) :
    (frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) - 1)
      (adj2 (frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) - 1) u) = chainMu P S j • u := by
  have : HasFullTwoTorsion C.K S ((Ecurve ℓ).baseChange C.K) := ⟨hFull⟩
  exact apply_adj2 ((basisK S (Ecurve ℓ)).map (tqEquiv S ((Ecurve ℓ).baseChange C.K) (P.pl j))) _ u

include hFull in
/-- **Degree `0` of the fibre of the unramified condition**: `μ_j` kills `ker(Φ − 1)`. PROVED. -/
theorem tgt_deg0 (s : ℕ) (hh : Fam.h x = 1) (hSs : S ⊆ P.S s) (j : P.ι × Bool)
    (y : Rz s ⊗[StageRing s] (genuineUq C.K (P.S s) (StageRing s) (P.place s j)
      (famX P s s j)).X 0)
    (hy : ((genuineUq C.K (P.S s) (StageRing s) (P.place s j) (famX P s s j)).d 0 1
      rfl).baseChange (Rz s) y = 0) :
    algebraMap ℤ_[2] (Rz s) (chainMu P S j) • y = 0 := by
    let φ := coefT P hFull s j
    let ψ := ((frob (eUr C.K (P.place s j).1) (famX P s s j) - 1).baseChange
      (Rz s)).toAddMonoidHom
    have hφs : ∀ (a : ℤ_[2]) u, φ (a • u) = algebraMap ℤ_[2] (Rz s) a • φ u :=
      coefT_smul P hFull s j
    have hcomm : ∀ u, φ ((frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) - 1) u) = ψ (φ u) :=
      coefT_frob P hFull s hh hSs j
    have hfr := one_tmul_frob_sub P s j
    have hmu := frobT_adj P hFull j
    obtain ⟨y0, rfl⟩ := exists_one_tmul_of_surjective (fib0_surjective s) y
    obtain ⟨w, rfl⟩ := chnIn0_surjective P s j y0
    obtain ⟨u, hu⟩ := exists_coef_tmul P hFull s j ((1 : Rz s) ⊗ₜ[StageRing s] w)
    have hu' : φ u = (1 : Rz s) ⊗ₜ[StageRing s] w := hu
    have hGu : φ ((frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) - 1) u) = 0 := by
      rw [LinearMap.baseChange_tmul] at hy
      change (1 : Rz s) ⊗ₜ[StageRing s]
        (genuineUq C.K (P.S s) (StageRing s) (P.place s j) (famX P s s j)).d 0 1 rfl
          (chnIn0 P s j w) = 0 at hy
      rw [chn_d_In0] at hy
      obtain ⟨g, hg⟩ := exists_leftInv_chnIn1 P s j
      have h2 := congrArg (g.baseChange (Rz s)) hy
      rw [LinearMap.baseChange_tmul, hg, map_zero] at h2
      rw [hcomm, hu']
      exact (hfr w).symm.trans h2
    have hz : φ (chainMu P S j • u) = 0 :=
      map_smul_eq_zero_of_adj2 _ _ hmu φ (algebraMap ℤ_[2] (Rz s)) hφs ψ hcomm u hGu
    calc algebraMap ℤ_[2] (Rz s) (chainMu P S j) • ((1 : Rz s) ⊗ₜ[StageRing s] chnIn0 P s j w)
        = algebraMap ℤ_[2] (Rz s) (chainMu P S j) •
            (chnIn0 P s j).baseChange (Rz s) ((1 : Rz s) ⊗ₜ[StageRing s] w) := by
          rw [LinearMap.baseChange_tmul]
      _ = (chnIn0 P s j).baseChange (Rz s) (φ (chainMu P S j • u)) :=
          (LinearMap.map_smul ((chnIn0 P s j).baseChange (Rz s)) _ _).symm.trans
            (congrArg ((chnIn0 P s j).baseChange (Rz s))
              ((hφs (chainMu P S j) u).trans (congrArg _ hu')).symm)
      _ = 0 := (congrArg ((chnIn0 P s j).baseChange (Rz s)) hz).trans (map_zero _)
include hFull in
/-- **Degree `1` of the fibre of the unramified condition**: `μ_j` kills `coker(Φ − 1)`. PROVED. -/
theorem tgt_deg1 (s : ℕ) (hh : Fam.h x = 1) (hSs : S ⊆ P.S s) (j : P.ι × Bool)
    (y : Rz s ⊗[StageRing s] (genuineUq C.K (P.S s) (StageRing s) (P.place s j)
      (famX P s s j)).X 1) :
    ∃ y' : Rz s ⊗[StageRing s] (genuineUq C.K (P.S s) (StageRing s) (P.place s j)
        (famX P s s j)).X 0,
      algebraMap ℤ_[2] (Rz s) (chainMu P S j) • y =
        ((genuineUq C.K (P.S s) (StageRing s) (P.place s j) (famX P s s j)).d 0 1
          rfl).baseChange (Rz s) y' := by
    let φ := coefT P hFull s j
    let ψ := ((frob (eUr C.K (P.place s j).1) (famX P s s j) - 1).baseChange
      (Rz s)).toAddMonoidHom
    have hφs : ∀ (a : ℤ_[2]) u, φ (a • u) = algebraMap ℤ_[2] (Rz s) a • φ u :=
      coefT_smul P hFull s j
    have hcomm : ∀ u, φ ((frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) - 1) u) = ψ (φ u) :=
      coefT_frob P hFull s hh hSs j
    have hfr := one_tmul_frob_sub P s j
    have hmu := frobT_adj P hFull j
    obtain ⟨y1, rfl⟩ := exists_one_tmul_of_surjective (fib0_surjective s) y
    obtain ⟨w, rfl⟩ := chnIn1_surjective P s j y1
    obtain ⟨u, hu⟩ := exists_coef_tmul P hFull s j ((1 : Rz s) ⊗ₜ[StageRing s] w)
    have hu' : φ u = (1 : Rz s) ⊗ₜ[StageRing s] w := hu
    refine ⟨(1 : Rz s) ⊗ₜ[StageRing s] chnIn0 P s j (chnToX P s j (stageCoefLoc P hFull s (P.pl j)
      (adj2 (frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) - 1) u))), ?_⟩
    rw [LinearMap.baseChange_tmul]
    change _ = (1 : Rz s) ⊗ₜ[StageRing s]
      (genuineUq C.K (P.S s) (StageRing s) (P.place s j) (famX P s s j)).d 0 1 rfl
        (chnIn0 P s j (chnToX P s j (stageCoefLoc P hFull s (P.pl j)
          (adj2 (frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) - 1) u))))
    rw [chn_d_In0]
    calc algebraMap ℤ_[2] (Rz s) (chainMu P S j) • ((1 : Rz s) ⊗ₜ[StageRing s] chnIn1 P s j w)
        = (chnIn1 P s j).baseChange (Rz s)
            (algebraMap ℤ_[2] (Rz s) (chainMu P S j) • φ u) := by
          rw [hu', LinearMap.map_smul, LinearMap.baseChange_tmul]
      _ = (chnIn1 P s j).baseChange (Rz s) (ψ (φ
            (adj2 (frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) - 1) u))) := by
          rw [← hcomm, hmu, hφs]
      _ = _ := (congrArg ((chnIn1 P s j).baseChange (Rz s)) (hfr _).symm).trans
          (LinearMap.baseChange_tmul _ _ _)
include hFull in
/-- **`μ_j` kills the cohomology of the fibre of the unramified condition** `[E[2^s] --(Φ−1)-->
E[2^s]]`, in every degree: through the coefficient map, `Φ − 1` is `F̃ − 1` on `T₂E`, and
`(F̃ − 1) ∘ adj(F̃ − 1) = μ_j`. PROVED. -/
theorem tgt_mu_bound (s : ℕ) (hh : Fam.h x = 1) (hSs : S ⊆ P.S s) (j : P.ι × Bool)
    (i k : ℤ) (hik : i + 1 = k)
    (y : Rz s ⊗[StageRing s] (genuineUq C.K (P.S s) (StageRing s) (P.place s j)
      (famX P s s j)).X k)
    (hy : ((genuineUq C.K (P.S s) (StageRing s) (P.place s j) (famX P s s j)).d k
      (k + 1) rfl).baseChange (Rz s) y = 0) :
    ∃ y' : Rz s ⊗[StageRing s] (genuineUq C.K (P.S s) (StageRing s) (P.place s j)
        (famX P s s j)).X i,
      algebraMap ℤ_[2] (Rz s) (chainMu P S j) • y =
        ((genuineUq C.K (P.S s) (StageRing s) (P.place s j) (famX P s s j)).d i k
          hik).baseChange (Rz s) y' := by
  rcases (show k = 0 ∨ k = 1 ∨ (k ≠ 0 ∧ k ≠ 1) by omega) with rfl | rfl | ⟨h0, h1⟩
  · refine ⟨0, ?_⟩
    rw [map_zero]
    exact tgt_deg0 P hFull s hh hSs j y hy
  · obtain rfl : i = 0 := by omega
    exact tgt_deg1 P hFull s hh hSs j y
  · have : Subsingleton ((genuineUq C.K (P.S s) (StageRing s) (P.place s j)
        (famX P s s j)).X k) :=
      ModuleCat.isZero_iff_subsingleton.mp
        (isZero_X (frob (eUr C.K (P.place s j).1) (famX P s s j)) k h0 h1)
    refine ⟨0, ?_⟩
    rw [map_zero, tensor_eq_zero_of_subsingleton y, smul_zero]

/-! ### The source: the `2`-adic Kummer condition after the reduction modulo `2^s` -/

open ZInQ.Contrib.OneProof.Ms7Mx.E4 (chnEv0 chnEv1 chnEv1_d)

open scoped Classical in
omit [(Ecurve ℓ).IsElliptic] in
/-- The Kummer condition vanishes outside the degrees `0` and `1`. PROVED. -/
theorem src_subsingleton [(Ecurve ℓ).IsElliptic] (j : P.ι × Bool) (k : ℤ) (h0 : k ≠ 0)
    (h1 : k ≠ 1) :
    Subsingleton ((tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull (P.pl j)).X k) := by
  rcases k with (_ | _ | n) | n
  · exact absurd rfl h0
  · exact absurd rfl h1
  · show Subsingleton ↥(⊥ : Submodule ℤ_[2] (contCochain ℤ_[2] (Gloc C.K (P.pl j))
      (Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j)) (n + 2)))
    infer_instance
  · show Subsingleton PUnit
    infer_instance

open scoped Classical in
/-- **Degree `1` of the Kummer condition modulo `2^s`**: `μ_j` times every element is a
coboundary (`chainMu_smul_evAt`). PROVED. -/
theorem src_deg1 (s : ℕ) (hSs : S ⊆ P.S s) (j : P.ι × Bool)
    (hleaf : TateKummerUnramifiedAt (S := S) ((Ecurve ℓ).baseChange C.K) hFull (P.pl j))
    (x : Rz s ⊗[ℤ_[2]] (tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull (P.pl j)).X 1) :
    ∃ x' : Rz s ⊗[ℤ_[2]] (tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull (P.pl j)).X 0,
      algebraMap ℤ_[2] (Rz s) (chainMu P S j) • x =
        ((tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull (P.pl j)).d 0 1
          rfl).baseChange (Rz s) x' := by
  obtain ⟨x1, rfl⟩ := exists_one_tmul s x
  have hu := (condOne _ _ x1).2
  refine ⟨(1 : Rz s) ⊗ₜ[ℤ_[2]] ofCondZero _ _ (constCochain
    (adj2 (frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) - 1)
      (evAt S ((Ecurve ℓ).baseChange C.K) (condOne _ _ x1).1 (chnFrob (P.pl j))))), ?_⟩
  rw [algebraMap_smul_one_tmul, LinearMap.baseChange_tmul]
  refine congrArg _ (Subtype.ext ?_)
  refine Eq.trans ?_ (cocycleCondition_d₀ _ _ _).symm
  refine Subtype.ext (funext fun v => ?_)
  have hv : v = fun _ => v 0 := funext fun i => by rw [Fin.fin_one_eq_zero i]
  rw [hv]
  exact (chainMu_smul_evAt P hFull s hSs j hleaf _ hu (v 0)).trans
    (cfun_contD_constCochain (k := ℤ_[2]) (G := Gloc C.K (P.pl j))
      (M := Tq S ((Ecurve ℓ).baseChange C.K) (P.pl j))
      (adj2 (frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) - 1)
        (evAt S ((Ecurve ℓ).baseChange C.K) (condOne _ _ x1).1 (chnFrob (P.pl j))))
      (fun _ => v 0)).symm

open scoped Classical in
/-- **Degree `0` of the Kummer condition modulo `2^s`**: `μ_j` kills its cocycles (a cocycle
modulo `2^s` has `(F̃ − 1) u() ∈ 2^s T₂E`, and `μ_j = adj(F̃ − 1)(F̃ − 1)`). PROVED. -/
theorem src_deg0 (s : ℕ) (j : P.ι × Bool)
    (x : Rz s ⊗[ℤ_[2]] (tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull (P.pl j)).X 0)
    (hx : ((tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull (P.pl j)).d 0 1
      rfl).baseChange (Rz s) x = 0) :
    algebraMap ℤ_[2] (Rz s) (chainMu P S j) • x = 0 := by
  obtain ⟨x0, rfl⟩ := exists_one_tmul s x
  rw [LinearMap.baseChange_tmul] at hx
  obtain ⟨m', hm'⟩ := eq_two_pow_smul_of_one_tmul_eq_zero s hx
  have h1 : frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) (chnEv0 _ _ x0) - chnEv0 _ _ x0 =
      (2 : ℤ_[2]) ^ s • chnEv1 _ _ (chnFrob (P.pl j)) m' := by
    have h := congrArg (chnEv1 _ _ (chnFrob (P.pl j))) hm'
    rw [chnEv1_d, map_smul] at h
    exact h
  have h2 : chainMu P S j • chnEv0 _ _ x0 = (2 : ℤ_[2]) ^ s •
      adj2 (frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) - 1)
        (chnEv1 _ _ (chnFrob (P.pl j)) m') := by
    rw [← frobT_adj P hFull j, ← adj2_apply_comm, ← map_smul]
    exact congrArg _ h1
  have h3 : chainMu P S j • x0 = (2 : ℤ_[2]) ^ s • ofCondZero _ _ (constCochain
      (adj2 (frobT S ((Ecurve ℓ).baseChange C.K) (P.pl j) - 1)
        (chnEv1 _ _ (chnFrob (P.pl j)) m'))) := by
    refine Subtype.ext (Subtype.ext (funext fun z => ?_))
    have hz : z = default := Subsingleton.elim _ _
    rw [hz]
    exact h2
  rw [algebraMap_smul_one_tmul, h3, one_tmul_two_pow_smul]

open scoped Classical in
include hFull in
/-- **`μ_j` kills the cohomology of the Kummer condition modulo `2^s`**, in every degree. PROVED. -/
theorem src_mu_bound (s : ℕ) (hSs : S ⊆ P.S s) (j : P.ι × Bool)
    (hleaf : TateKummerUnramifiedAt (S := S) ((Ecurve ℓ).baseChange C.K) hFull (P.pl j))
    (i k : ℤ) (hik : i + 1 = k)
    (x : Rz s ⊗[ℤ_[2]] (tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull (P.pl j)).X k)
    (hx : ((tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull (P.pl j)).d k (k + 1)
      rfl).baseChange (Rz s) x = 0) :
    ∃ x' : Rz s ⊗[ℤ_[2]] (tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull (P.pl j)).X i,
      algebraMap ℤ_[2] (Rz s) (chainMu P S j) • x =
        ((tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull (P.pl j)).d i k
          hik).baseChange (Rz s) x' := by
  rcases (show k = 0 ∨ k = 1 ∨ (k ≠ 0 ∧ k ≠ 1) by omega) with rfl | rfl | ⟨h0, h1⟩
  · refine ⟨0, ?_⟩
    rw [map_zero]
    exact src_deg0 P hFull s j x hx
  · obtain rfl : i = 0 := by omega
    exact src_deg1 P hFull s hSs j hleaf x
  · have := src_subsingleton P hFull j k h0 h1
    refine ⟨0, ?_⟩
    rw [map_zero, tensor_eq_zero_of_subsingleton x, smul_zero]

/-! ### The bound for every map of the fibres -/

open scoped Classical in
/-- **Every chain map between the fibres at a place of the chain is invertible up to `μ_j` on
cohomology**, in all degrees: the cohomology of both fibres is killed by `μ_j`
(`src_mu_bound`, `tgt_mu_bound`). PROVED. -/
theorem gLamQI_chain_of_map (n : ℕ) (hh : Fam.h x = 1) (hSs : S ⊆ P.S (n + 1))
    (j : P.ι × Bool)
    (hleaf : TateKummerUnramifiedAt (S := S) ((Ecurve ℓ).baseChange C.K) hFull (P.pl j))
    (f : GHom (bcCx (Rz (n + 1)) (tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull (P.pl j)))
      (bcCx (Rz (n + 1)) (genuineUq C.K (P.S (n + 1)) (StageRing (n + 1)) (P.place (n + 1) j)
        (famX P (n + 1) (n + 1) j)))) :
    GLamQI f (algebraMap ℤ_[2] (Rz (n + 1)) (chainMu P S j)) Set.univ where
  ker k _ i hik x hx _ _ := by
    obtain ⟨x', hx'⟩ := src_mu_bound P hFull (n + 1) hSs j hleaf i k hik x hx
    exact ⟨x', hx'.symm⟩
  coker k _ i hik y hy := by
    obtain ⟨y', hy'⟩ := tgt_mu_bound P hFull (n + 1) hh hSs j i k hik y hy
    refine ⟨0, map_zero _, y', hy'.trans ?_⟩
    rw [map_zero, zero_add]
    rfl

open scoped Classical in
/-- **D4: the chain places of the stage comparison.** For every input `ch` of piece (c) (in
particular `E4.chainInput_of`), the base change of `ch.F j` along `fib0` is invertible up to
`μ_j = det(F̃ − 1 | T₂E)` on cohomology, in all degrees. PROVED. -/
theorem chainCondModT_bc_gLamQI (n : ℕ) (hh : Fam.h x = 1) (hSs : S ⊆ P.S (n + 1))
    (ch : ZInQ.Contrib.OneProof.Ms7Mx.E4.ChainInput P hFull n hh hSs) (j : P.ι × Bool)
    (hleaf : TateKummerUnramifiedAt (S := S) ((Ecurve ℓ).baseChange C.K) hFull (P.pl j)) :
    GLamQI (letI := (fib0 (n + 1)).toAlgebra
      (ch.F j).bc (fib0_algebraMap (n + 1)) (fib0_t (n + 1)))
      (algebraMap ℤ_[2] (Rz (n + 1)) (chainMu P S j)) Set.univ :=
  gLamQI_chain_of_map P hFull n hh hSs j hleaf _

open scoped Classical in
/-- **D4 at the produced input** `E4.chainInput_of` (the form `si`'s assembly consumes). PROVED. -/
theorem chainInput_of_bc_gLamQI (hh : Fam.h x = 1) (n : ℕ) (hSs : S ⊆ P.S (n + 1))
    (hpl : ∀ j, P.pl j ∈ S) (hleaf : ZInQ.Contrib.OneProof.Ms7Mx.E4.ChainKummerUnramified P hFull)
    (j : P.ι × Bool) :
    GLamQI (letI := (fib0 (n + 1)).toAlgebra
      ((ZInQ.Contrib.OneProof.Ms7Mx.E4.chainInput_of hh n hSs hpl hleaf).F j).bc
        (fib0_algebraMap (n + 1)) (fib0_t (n + 1)))
      (algebraMap ℤ_[2] (Rz (n + 1)) (chainMu P S j)) Set.univ :=
  chainCondModT_bc_gLamQI P hFull n hh hSs _ j (hleaf j)

end Stage

end ZInQ.Contrib.OneProof.Ms3StageInverseChain
