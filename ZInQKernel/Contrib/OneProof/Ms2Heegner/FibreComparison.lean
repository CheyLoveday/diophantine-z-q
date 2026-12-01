import ZInQKernel.Contrib.OneProof.Ms2Heegner.FibreKummer

/-!
# The degree-one comparison of the fibre `t = 0` with `E[2^s]`-valued cochains is injective

Manuscript `diophantine_zq.tex`, tex 2725 (`A_s/(t) = ℤ/2^s`) and tex 3912–3916 (the finite stage
in the fibre `t = 0`).

* `Xa`, `c0_Xa`, `exists_Xa_mul`, **`exact_X_c0`** (PROVED): `A_s →t A_s →c0 ℤ/2^s → 0` is exact;
* `muT`, `muT_injective`, `fibT_eq_mu`, **`fibT_ker`** (PROVED): by right exactness of `⊗`, the
  kernel of the fibre `M_s → E[2^s]` is `t M_s` (`M_s/tM_s = E[2^s]`);
* `exists_one_tmul` (PROVED): every element of `ℤ₂/2^s ⊗_{A_s} N` is `1 ⊗ n`;
* **`fibreCochainInjective`** (PROVED): `FibreCochainInjective P s` — a continuous cochain whose
  values lie in `t M_s` is `t` times a continuous cochain (the module is discrete), so its fibre
  vanishes;
* **`fibreCochainComparison_of_torsion`** (PROVED): the comparison from `TorsionFromSupport`.

Kinds: definitions and PROVED.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace ZInQ.Contrib.OneProof.Ms2Heegner

open TensorProduct
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Contrib.CloudB3E2.NormCochain
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Manuscript.RC.BaseZeroLimit (twoAdicStage)
open NumberField IsDedekindDomain
open scoped PowerSeries.WithPiTopology

attribute [local instance] ptSAction

/-! ### `A_s → A_s → ℤ/2^s` -/

section Exact

variable (i : ℕ) [NeZero i]

/-- The variable `t ∈ A_i`. Kind: definition. -/
abbrev Xa : Acoef i := Ideal.Quotient.mk _ Polynomial.X

theorem c0_Xa : c0 i (Xa i) = 0 := by
  rw [c0_mk, Polynomial.constantCoeff_apply, Polynomial.coeff_X_zero]

/-- An element with zero constant coefficient is divisible by `t`. Kind: PROVED. -/
theorem exists_Xa_mul (a : Acoef i) (ha : c0 i a = 0) : ∃ b, Xa i * b = a := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [c0_mk, Polynomial.constantCoeff_apply] at ha
  refine ⟨Ideal.Quotient.mk _ p.divX, ?_⟩
  rw [← map_mul]
  congr 1
  have h := Polynomial.X_mul_divX_add p
  rw [ha, map_zero, add_zero] at h
  exact h

/-- **`A_i →t A_i →c0 ℤ/2^i` is exact** (tex 2725). Kind: PROVED. -/
theorem exact_X_c0 :
    Function.Exact (LinearMap.mulLeft ℤ (Xa i)) (c0 i).toAddMonoidHom.toIntLinearMap := by
  intro y
  constructor
  · intro hy
    obtain ⟨b, hb⟩ := exists_Xa_mul i y hy
    exact ⟨b, hb⟩
  · rintro ⟨b, rfl⟩
    change c0 i (Xa i * b) = 0
    rw [map_mul, c0_Xa, zero_mul]

theorem c0_surjective : Function.Surjective (c0 i) := fun z =>
  ⟨Ideal.Quotient.mk _ (Polynomial.C z), by rw [c0_mk, Polynomial.constantCoeff_apply, Polynomial.coeff_C_zero]⟩

end Exact

/-! ### The kernel of the fibre of the coefficient module -/

section Ker

variable {T : Type} [AddCommGroup T] (i : ℕ) [NeZero i] (hT : ∀ t : T, (2 ^ i : ℕ) • t = 0)

/-- The biadditive map `(c, v) ↦ c.val • v` on `ℤ/2^i × T`. Kind: definition. -/
def muTT : ZMod (2 ^ i) →+ T →+ T where
  toFun c := smulAddHom ℕ T c.val
  map_zero' := by
    ext t
    simp
  map_add' a b := AddMonoidHom.ext fun t => by
    simp only [AddMonoidHom.add_apply, smulAddHom_apply]
    exact (vsmul i t (hT t)).map_add _ _

/-- **`ℤ/2^i ⊗ T → T`**, `c ⊗ v ↦ c v`. Kind: definition. -/
def muT : ZMod (2 ^ i) ⊗[ℤ] T →+ T :=
  TensorProduct.liftAddHom (muTT i hT) (fun r a t => by
    rw [map_zsmul, AddMonoidHom.zsmul_apply, map_zsmul])

theorem muT_tmul (c : ZMod (2 ^ i)) (t : T) : muT i hT (c ⊗ₜ t) = c.val • t := by
  unfold muT
  rw [TensorProduct.liftAddHom_tmul]
  rfl

/-- **`ℤ/2^i ⊗ T → T` is injective** (`v ↦ 1 ⊗ v` is a left inverse). Kind: PROVED. -/
theorem muT_injective : Function.Injective (muT i hT) := by
  have hleft : ∀ x : ZMod (2 ^ i) ⊗[ℤ] T, (1 : ZMod (2 ^ i)) ⊗ₜ muT i hT x = x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul c t =>
      rw [muT_tmul, ← natCast_zsmul, ← TensorProduct.smul_tmul, zsmul_eq_mul, mul_one,
        Int.cast_natCast, ZMod.natCast_zmod_val]
    | add x y hx hy => rw [map_add, TensorProduct.tmul_add, hx, hy]
  intro x y h
  rw [← hleft x, ← hleft y, h]

variable {K : Type} [Field K] [NumberField K] {S₀ : Set (HeightOneSpectrum (𝓞 K))}
  (W : WeierstrassCurve K) (α : GKS K S₀ →* (Acoef i)ˣ)

theorem fibT_eq_mu (m : Mcoef K S₀ W i α) :
    fibT W i α m = muT i (tors_kill W i) (LinearMap.rTensor (TorsT S₀ W i)
      (c0 i).toAddMonoidHom.toIntLinearMap ((CoefMod.equiv (Acoef i) α (TorsT S₀ W i)).symm m)) := by
  obtain ⟨x, rfl⟩ := (CoefMod.equiv (Acoef i) α (TorsT S₀ W i)).surjective m
  rw [LinearEquiv.symm_apply_apply]
  induction x using TensorProduct.inductionOn with
  | tmul a t =>
    rw [fibT_tmul, LinearMap.rTensor_tmul, muT_tmul]
    rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- **The kernel of the fibre is `t M_i`** (right exactness of `⊗`; tex 2725, 3912–3916).
Kind: PROVED. -/
theorem fibT_ker (m : Mcoef K S₀ W i α) (hm : fibT W i α m = 0) :
    ∃ m' : Mcoef K S₀ W i α, Xa i • m' = m := by
  rw [fibT_eq_mu, ← map_zero (muT i (tors_kill W i))] at hm
  have h0 := muT_injective i (tors_kill W i) hm
  obtain ⟨y, hy⟩ := ((rTensor_exact (TorsT S₀ W i) (exact_X_c0 i)
    (c0_surjective i)) _).1 h0
  refine ⟨CoefMod.equiv (Acoef i) α (TorsT S₀ W i) y, ?_⟩
  rw [← LinearEquiv.map_smul]
  have hr : ∀ z : Acoef i ⊗[ℤ] TorsT S₀ W i,
      LinearMap.rTensor (TorsT S₀ W i) (LinearMap.mulLeft ℤ (Xa i)) z = Xa i • z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a t => rw [LinearMap.rTensor_tmul, TensorProduct.smul_tmul', LinearMap.mulLeft_apply,
        smul_eq_mul]
    | add x y hx hy => rw [map_add, hx, hy, smul_add]
  rw [← hr, hy, LinearEquiv.apply_symm_apply]

end Ker

/-! ### Base change along `fib0` -/

section Base

open ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.OneProof.MsHeegnerStages

/-- **Every element of `ℤ₂/2^s ⊗_{A_s} N` is `1 ⊗ n`** (`fib0` is onto). Kind: PROVED. -/
theorem exists_one_tmul (s : ℕ) {N : Type} [AddCommGroup N] [Module (StageRing s) N] :
    letI := (fib0 s).toAlgebra
    ∀ c : Rz s ⊗[StageRing s] N, ∃ n : N, c = (1 : Rz s) ⊗ₜ[StageRing s] n := by
  letI := (fib0 s).toAlgebra
  intro c
  induction c using TensorProduct.inductionOn with
  | tmul b n =>
    obtain ⟨a, rfl⟩ := fib0_surjective s b
    refine ⟨a • n, ?_⟩
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_one]
  | add x y hx hy =>
    obtain ⟨n, rfl⟩ := hx
    obtain ⟨n', rfl⟩ := hy
    exact ⟨n + n', (TensorProduct.tmul_add _ _ _).symm⟩

/-- The variable `t` of the stage ring maps to `t ∈ A_s`. Kind: PROVED. -/
theorem stageEquiv_X (s : ℕ) :
    ZInQ.Manuscript.RC.Limits.stageEquiv s (stageMk s PowerSeries.X) =
      (Ideal.Quotient.mk _ Polynomial.X : Acoef s) := by
  change Ideal.Quotient.mk _ (PowerSeries.trunc s (PowerSeries.map (PadicInt.toZModPow s)
    PowerSeries.X)) = _
  rw [PowerSeries.map_X]
  symm
  rw [Ideal.Quotient.eq]
  have h := ZInQ.Manuscript.RC.Limits.X_pow_dvd_sub_trunc s
    (Polynomial.X : Polynomial (ZMod (2 ^ s)))
  rw [Polynomial.coe_X] at h
  exact Ideal.mem_span_singleton.2 h

/-- `t ↦ 0`. Kind: PROVED. -/
theorem fib0_X (s : ℕ) : fib0 s (stageMk s PowerSeries.X) = 0 := by
  rw [fib0_stageMk, PowerSeries.constantCoeff_X, map_zero]

end Base

/-! ### The comparison is injective -/

section Package

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.PairedFunctional
  ZInQ.Contrib.OneProof.MsHeegnerStages

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ) [∀ s, DecidableEq (Places C.K (P.S₀ s))]

/-- **The degree-one comparison is injective** (`FibreCochainInjective`, PROVED; tex 2725,
3912–3916): if `b ⊗ c ↦ 0`, write the element as `1 ⊗ c`; every value of `c` has zero fibre, hence
lies in `t M_s`; dividing by `t` value by value gives a continuous cochain `c'` (the module is
discrete) with `c = t c'`, and `1 ⊗ t c' = fib0(t) ⊗ c' = 0`. Kind: PROVED. -/
theorem fibreCochainInjective (s : ℕ) [NeZero s] : FibreCochainInjective P s := by
  classical
  letI := (fib0 s).toAlgebra
  intro c hc
  obtain ⟨c₁, hc₁⟩ := exists_one_tmul s c
  have hv : ∀ y : Fin 1 → GKS C.K (P.S s),
      fibT ((Ecurve ℓ).baseChange C.K) s (P.alphaF s s)
        (gval (A := StageRing s) (G := GKS C.K (P.S s)) (M := famM P s s) c₁ y) = 0 := by
    intro y
    have h := congrFun hc (y 0)
    rw [hc₁] at h
    erw [fibCochain1_tmul] at h
    rw [map_one, val_one_nsmul] at h
    have hy : (fun _ : Fin 1 => y 0) = y := funext fun j => by rw [Subsingleton.elim j 0]
    rw [hy] at h
    exact Subtype.ext (ptMap_injective (P.hS s) _ h)
  set σ : famM P s s → famM P s s := fun m =>
    if hm : ∃ m' : Mcoef C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) s (P.alphaF s s),
      Xa s • m' = m then hm.choose else 0 with hσ
  have hσX : ∀ y, Xa s • σ (gval (A := StageRing s) (G := GKS C.K (P.S s)) (M := famM P s s)
      c₁ y) = gval (A := StageRing s) (G := GKS C.K (P.S s)) (M := famM P s s) c₁ y := by
    intro y
    have hex := fibT_ker s ((Ecurve ℓ).baseChange C.K) (P.alphaF s s) _ (hv y)
    rw [hσ]
    simp only [hex, ↓reduceDIte]
    exact hex.choose_spec
  have hcont : Continuous (fun y => σ (gval (A := StageRing s) (G := GKS C.K (P.S s))
      (M := famM P s s) c₁ y)) :=
    (continuous_of_discreteTopology (f := σ)).comp
      ((contSubCx (StageRing s) (GKS C.K (P.S s)) (famM P s s)).el c₁).2
  set c' : (globalCx (StageRing s) (GKS C.K (P.S s)) (famM P s s)).X 1 :=
    (contSubCx (StageRing s) (GKS C.K (P.S s)) (famM P s s)).ofSub
      ⟨(fun y => σ (gval (A := StageRing s) (G := GKS C.K (P.S s)) (M := famM P s s) c₁ y) :
        (Fin 1 → GKS C.K (P.S s)) → famM P s s), hcont⟩ with hc'
  have hXc' : stageMk s PowerSeries.X • c' =
      (show (globalCx (StageRing s) (GKS C.K (P.S s)) (famM P s s)).X 1 from c₁) := by
    apply gval_injective
    rw [gval_smul]
    funext y
    rw [Pi.smul_apply]
    change ZInQ.Manuscript.RC.Limits.stageEquiv s (stageMk s PowerSeries.X) • σ (gval c₁ y) =
      gval c₁ y
    rw [stageEquiv_X]
    exact hσX y
  have hXc : (stageMk s PowerSeries.X • (show (stageSelData P s).G.X 1 from c') :
      (stageSelData P s).G.X 1) = c₁ := hXc'
  rw [hc₁, ← hXc, ← TensorProduct.smul_tmul, Algebra.smul_def, RingHom.algebraMap_toAlgebra,
    fib0_X, zero_mul, TensorProduct.zero_tmul]
  rfl

/-- **The fibre cochain comparison from the torsion statement** (PROVED). -/
theorem fibreCochainComparison_of_torsion (s : ℕ) [NeZero s] (hT : TorsionFromSupport P s) :
    FibreCochainComparison P s :=
  ⟨fibreCochainInjective P s, hT⟩

end Package

end ZInQ.Contrib.OneProof.Ms2Heegner
