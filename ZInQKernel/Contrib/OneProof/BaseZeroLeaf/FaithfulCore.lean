import ZInQKernel.Contrib.OneProof.RC.Wiring.BaseZeroText
import ZInQKernel.Contrib.OneProof.RC.CoefModules.Kummer

/-!
# A faithful edition of the base-zero core

Lemma `ex:arith-base-zero` (tex 4330–4376). The current core `BaseZeroCoreText D Fam P` lets the
central Kummer comparison `κ`, the cocycle `c z`, the chain map `ψ` and the inner-limit data be
arbitrary. This file states an edition of the core, `BaseZeroCoreFaithful D Fam hE K P`, at the
actual point `P ∈ E(K)`, in which:

* **`κ` factors through the genuine Kummer map of `E(K)`** (`KappaThroughKummer`): for some fixed
  `c`, the vector `2^c κ(Q)` is integral, and for every `i` its reduction modulo `2^i` is the image
  of the genuine Kummer class `[κ_Q] ∈ H¹(G_K, E(K̄)[2^i])` (genuine continuous cohomology,
  `kummerMapH1`) under an additive map `φ_i`. Consequently `κ(Q) = 0` as soon as every Kummer
  class of `Q` vanishes (`KappaThroughKummer.kappa_eq_zero`), and `κ` kills the divisible part
  (`KappaThroughKummer.kappa_eq_zero_of_divisible`).
* **`c z = c(z)`**: the cocycle is the image of the class `z ∈ Z¹` under the chain map
  `c : Z → C` (`hcz_eq`), and the cocycle condition is a theorem (`hcz`).
* **`ψ` is a homotopy inverse of `j`**: the data `(Z, j, c, z)` are those of the paired-functional
  statement `exists_baseLam`, a homotopy equivalence `hinv : C' ≃ C` with `hinv.hom = j` is a
  field, and `ψ = hinv.inv` (`hψ`).
* **the limit is built through `InnerLimit45Base.ofStages` from genuine stages**: each stage is a
  retained stage of (4.5) whose global Kummer map `δ` is, through an injection of its `H¹` into the
  genuine `H¹(G_K, E(K̄)[2^i])`, the genuine Kummer map of `E(K)` at level `2^i`
  (`GenuineStage45`); hence `δ Q = 0 ↔ Q ∈ 2^i E(K)` (`GenuineStage45.delta_eq_zero_iff`). The
  retained witnesses are produced by `RetainedStage45.exists_witness` inside `ofStages`.

The remaining fields are those of `BaseZeroCoreText` (the two-term model, the central comparison,
the pairing with its Leibniz identity, the coordinate statement, `hprimId`).

What is NOT made genuine here (open; see the bridge file for the precise list): the
identification of `CU` with the genuine `Λ`-adic Selmer complex at the base and of `pd1`, `pd2`
with cup-product duality; the central comparison `central` beyond its abstract form; the stage
data `SplitNormStage` (the Heegner classes and the norm relation (4.1)) and the cochain groups of
the stage cones, of which only `H¹` and `δ` are pinned to genuine cohomology.

Every declaration is a definition or PROVED.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.BaseZeroLeaf

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC
  ZInQ.Manuscript.RC.BaseZeroAssembly ZInQ.Manuscript.RC.BaseZeroLimit ZInQ.Manuscript.RC.Uniform
  ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Limits
  ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Contrib.CloudB3RC53.PairedFunctional
open CategoryTheory Matrix Filter Topology

/-! ### The genuine Kummer map of `E(K)` -/

/-- The curve `E_ℓ` over `K`. -/
abbrev curveOver (ℓ : ℕ) (K : Type) [Field K] [CharZero K] : WeierstrassCurve K :=
  (Ecurve ℓ).baseChange K

/-- `E_ℓ` over `K` is elliptic when `E_ℓ` is. PROVED. -/
theorem isElliptic_curveOver {ℓ : ℕ} (hE : (Ecurve ℓ).IsElliptic) (K : Type) [Field K]
    [CharZero K] : (curveOver ℓ K).IsElliptic :=
  haveI := hE
  (inferInstance : ((Ecurve ℓ).map (algebraMap ℚ K)).IsElliptic)

/-- The genuine first continuous cohomology `H¹(G_K, E(K̄)[2^i])` (definition). -/
abbrev KummerH1 (ℓ : ℕ) (K : Type) [Field K] [CharZero K] (i : ℕ) : Type :=
  ↑((natCx (contCochains ℤ (Field.absoluteGaloisGroup K)
    (TorsAlg K (curveOver ℓ K) (2 ^ i)))).toCC.homology 1)

/-- **The genuine Kummer map of `E(K)` at level `2^i`** (tex 3413–3418, 3442–3445):
`E(K) → E(K)/2^i E(K) → H¹(G_K, E(K̄)[2^i])`, `Q ↦ [σ ↦ σ R − R]` with `2^i R = Q`
(`kummerMapH1`). Definition. -/
def genuineKummer {ℓ : ℕ} (hE : (Ecurve ℓ).IsElliptic) (K : Type) [Field K] [NumberField K]
    [DecidableEq K] (i : ℕ) : (curveOver ℓ K).toAffine.Point →+ KummerH1 ℓ K i :=
  haveI := isElliptic_curveOver hE K
  (kummerMapH1 K (curveOver ℓ K) (2 ^ i)).comp (QuotientAddGroup.mk' _)

/-- **The kernel of the genuine Kummer map is `2^i E(K)`** (PROVED: `kummerMapH1_injective`). -/
theorem genuineKummer_eq_zero_iff {ℓ : ℕ} (hE : (Ecurve ℓ).IsElliptic) (K : Type) [Field K]
    [NumberField K] [DecidableEq K] (i : ℕ) (Q : (curveOver ℓ K).toAffine.Point) :
    genuineKummer hE K i Q = 0 ↔ ∃ Q' : (curveOver ℓ K).toAffine.Point, (2 ^ i : ℕ) • Q' = Q := by
  have := isElliptic_curveOver hE K
  constructor
  · intro h
    have h' : kummerMapH1 K (curveOver ℓ K) (2 ^ i) (QuotientAddGroup.mk Q) =
        kummerMapH1 K (curveOver ℓ K) (2 ^ i) 0 := by
      rw [map_zero]
      exact h
    have h0 := kummerMapH1_injective K (curveOver ℓ K) (2 ^ i) h'
    rw [QuotientAddGroup.eq_zero_iff, AddMonoidHom.mem_range] at h0
    obtain ⟨Q', hQ'⟩ := h0
    exact ⟨Q', hQ'⟩
  · rintro ⟨Q', rfl⟩
    change kummerMapH1 K (curveOver ℓ K) (2 ^ i) (QuotientAddGroup.mk ((2 ^ i : ℕ) • Q')) = 0
    have h0 : (QuotientAddGroup.mk ((2 ^ i : ℕ) • Q') : (curveOver ℓ K).toAffine.Point ⧸
        (nsmulAddMonoidHom (α := (curveOver ℓ K).toAffine.Point) (2 ^ i)).range) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr (AddMonoidHom.mem_range.mpr ⟨Q', rfl⟩)
    rw [h0, map_zero]

/-! ### `κ` factors through the genuine Kummer map -/

/-- **`κ` factors through the genuine Kummer map of `E(K)`** (tex 3952–3966, "`c(iP) = q c_K(P)`"):
there are `c ∈ ℕ` and additive maps `φ_i : H¹(G_K, E(K̄)[2^i]) → (ℤ₂/2^i)ⁿ` such that for every
`Q ∈ E(K)` the vector `2^c κ(Q)` is integral and, for every `i`, its reduction modulo `2^i` is
`φ_i` of the genuine Kummer class of `Q`. Definition. -/
def KappaThroughKummer {ℓ : ℕ} (hE : (Ecurve ℓ).IsElliptic) (K : Type) [Field K] [NumberField K]
    [DecidableEq K] {n : ℕ} (kappa : (curveOver ℓ K).toAffine.Point →+ (Fin n → ℚ_[2])) : Prop :=
  ∃ (c : ℕ) (φ : ∀ i : ℕ, KummerH1 ℓ K i →+ (Fin n → ℤ_[2] ⧸ twoAdicStage i)),
    ∀ Q : (curveOver ℓ K).toAffine.Point, ∃ x : Fin n → ℤ_[2],
      toQVec x = (2 : ℚ_[2]) ^ c • kappa Q ∧
        ∀ i : ℕ, (fun a => Ideal.Quotient.mk (twoAdicStage i) (x a)) = φ i (genuineKummer hE K i Q)

/-- A `2`-adic integer divisible by every power of `2` is zero. PROVED. -/
theorem padicInt_eq_zero_of_forall_mem_twoAdicStage {x : ℤ_[2]}
    (hx : ∀ i : ℕ, x ∈ twoAdicStage i) : x = 0 := by
  have hle : ∀ i : ℕ, ‖x‖ ≤ (2⁻¹ : ℝ) ^ i := by
    intro i
    have h := (mem_twoAdicStage_iff (i := i)).mp (hx i)
    have := (PadicInt.norm_le_pow_iff_mem_span_pow x i).mpr
      (Ideal.mem_span_singleton.mpr (by exact_mod_cast h))
    simpa [_root_.zpow_neg, zpow_natCast, inv_pow] using this
  have ht : Tendsto (fun i : ℕ => (2⁻¹ : ℝ) ^ i) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h0 : ‖x‖ ≤ 0 := ge_of_tendsto' ht hle
  exact norm_le_zero_iff.mp h0

/-- `toQVec` is injective. PROVED. -/
theorem toQVec_injective {n : ℕ} : Function.Injective (toQVec : (Fin n → ℤ_[2]) → _) := by
  intro x y h
  funext a
  have := congrFun h a
  rw [toQVec_eq, toQVec_eq] at this
  exact PadicInt.coe_inj.mp this

/-- **`κ` is detected by the genuine Kummer classes** (PROVED): under `KappaThroughKummer`, if
every genuine Kummer class of `Q` vanishes, then `κ(Q) = 0`. -/
theorem KappaThroughKummer.kappa_eq_zero {ℓ : ℕ} {hE : (Ecurve ℓ).IsElliptic} {K : Type}
    [Field K] [NumberField K] [DecidableEq K] {n : ℕ}
    {kappa : (curveOver ℓ K).toAffine.Point →+ (Fin n → ℚ_[2])}
    (h : KappaThroughKummer hE K kappa) {Q : (curveOver ℓ K).toAffine.Point}
    (hQ : ∀ i, genuineKummer hE K i Q = 0) : kappa Q = 0 := by
  obtain ⟨c, φ, hφ⟩ := h
  obtain ⟨x, hx, hxi⟩ := hφ Q
  have hx0 : x = 0 := by
    funext a
    refine padicInt_eq_zero_of_forall_mem_twoAdicStage fun i => ?_
    have := congrFun (hxi i) a
    rw [hQ i, map_zero] at this
    exact Ideal.Quotient.eq_zero_iff_mem.mp this
  have h2 : (2 : ℚ_[2]) ^ c • kappa Q = 0 := by
    rw [← hx, hx0]
    funext a
    simp [toQVec_eq]
  exact (smul_eq_zero.mp h2).resolve_left (pow_ne_zero _ two_ne_zero)

/-- **`κ` kills the `2`-divisible points** (PROVED): if `Q ∈ 2^i E(K)` for every `i`, then
`κ(Q) = 0` (`genuineKummer_eq_zero_iff`). -/
theorem KappaThroughKummer.kappa_eq_zero_of_divisible {ℓ : ℕ} {hE : (Ecurve ℓ).IsElliptic}
    {K : Type} [Field K] [NumberField K] [DecidableEq K] {n : ℕ}
    {kappa : (curveOver ℓ K).toAffine.Point →+ (Fin n → ℚ_[2])}
    (h : KappaThroughKummer hE K kappa) {Q : (curveOver ℓ K).toAffine.Point}
    (hQ : ∀ i : ℕ, ∃ Q', (2 ^ i : ℕ) • Q' = Q) : kappa Q = 0 :=
  h.kappa_eq_zero fun i => (genuineKummer_eq_zero_iff hE K i Q).mpr (hQ i)

/-- The zero comparison factors through the genuine Kummer map (`φ_i = 0`, `c = 0`). PROVED.
(Sanity check of the definition; not used to discharge anything.) -/
theorem kappaThroughKummer_zero {ℓ : ℕ} (hE : (Ecurve ℓ).IsElliptic) (K : Type) [Field K]
    [NumberField K] [DecidableEq K] (n : ℕ) :
    KappaThroughKummer hE K (0 : (curveOver ℓ K).toAffine.Point →+ (Fin n → ℚ_[2])) :=
  ⟨0, fun _ => 0, fun _ => ⟨0, by funext a; simp [toQVec_eq], fun i => by funext a; simp⟩⟩

/-! ### Genuine stages -/

/-- **A genuine retained stage of (4.5) at precision `i`** (tex 3912–3919) for the actual point
`P ∈ E(K)`: a `RetainedStage45` whose first cohomology injects into the genuine
`H¹(G_K, E(K̄)[2^i])` so that its global Kummer map `δ` becomes the genuine Kummer map of `E(K)`
at level `2^i`. Definition. -/
structure GenuineStage45 {ℓ : ℕ} (hE : (Ecurve ℓ).IsElliptic) (K : Type) [Field K] [NumberField K]
    [DecidableEq K] (P : (curveOver ℓ K).toAffine.Point) (L : ℤ) (i N M0 : ℕ) : Type 1 where
  /-- the retained stage -/
  stage : RetainedStage45 P L i N M0
  /-- its `H¹` inside the genuine `H¹(G_K, E(K̄)[2^i])` -/
  emb : stage.H1 →+ KummerH1 ℓ K i
  /-- the inclusion is injective -/
  hemb : Function.Injective emb
  /-- the stage's Kummer map is the genuine Kummer map -/
  hδ : ∀ Q, emb (stage.δ Q) = genuineKummer hE K i Q

/-- **The stage Kummer map has kernel `2^i E(K)`** (PROVED). -/
theorem GenuineStage45.delta_eq_zero_iff {ℓ : ℕ} {hE : (Ecurve ℓ).IsElliptic} {K : Type}
    [Field K] [NumberField K] [DecidableEq K] {P : (curveOver ℓ K).toAffine.Point} {L : ℤ}
    {i N M0 : ℕ} (S : GenuineStage45 hE K P L i N M0) (Q : (curveOver ℓ K).toAffine.Point) :
    S.stage.δ Q = 0 ↔ ∃ Q', (2 ^ i : ℕ) • Q' = Q := by
  rw [← genuineKummer_eq_zero_iff hE K i Q, ← S.hδ Q]
  constructor
  · intro h
    rw [h, map_zero]
  · intro h
    exact S.hemb (h.trans (map_zero _).symm)

/-! ### The faithful core -/

/-- **The base-zero core, faithful edition** (tex 4330–4376), at the actual point `P ∈ E(K)`.
Fields beyond those of `BaseZeroCoreText`:

* `Z`, `j`, `c`, `z`, `hz`: the data `(Z, j, c, z)` of `exists_baseLam` (tex 3704–3880);
* `hinv`, `hinv_hom`, `ψ`, `hψ`: `ψ = hinv.inv` for a homotopy equivalence `hinv` with
  `hinv.hom = j`;
* `cz`, `hcz_eq`: `c z = c(z)`;
* `U`, `hU`, `L`, `hL`, `N`, `M0`, `stage`, `pi0`, `hpi`, `hzbar`, `kappa`, `hkappa`: the arguments
  of `InnerLimit45Base.ofStages`, with genuine stages;
* `hkappaKummer`: `κ` factors through the genuine Kummer map of `E(K)`. -/
structure BaseZeroCoreFaithful {ℓ : ℕ} (D : RCData ℓ) (Fam : Family)
    (hE : (Ecurve ℓ).IsElliptic) (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (P : (curveOver ℓ K).toAffine.Point) : Type 1 where
  /-- the rank of the two-term model -/
  m : ℕ
  /-- the differential of the two-term model, over `A = Λ_(t)` -/
  Dm : Matrix (Fin (m + 1)) (Fin (m + 1)) Rings.LambdaT
  /-- the central comparison (abstract form, as in `BaseZeroCoreText`) -/
  central : CentralSelmerComparison (selmerTwoPower (Ecurve ℓ))
    (selmerTwoPower (Etw ℓ D.kfin)) Dm
  /-- the retained integral cycle -/
  zm : Fin (m + 1) → Rings.LambdaT
  /-- it is a cycle -/
  hzm : Dm *ᵥ zm = 0
  /-- the complex with the specified degree-one/two matrix window -/
  CU : CochainComplex (ModuleCat.{0} Rings.LambdaT) ℤ
  /-- the complex paired with it -/
  C' : CochainComplex (ModuleCat.{0} Rings.LambdaT) ℤ
  /-- the complex of the class -/
  C : CochainComplex (ModuleCat.{0} Rings.LambdaT) ℤ
  /-- degree one is `A^{m+1}` -/
  e1 : CU.X 1 ≃ₗ[Rings.LambdaT] (Fin (m + 1) → Rings.LambdaT)
  /-- degree two is `A^{m+1}` -/
  e2 : CU.X 2 ≃ₗ[Rings.LambdaT] (Fin (m + 1) → Rings.LambdaT)
  /-- in these coordinates the differential is `Dm` -/
  hd : ∀ y, e2 ((CU.d 1 2).hom y) = Dm *ᵥ e1 y
  /-- the pairing in degrees `(1, 2)` -/
  pd1 : CU.X 1 →ₗ[Rings.LambdaT] C'.X 2 →ₗ[Rings.LambdaT] Rings.LambdaT
  /-- the pairing in degrees `(2, 1)` -/
  pd2 : CU.X 2 →ₗ[Rings.LambdaT] C'.X 1 →ₗ[Rings.LambdaT] Rings.LambdaT
  /-- the sign of the Leibniz identity -/
  ε : Rings.LambdaT
  /-- the Leibniz identity of the pairing -/
  hL1 : ∀ w y, pd2 ((CU.d 1 2).hom w) y = ε * pd1 w ((C'.d 1 2).hom y)
  /-- the complex `Z` of `exists_baseLam` -/
  Z : CochainComplex (ModuleCat.{0} Rings.LambdaT) ℤ
  /-- the comparison `j : C' → C` of `exists_baseLam` -/
  j : C' ⟶ C
  /-- the chain map `c : Z → C` of `exists_baseLam` -/
  c : Z ⟶ C
  /-- the class `z ∈ Z¹` of `exists_baseLam` -/
  z : Z.X 1
  /-- it is a cocycle -/
  hz : (Z.d 1 2).hom z = 0
  /-- a homotopy equivalence `C' ≃ C` -/
  hinv : HomotopyEquiv C' C
  /-- whose forward map is `j` -/
  hinv_hom : hinv.hom = j
  /-- the chain map `ψ : C → C'` -/
  ψ : C ⟶ C'
  /-- `ψ` is the homotopy inverse of `j` -/
  hψ : ψ = hinv.inv
  /-- the cocycle `c z` -/
  cz : C.X 1
  /-- `c z = c(z)` -/
  hcz_eq : cz = (c.f 1).hom z
  /-- the generic class-functional coordinate, in `F = Frac Λ` -/
  uprim : FractionRing Uniform.Lambda
  /-- it is the coordinate of `[z] ⊗ [PD(·, ψ(c z))]` -/
  hu : Central.IsClassFunctionalCoord
    (Dm.map (algebraMap Rings.LambdaT (FractionRing Uniform.Lambda)))
    (fun i => algebraMap Rings.LambdaT (FractionRing Uniform.Lambda) (zm i))
    (fun i => algebraMap Rings.LambdaT (FractionRing Uniform.Lambda)
      (BaseZeroLam.rowOf (BaseZeroLam.baseLam pd2 ψ cz) e2 i)) uprim
  /-- the fixed ultrafilter on the coefficient stages -/
  U : Ultrafilter ℕ
  /-- it is nonprincipal -/
  hU : (U : Filter ℕ) ≤ cofinite
  /-- the fixed multiplier `L` -/
  L : ℤ
  /-- `L ≠ 0` -/
  hL : L ≠ 0
  /-- the degree-one rank of the retained stage models -/
  N : ℕ
  /-- the degree-zero rank of the retained stage models -/
  M0 : ℕ
  /-- the genuine retained stages -/
  stage : ∀ i, GenuineStage45 hE K P L i N M0
  /-- the central comparison in degree one -/
  pi0 : (Fin N → ℚ_[2]) →ₗ[ℚ_[2]] (Fin (m + 1) → ℚ_[2])
  /-- it kills the degree-zero boundaries of the limit cone -/
  hpi : ∀ v : Fin M0 → ℚ_[2],
    pi0 ((ulimMat U fun i => (stage i).stage.dC).map PadicInt.Coe.ringHom *ᵥ v) = 0
  /-- it sends the actual central cycle to `z̄ = ρ(z)` -/
  hzbar : pi0 (toQVec (ulimVec U fun i => (stage i).stage.zeta)) = fun a => Rings.rhoT (zm a)
  /-- the central Kummer comparison on `E(K)` -/
  kappa : (curveOver ℓ K).toAffine.Point →+ (Fin (m + 1) → ℚ_[2])
  /-- it sends the Kummer cycle of `P` to `κ(P)` -/
  hkappa : pi0 (toQVec (ulimVec U fun i => (stage i).stage.jay)) = kappa P
  /-- `κ` factors through the genuine Kummer map of `E(K)` -/
  hkappaKummer : KappaThroughKummer hE K kappa
  /-- the interface's `u_{prim,0}` is the `t`-expansion of the generic coordinate -/
  hprimId : IsTExpansion uprim (D.uPrim Fam 0)

namespace BaseZeroCoreFaithful

variable {ℓ : ℕ} {D : RCData ℓ} {Fam : Family} {hE : (Ecurve ℓ).IsElliptic} {K : Type} [Field K]
  [NumberField K] [DecidableEq K] {P : (curveOver ℓ K).toAffine.Point}
  (M : BaseZeroCoreFaithful D Fam hE K P)

/-- **`c(z)` is a cocycle** (PROVED: `c` is a chain map and `z` a cocycle). -/
theorem hcz : (M.C.d 1 2).hom M.cz = 0 := by
  have h' := congrArg (fun f => ModuleCat.Hom.hom f M.z) (M.c.comm 1 2)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h'
  rw [M.hcz_eq, h', M.hz, map_zero]

/-- **The inner-limit data, built through `InnerLimit45Base.ofStages` from the genuine stages**
(definition; the retained witnesses come from `RetainedStage45.exists_witness`). -/
def limit : InnerLimit45Base P (M.m + 1) (fun a => Rings.rhoT (M.zm a)) :=
  InnerLimit45Base.ofStages M.U M.hU M.L M.hL M.N M.M0 (fun i => (M.stage i).stage) M.pi0 M.hpi
    M.hzbar M.kappa M.hkappa

/-- The limit's Kummer comparison is `κ`, which factors through the genuine Kummer map. PROVED. -/
theorem limit_kappa : M.limit.kappa = M.kappa := rfl

/-- The limit's stages are those of the genuine stages. PROVED. -/
theorem limit_stage (i : ℕ) : M.limit.stage i = (M.stage i).stage.S := rfl

/-- The limit's Kummer comparison factors through the genuine Kummer map. PROVED. -/
theorem limit_kappa_through_kummer : KappaThroughKummer hE K M.limit.kappa := M.hkappaKummer

/-- **The current core from the faithful one** (PROVED; a projection, with `ψ`, `c z` and the
limit as above). -/
def toText : BaseZeroCoreText D Fam P where
  m := M.m
  Dm := M.Dm
  central := M.central
  z := M.zm
  hz := M.hzm
  CU := M.CU
  C' := M.C'
  C := M.C
  e1 := M.e1
  e2 := M.e2
  hd := M.hd
  pd1 := M.pd1
  pd2 := M.pd2
  ε := M.ε
  hL1 := M.hL1
  ψ := M.ψ
  cz := M.cz
  hcz := M.hcz
  uprim := M.uprim
  hu := M.hu
  limit := M.limit
  hprimId := M.hprimId

/-- The bridged core keeps the faithful `ψ`, `c z` and limit. PROVED. -/
theorem toText_spec :
    M.toText.ψ = M.hinv.inv ∧ M.toText.cz = (M.c.f 1).hom M.z ∧ M.toText.limit = M.limit ∧
      M.toText.limit.kappa = M.kappa :=
  ⟨M.hψ, M.hcz_eq, rfl, rfl⟩

end BaseZeroCoreFaithful

end ZInQ.Manuscript.RC.BaseZeroLeaf
