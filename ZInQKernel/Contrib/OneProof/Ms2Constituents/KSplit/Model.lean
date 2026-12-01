import ZInQKernel.Contrib.OneProof.Ms2Constituents.KSplit.Hecke
import ZInQKernel.Contrib.OneProof.Ms2Constituents.KSplit.RingO
import ZInQKernel.Contrib.OneProof.MsEvenModel.Core

/-!
# Lane N4-KSPLIT: the constituent model of the singleton form `θ H_{p}`

Manuscript `diophantine_zq.tex`, App F (tex 9638–9668, 9705–9797) for `U = {p}`, App G (tex
10319–10344).

From the shared printed leaves (`ModularGaloisLeaves`), the completions at the coefficient place
(`CoefRingCompletions`, PROVED as `coefRingCompletions`) and the manuscript gap `HalfIntegralBlocks` (the three blocks are forms of
weight `3/2`), this file builds (all PROVED):

* the weight-two blocks `θ B`, `θ Θ₁`, `θ Θ_{p}` (Shimura's theta product leaf) and their finite
  decompositions into degenerate newforms and Eisenstein series (Atkin–Lehner–Li and the
  Eisenstein basis, `exists_decomposition`), with the Fourier identity of the theta product
  (`exists_wt2_decomposition`);
* the finite set of global constituent data occurring in the three decompositions, their
  constituents over `CoefC` (`constituentOf`: the representations `ρ_{f,λ}` and the character
  pairs), the coordinate vectors of the three blocks and of
  `F = ½ (θB − b₁ θΘ₁ − b_p θΘ_{p})`;
* the constituent model `ksplitModel` (`GaloisConstituentModel` at budget `0`) on the integral
  module spanned by the orbit of `F` under the scalar traces and determinants, and its Fourier
  data `ksplitFourier`.

`TraceOrbitIntegral` (tex 9655–9668): the Fourier coefficients of every element of the
trace/determinant orbit of `F` lie in `𝒪_coef` ("Chebotarev and continuity make scalar trace and
determinant operators limits of good Hecke and diamond operations"). It is PROVED in
`KSplit.Integral` (`traceOrbitIntegral_of`) from the integrality of `H` and of `b₁`.

**Budget.** The model has budget `B = 0`. The consumer `MsKSplit.kSplitSeed_of_packetCores`
leaves `B` free, and the packet argument reads only `F_{p}`, the representations at `φ` and at
good Frobenius elements, and the Fourier coefficients. At `B = 0` the fields `det_orbit`,
`two_fresh`, `kummer`, `finiteIndex`, `chebotarev` (all quantified over `U` with `|U| + 1 ≤ B`)
are vacuous. The forms field is `F U = F_{p}` for every `U` (the genuine singleton form; no field
reads `F U` for `U ≠ {p}`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Ms2Constituents.KSplit

open ZInQ.Manuscript ZInQ.Contrib.CloudB3RC53
open Finset AppE EvenReading AddressGenuine Wiring PrintsAnalytic PrintsArith O12Local
open O12Eisenstein ZInQ.Manuscript.RC.Even _root_.ZInQ.Manuscript.RC.KSplit KSplitSeed KsplitHpacket
open ZInQ.Manuscript.RC.CompanionUnit ZInQ.Manuscript.RC.AddressLeaf
open ZInQ.Manuscript.RC.KSplitSeedDischarge
open ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
open ZInQ.Manuscript.RC.MsKSplit
open ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.BridgeA
open ZInQ.Manuscript.RC.Ms2Constituents ZInQ.Manuscript.RC.Ms2Constituents.Global

/-! ## Theta multiplication -/

/-- The two forms of theta multiplication agree (PROVED). -/
theorem timesTheta_eq_thetaMul (b : ℕ → ℂ) (n : ℕ) :
    ThetaCoeff.timesTheta b n = thetaMul b n := by
  unfold ThetaCoeff.timesTheta thetaMul
  congr 2
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.le_sqrt']
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, le_trans (Nat.le_self_pow two_ne_zero k) h2⟩, h2⟩

/-! ## The weight-two blocks and their decompositions -/

/-- **The decomposition of a theta product** (PROVED from the leaves `thetaProduct`,
`newformBasis`, `eisensteinBasis`): for a form `f` of weight `3/2`, level `4N`, character `ψ` with
`q`-expansion `b`, the positive coefficients of `θ f` are a finite combination of the sequences of
the degenerate newforms and Eisenstein series of level `4N` and character `ψ`. -/
theorem exists_wt2_decomposition (h : ModularGaloisLeaves) {N : ℕ} [NeZero N]
    {ψ : DirichletCharacter ℂ (4 * N)} (f : ThreeHalvesForm N ψ) {b : ℕ → ℂ}
    (hb : HasQExp f.toFun b) :
    ∃ c : (ALLIndex (4 * N) ψ ⊕ EisKey (4 * N) ψ) →₀ ℂ, ∀ n, n ≠ 0 →
      (c.sum fun x a => a * (GDatum.forget x).seq n) = thetaMul b n := by
  obtain ⟨F, hF, hχ⟩ := h.thetaProduct N ψ f
  obtain ⟨c, hc⟩ := h.exists_decomposition ψ F hχ
  refine ⟨c, fun n hn => ?_⟩
  have e := congrFun hc ⟨n, hn⟩
  simp only [Finsupp.sum, Finset.sum_apply] at e
  rw [← timesTheta_eq_thetaMul, ← fourierCoeff_theta_mul F hb hF n]
  refine Eq.trans ?_ e
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx := congrFun (GDatum.basisFam_eq_forget (χ := ψ) x) ⟨n, hn⟩
  change c x * (GDatum.forget x).seq n = c x * GDatum.basisFam ψ x ⟨n, hn⟩
  rw [hx]
  rfl

/-! ## The trace/determinant orbit -/

/-- The orbit of a vector under the scalar traces and determinants of a family of
representations. -/
inductive Orbit {I K : Type} [Field K] (ρ : I → GalQ →* GL (Fin 2) K) (v₀ : I → K) :
    (I → K) → Prop
  | base : Orbit ρ v₀ v₀
  | trace (g : GalQ) {v : I → K} : Orbit ρ v₀ v → Orbit ρ v₀ (tV ρ g v)
  | det (g : GalQ) {v : I → K} : Orbit ρ v₀ v → Orbit ρ v₀ (dV ρ g v)

/-- `coefO` as the integral ring of `CoefC`. -/
instance algCoef : Algebra coefO CoefC := inferInstanceAs (Algebra coefO ℂ)

theorem algebraMap_coef (a : coefO) : toC (algebraMap coefO CoefC a) = (a : ℂ) := rfl

theorem two_mem_maximal : (2 : coefO) ∈ IsLocalRing.maximalIdeal coefO := by
  rw [ValuationSubring.valuation_lt_one_iff]
  have : ((2 : coefO) : ℂ) = 2 := rfl
  rw [this]
  exact coefO_valuation_two_lt

/-- The coefficient-one decoding of the residue field of `coefO`. -/
def decodeM : (coefO ⧸ IsLocalRing.maximalIdeal coefO) →+ ZMod 2 :=
  (ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.exists_decode _
    (IsLocalRing.maximalIdeal.isMaximal _) two_mem_maximal).choose

theorem decodeM_one : decodeM 1 = 1 :=
  (ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.exists_decode _
    (IsLocalRing.maximalIdeal.isMaximal _) two_mem_maximal).choose_spec

section Model

variable {ℓ : ℕ} {W : WData ℓ} (D : LabelData W)
variable {C : CentralNormalization (Ecurve ℓ)} {hk : W.kfin < 0} {S : Finset ℕ}
variable (G : GenuineEvenSource C hk S)
variable (h : ModularGaloisLeaves) (hI : CoefRingCompletions) {p : ℕ}
variable (Hd : HalfIntegralBlocks G D.m₂ p)

/-- The character of `θ B` and `θ Θ_{p}`. -/
abbrev chiB : DirichletCharacter ℂ (4 * Hd.N) := Hd.ψ₁ * Hd.κ

/-- The decomposition of `θ B`. -/
def decB : (ALLIndex (4 * Hd.N) (chiB D G Hd) ⊕ EisKey (4 * Hd.N) (chiB D G Hd)) →₀ ℂ :=
  (exists_wt2_decomposition h Hd.formB Hd.expB).choose

/-- The decomposition of `θ Θ_{p}`. -/
def decP : (ALLIndex (4 * Hd.N) (chiB D G Hd) ⊕ EisKey (4 * Hd.N) (chiB D G Hd)) →₀ ℂ :=
  (exists_wt2_decomposition h Hd.formP Hd.expP).choose

/-- The decomposition of `θ Θ₁`. -/
def decOne : (ALLIndex (4 * Hd.N₁) Hd.ψ₀ ⊕ EisKey (4 * Hd.N₁) Hd.ψ₀) →₀ ℂ :=
  (exists_wt2_decomposition h Hd.formOne Hd.expOne).choose

open Classical in
/-- The global constituent data occurring in the three blocks. -/
def baseSet : Finset GDatum :=
  (decB D G h Hd).support.image GDatum.forget ∪ (decP D G h Hd).support.image GDatum.forget ∪
    (decOne D G h Hd).support.image GDatum.forget

open Classical in
/-- The degeneracy partner of an old datum (the datum itself if ramified at `p`). -/
def pmulO (p : ℕ) (k : GDatum) : GDatum :=
  if hk : 0 < p ∧ ¬ p ∣ GDatum.cond k then pmulD p hk.1 k else k

open Classical in
/-- The constituent data of the model: the data of the three blocks, the degeneracy partners of
the old data (`U_p` maps a degeneracy `f(d ·)` with `p ∤ d` to the span of `f(d ·)` and
`f(p d ·)`, tex 9754–9760, 9841–9856) and `T_p`. -/
def dataSet : Finset GDatum :=
  baseSet D G h Hd ∪ (baseSet D G h Hd).image (pmulO p) ∪
    (if hp : 1 < p then {trivP p hp} else ∅)

open Classical in
theorem baseSet_sub : baseSet D G h Hd ⊆ dataSet D G h Hd := fun _ hx =>
  Finset.mem_union_left _ (Finset.mem_union_left _ hx)

/-- The constituent index type of the model. -/
abbrev Idx : Type := {k : GDatum // k ∈ dataSet D G h Hd}

open Classical in
/-- The coefficients on the global data of a decomposition. -/
def gcoef {M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M} (c : (ALLIndex M χ ⊕ EisKey M χ) →₀ ℂ)
    (k : GDatum) : ℂ :=
  c.sum fun x a => if GDatum.forget x = k then a else 0

/-- The coordinate vector of a decomposition. -/
def vecOf {M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M}
    (c : (ALLIndex M χ ⊕ EisKey M χ) →₀ ℂ) : Idx D G h Hd → CoefC :=
  fun i => ofC (gcoef c i.1)

/-- The representations of the constituents. -/
def rhoM : Idx D G h Hd → GalQ →* GL (Fin 2) CoefC :=
  fun i => (constituentOf h hI D.T₂ i.1).ρ

/-- The expansions of the constituents. -/
def expM : Idx D G h Hd → ℕ → CoefC :=
  fun i => (constituentOf h hI D.T₂ i.1).e

/-- The Fourier expansion of the model. -/
def fourierM : (Idx D G h Hd → CoefC) →ₗ[CoefC] (ℕ → CoefC) :=
  ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.fourier (expM D G h hI Hd) Finset.univ

/-- `b₁ = B[1]`. -/
def b1 (q : ℕ) : CoefC := ofC (Bp (evenCoeff G) ((fun n : ℕ => G.P.η n) q) q 1)

/-- `b_p = B[p]`. -/
def bP (q : ℕ) : CoefC := ofC (Bp (evenCoeff G) ((fun n : ℕ => G.P.η n) q) q q)

/-- The coordinates of `F = ½ (θ B − b₁ θ Θ₁ − b_p θ Θ_{p})`. -/
def vecF : Idx D G h Hd → CoefC :=
  (2 : CoefC)⁻¹ • (vecOf D G h Hd (decB D G h Hd) - b1 G p • vecOf D G h Hd (decOne D G h Hd) -
    bP G p • vecOf D G h Hd (decP D G h Hd))

/-- **The coefficient of a coordinate vector** (PROVED): the model's Fourier expansion of the
vector of a decomposition is the combination of the global sequences. -/
theorem fourierM_vecOf {M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M}
    (c : (ALLIndex M χ ⊕ EisKey M χ) →₀ ℂ)
    (hc : ∀ x ∈ c.support, GDatum.forget x ∈ dataSet D G h Hd) (n : ℕ) :
    fourierM D G h hI Hd (vecOf D G h Hd c) n =
      ofC (c.sum fun x a => a * (GDatum.forget x).seq n) := by
  classical
  rw [fourierM, ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.fourier_apply]
  have he : ∀ i : Idx D G h Hd, expM D G h hI Hd i n = ofC (i.1.seq n) :=
    fun i => (constituentOf_spec h hI D.T₂ i.1).1 n
  simp only [he, vecOf, ← map_mul]
  rw [← map_sum]
  congr 1
  rw [Finset.sum_coe_sort (dataSet D G h Hd) (fun k => gcoef c k * k.seq n)]
  simp only [gcoef, Finsupp.sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq, ite_eq_left (hc x hx)]

/-- **The integrality of the trace module (tex 9655–9668; PROVED as `traceOrbitIntegral_of`).** The Fourier coefficients of every element of
the trace/determinant orbit of `F = θ H_{p}` lie in `𝒪_coef` ("Chebotarev and continuity make
scalar trace and determinant operators limits of good Hecke and diamond operations, so they
preserve this module"). -/
def TraceOrbitIntegral : Prop :=
  ∀ v, Orbit (rhoM D G h hI Hd) (vecF D G h Hd) v → ∀ n,
    toC (fourierM D G h hI Hd v n) ∈ coefO

/-- The integral module: the `𝒪_coef`-span of the orbit of `F`. -/
def latM : Submodule coefO (Idx D G h Hd → CoefC) :=
  Submodule.span coefO {v | Orbit (rhoM D G h hI Hd) (vecF D G h Hd) v}

theorem latM_stable_t (g : GalQ) :
    ∀ v ∈ latM D G h hI Hd, tV (rhoM D G h hI Hd) g v ∈ latM D G h hI Hd := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (Orbit.trace g hx)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ a hx

theorem latM_stable_d (g : GalQ) :
    ∀ v ∈ latM D G h hI Hd, dV (rhoM D G h hI Hd) g v ∈ latM D G h hI Hd := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (Orbit.det g hx)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ a hx

variable {D G h hI Hd} in
theorem latM_integral (hInt : TraceOrbitIntegral D G h hI Hd) :
    ∀ v ∈ latM D G h hI Hd, ∀ n, toC (fourierM D G h hI Hd v n) ∈ coefO := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx => exact hInt x hx
  | zero => intro n; rw [map_zero, Pi.zero_apply, map_zero]; exact zero_mem _
  | add x y _ _ hx hy =>
    intro n; rw [map_add, Pi.add_apply, map_add]; exact add_mem (hx n) (hy n)
  | smul a x _ hx =>
    intro n
    rw [LinearMap.map_smul_of_tower, Pi.smul_apply, Algebra.smul_def, map_mul, algebraMap_coef]
    exact mul_mem a.2 (hx n)

variable {D G h hI Hd} in
/-- The integral Fourier expansion. -/
def expandM (hInt : TraceOrbitIntegral D G h hI Hd) :
    latM D G h hI Hd →ₗ[coefO] (ℕ → coefO) where
  toFun v n := ⟨toC (fourierM D G h hI Hd v n), latM_integral hInt v v.2 n⟩
  map_add' v w := by
    funext n
    apply Subtype.ext
    change toC (fourierM D G h hI Hd ((v : Idx D G h Hd → CoefC) + w) n) = _
    rw [map_add, Pi.add_apply, map_add]
    rfl
  map_smul' a v := by
    funext n
    apply Subtype.ext
    change toC (fourierM D G h hI Hd (a • (v : Idx D G h Hd → CoefC)) n) = _
    rw [LinearMap.map_smul_of_tower, Pi.smul_apply, Algebra.smul_def, map_mul, algebraMap_coef]
    rfl

variable {D G h hI Hd} in
/-- **The constituent model of the singleton form** at budget `0` (PROVED, definition). -/
abbrev ksplitModel (hInt : TraceOrbitIntegral D G h hI Hd) :
    GaloisConstituentModel D.T₂ (RevGen S G.r) (apk W) 0 (typChar D.m₂) where
  I := Idx D G h Hd
  K := CoefC
  O := coefO
  m := IsLocalRing.maximalIdeal coefO
  two_mem := two_mem_maximal
  ρ := rhoM D G h hI Hd
  Λ := latM D G h hI Hd
  stable_t := latM_stable_t D G h hI Hd
  stable_d := latM_stable_d D G h hI Hd
  C := ℕ
  coefK := fourierM D G h hI Hd
  expand := expandM hInt
  expand_spec _ _ := rfl
  F _ := ⟨vecF D G h Hd, Submodule.subset_span Orbit.base⟩
  read _ := decodeM.comp
    (Pi.evalAddMonoidHom (fun _ : ℕ => coefO ⧸ IsLocalRing.maximalIdeal coefO) 1)
  frob := ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.frobOf
  frob_spec _ hq := ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.frobOf_spec hq.1
  det_orbit _ _ hB := absurd hB (by omega)
  two_fresh _ _ hB := absurd hB (by omega)
  kummer _ _ hB := absurd hB (by omega)
  finiteIndex _ _ hB := absurd hB (by omega)
  chebotarev _ _ hB := absurd hB (by omega)

variable {D G h hI Hd} in
/-- **The Fourier data of the model** (PROVED, definition): positive indices, the integral
coefficients, the coefficient-one reading. -/
abbrev ksplitFourier (hInt : TraceOrbitIntegral D G h hI Hd) : O12.FourierData (ksplitModel hInt) where
  index n := n.1
  coeff n := (LinearMap.proj n).comp (expandM hInt)
  expand_coeff _ _ := rfl
  integral_inclusion := fun _ _ e => Subtype.ext e
  decode := decodeM
  decode_one := decodeM_one
  read_at_one _ _ := rfl

end Model

end ZInQ.Manuscript.RC.Ms2Constituents.KSplit
