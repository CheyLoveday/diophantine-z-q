import ZInQKernel.Contrib.OneProof.Ms2Constituents.KSplit.Model
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms2Constituents_KSplit_RingO
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms2Constituents_KSplit_Gaps

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms2Constituents.KSplit.Model` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.EvenBudget.SourceAtPlaceNC.instField
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.algO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.czK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.instK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.instO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.smulO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.t2K
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.topK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.topO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.trK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.trO
attribute [local instance] ZInQ.Manuscript.RC.Ms2Constituents.KSplit.HalfIntegralBlocksNC.neN
attribute [local instance] ZInQ.Manuscript.RC.Ms2Constituents.KSplit.HalfIntegralBlocksNC.neN₁
attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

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
section Model

variable {ℓ : ℕ} {W : WData ℓ} (D : LabelData W)
variable {C : CentralNormalizationNC (Ecurve ℓ)} {hk : W.kfin < 0} {S : Finset ℕ}
variable (G : GenuineEvenSourceNC C hk S)
variable (h : ModularGaloisLeaves) (hI : CoefRingCompletions) {p : ℕ}
variable (Hd : HalfIntegralBlocksNC G D.m₂ p)
/-- The character of `θ B` and `θ Θ_{p}`. -/
abbrev chiBNC : DirichletCharacter ℂ (4 * Hd.N) := Hd.ψ₁ * Hd.κ

/-- The decomposition of `θ B`. -/
def decBNC : (ALLIndex (4 * Hd.N) (chiBNC D G Hd) ⊕ EisKey (4 * Hd.N) (chiBNC D G Hd)) →₀ ℂ :=
  (exists_wt2_decomposition h Hd.formB Hd.expB).choose

/-- The decomposition of `θ Θ_{p}`. -/
def decPNC : (ALLIndex (4 * Hd.N) (chiBNC D G Hd) ⊕ EisKey (4 * Hd.N) (chiBNC D G Hd)) →₀ ℂ :=
  (exists_wt2_decomposition h Hd.formP Hd.expP).choose

/-- The decomposition of `θ Θ₁`. -/
def decOneNC : (ALLIndex (4 * Hd.N₁) Hd.ψ₀ ⊕ EisKey (4 * Hd.N₁) Hd.ψ₀) →₀ ℂ :=
  (exists_wt2_decomposition h Hd.formOne Hd.expOne).choose

open Classical in
/-- The global constituent data occurring in the three blocks. -/
def baseSetNC : Finset GDatum :=
  (decBNC D G h Hd).support.image GDatum.forget ∪ (decPNC D G h Hd).support.image GDatum.forget ∪
    (decOneNC D G h Hd).support.image GDatum.forget

open Classical in
/-- The constituent data of the model: the data of the three blocks, the degeneracy partners of
the old data (`U_p` maps a degeneracy `f(d ·)` with `p ∤ d` to the span of `f(d ·)` and
`f(p d ·)`, tex 9754–9760, 9841–9856) and `T_p`. -/
def dataSetNC : Finset GDatum :=
  baseSetNC D G h Hd ∪ (baseSetNC D G h Hd).image (pmulO p) ∪
    (if hp : 1 < p then {trivP p hp} else ∅)

open Classical in
theorem baseSet_subNC : baseSetNC D G h Hd ⊆ dataSetNC D G h Hd := fun _ hx =>
  Finset.mem_union_left _ (Finset.mem_union_left _ hx)

/-- The constituent index type of the model. -/
abbrev IdxNC : Type := {k : GDatum // k ∈ dataSetNC D G h Hd}

/-- The coordinate vector of a decomposition. -/
def vecOfNC {M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M}
    (c : (ALLIndex M χ ⊕ EisKey M χ) →₀ ℂ) : IdxNC D G h Hd → CoefC :=
  fun i => ofC (gcoef c i.1)

/-- The representations of the constituents. -/
def rhoMNC : IdxNC D G h Hd → GalQ →* GL (Fin 2) CoefC :=
  fun i => (constituentOf h hI D.T₂ i.1).ρ

/-- The expansions of the constituents. -/
def expMNC : IdxNC D G h Hd → ℕ → CoefC :=
  fun i => (constituentOf h hI D.T₂ i.1).e

/-- The Fourier expansion of the model. -/
def fourierMNC : (IdxNC D G h Hd → CoefC) →ₗ[CoefC] (ℕ → CoefC) :=
  ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.fourier (expMNC D G h hI Hd) Finset.univ

/-- `b₁ = B[1]`. -/
def b1NC (q : ℕ) : CoefC := ofC (Bp (evenCoeffNC G) ((fun n : ℕ => G.P.η n) q) q 1)

/-- `b_p = B[p]`. -/
def bPNC (q : ℕ) : CoefC := ofC (Bp (evenCoeffNC G) ((fun n : ℕ => G.P.η n) q) q q)

/-- The coordinates of `F = ½ (θ B − b₁ θ Θ₁ − b_p θ Θ_{p})`. -/
def vecFNC : IdxNC D G h Hd → CoefC :=
  (2 : CoefC)⁻¹ • (vecOfNC D G h Hd (decBNC D G h Hd) - b1NC G p • vecOfNC D G h Hd (decOneNC D G h Hd) -
    bPNC G p • vecOfNC D G h Hd (decPNC D G h Hd))

/-- **The coefficient of a coordinate vector** (PROVED): the model's Fourier expansion of the
vector of a decomposition is the combination of the global sequences. -/
theorem fourierM_vecOfNC {M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M}
    (c : (ALLIndex M χ ⊕ EisKey M χ) →₀ ℂ)
    (hc : ∀ x ∈ c.support, GDatum.forget x ∈ dataSetNC D G h Hd) (n : ℕ) :
    fourierMNC D G h hI Hd (vecOfNC D G h Hd c) n =
      ofC (c.sum fun x a => a * (GDatum.forget x).seq n) := by
  classical
  rw [fourierMNC, ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.fourier_apply]
  have he : ∀ i : IdxNC D G h Hd, expMNC D G h hI Hd i n = ofC (i.1.seq n) :=
    fun i => (constituentOf_spec h hI D.T₂ i.1).1 n
  simp only [he, vecOfNC, ← map_mul]
  rw [← map_sum]
  congr 1
  rw [Finset.sum_coe_sort (dataSetNC D G h Hd) (fun k => gcoef c k * k.seq n)]
  simp only [gcoef, Finsupp.sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq, ite_eq_left (hc x hx)]

/-- **The integrality of the trace module (tex 9655–9668; PROVED as `traceOrbitIntegral_ofNC`).** The Fourier coefficients of every element of
the trace/determinant orbit of `F = θ H_{p}` lie in `𝒪_coef` ("Chebotarev and continuity make
scalar trace and determinant operators limits of good Hecke and diamond operations, so they
preserve this module"). -/
def TraceOrbitIntegralNC : Prop :=
  ∀ v, Orbit (rhoMNC D G h hI Hd) (vecFNC D G h Hd) v → ∀ n,
    toC (fourierMNC D G h hI Hd v n) ∈ coefO

/-- The integral module: the `𝒪_coef`-span of the orbit of `F`. -/
def latMNC : Submodule coefO (IdxNC D G h Hd → CoefC) :=
  Submodule.span coefO {v | Orbit (rhoMNC D G h hI Hd) (vecFNC D G h Hd) v}

theorem latM_stable_tNC (g : GalQ) :
    ∀ v ∈ latMNC D G h hI Hd, tV (rhoMNC D G h hI Hd) g v ∈ latMNC D G h hI Hd := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (Orbit.trace g hx)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ a hx

theorem latM_stable_dNC (g : GalQ) :
    ∀ v ∈ latMNC D G h hI Hd, dV (rhoMNC D G h hI Hd) g v ∈ latMNC D G h hI Hd := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (Orbit.det g hx)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ a hx

variable {D G h hI Hd} in
theorem latM_integralNC (hInt : TraceOrbitIntegralNC D G h hI Hd) :
    ∀ v ∈ latMNC D G h hI Hd, ∀ n, toC (fourierMNC D G h hI Hd v n) ∈ coefO := by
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
def expandMNC (hInt : TraceOrbitIntegralNC D G h hI Hd) :
    latMNC D G h hI Hd →ₗ[coefO] (ℕ → coefO) where
  toFun v n := ⟨toC (fourierMNC D G h hI Hd v n), latM_integralNC hInt v v.2 n⟩
  map_add' v w := by
    funext n
    apply Subtype.ext
    change toC (fourierMNC D G h hI Hd ((v : IdxNC D G h Hd → CoefC) + w) n) = _
    rw [map_add, Pi.add_apply, map_add]
    rfl
  map_smul' a v := by
    funext n
    apply Subtype.ext
    change toC (fourierMNC D G h hI Hd (a • (v : IdxNC D G h Hd → CoefC)) n) = _
    rw [LinearMap.map_smul_of_tower, Pi.smul_apply, Algebra.smul_def, map_mul, algebraMap_coef]
    rfl

variable {D G h hI Hd} in
/-- **The constituent model of the singleton form** at budget `0` (PROVED, definition). -/
abbrev ksplitModelNC (hInt : TraceOrbitIntegralNC D G h hI Hd) :
    GaloisConstituentModel D.T₂ (RevGen S G.r) (apk W) 0 (typChar D.m₂) where
  I := IdxNC D G h Hd
  K := CoefC
  O := coefO
  m := IsLocalRing.maximalIdeal coefO
  two_mem := two_mem_maximal
  ρ := rhoMNC D G h hI Hd
  Λ := latMNC D G h hI Hd
  stable_t := latM_stable_tNC D G h hI Hd
  stable_d := latM_stable_dNC D G h hI Hd
  C := ℕ
  coefK := fourierMNC D G h hI Hd
  expand := expandMNC hInt
  expand_spec _ _ := rfl
  F _ := ⟨vecFNC D G h Hd, Submodule.subset_span Orbit.base⟩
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
abbrev ksplitFourierNC (hInt : TraceOrbitIntegralNC D G h hI Hd) : O12.FourierData (ksplitModelNC hInt) where
  index n := n.1
  coeff n := (LinearMap.proj n).comp (expandMNC hInt)
  expand_coeff _ _ := rfl
  integral_inclusion := fun _ _ e => Subtype.ext e
  decode := decodeM
  decode_one := decodeM_one
  read_at_one _ _ := rfl

end Model

end ZInQ.Manuscript.RC.Ms2Constituents.KSplit
