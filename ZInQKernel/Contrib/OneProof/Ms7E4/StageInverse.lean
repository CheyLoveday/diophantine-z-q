import ZInQKernel.Contrib.OneProof.Ms3StageMaps.Adapters
import ZInQKernel.Contrib.OneProof.Ms7E4.Perturb

/-!
# The stage inverse from the disk model, and the stage maps pinned to it

Manuscript `diophantine_zq.tex`, Lemma 8.8 (tex 3895–3986, the comparison `i : K₀ → R₀` at the
fibre `t = 0` of each stage) and (5.7c) (tex 5315–5353): "At `t = 0` the moving character is
trivial. At either place over the good split moving prime `r_i`, the unramified condition is the
ordinary Kummer condition. Replacing it by the full condition adds the singular complex
`Q_{r_i,w} = [ℤ₂² --(Φ_{r_i} − r_i)--> ℤ₂²]` in degrees one and two … `det(Φ_{r_i} − r_i) =
r_i(r_i + 1 − a_{r_i})` … so this determinant is nonzero and has valuation at most `c_E`."

**The stage model at a retained stage** (`StageDiskModel`): modulo `2^s`, the `t = 0` stage
matrices of the package are, in the retained coordinates, the differentials of `M_K` extended by
the two singular disks `Φ_w − r` (Frobenius matrices with trace `a` and determinant `r`):
`T = P (A ⊕ disk) P⁻¹`. **The pin of `ιₛ`**: the genuine composite `p ∘ ιₛ ∘ (j ⊗ 1)` (its matrices
`compMat0 … compMat3`, built from the comparison `ιₛ` itself) is `P ∘ inclusion` up to a
homotopy `s`. So `ιₛ` is no longer a free chain map: the zero map is excluded as soon as `M_K`
has a nonzero degree-zero cycle modulo `2^s` (`compMat0_ne_zero`, `iota_ne_zero`).

* `det_frob_sub` (PROVED): `det(Φ − r) = r(r + 1 − a)` for a `2 × 2` matrix of trace `a` and
  determinant `r`;
* `dvd_two_pow_of_valuation_le` (PROVED): `x ≠ 0`, `v₂(x) ≤ n` give `x ∣ 2^n`;
* `StageDiskModel`, `StageDiskInput` (definitions, data: the input);
* **`StageDiskInput.toInverse`** (definition; identities PROVED): the `λₛ`-homotopy inverse
  `StageInverseInput` with `λₛ = det(Φ_w − r) det(Φ_{w'} − r)` and `λₛ ∣ 2^{2c}`, the inverse
  supplied by the disk splitting;
* `StageMapsGenuine` (definition, data): the stage comparisons with the disk model and the support
  field `S ⊆ S₀ s` (the Kummer support inside the stage support); `StageMapsGenuine.toInverse`.

Kinds: definitions and PROVED. Input: the stage model (M: tex 5315–5353).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E4

open CategoryTheory Matrix Filter NumberField IsDedekindDomain
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53.ClearingComplex (BlockComplex)
open ZInQ.Manuscript.RC.BaseZeroLimit (twoAdicStage)
open ZInQ.Manuscript.RC53Assist.CentralKummer (tateKummerSelData)
open ZInQ.Contrib.OneProof.MsHeegnerStages (bcCx bcHom bcBlock blockEquiv Rz stageFibreData
  stageD0)
open ZInQ.Contrib.OneProof.Ms2CentralFibre (CmpMats MatIn)
open ZInQ.Contrib.OneProof.Ms3StageMaps

/-! ### Two arithmetic facts -/

/-- **`det(Φ − r) = r(r + 1 − a)`** for a `2 × 2` matrix with trace `a` and determinant `r`
(tex 5326–5330). PROVED. -/
theorem det_frob_sub {R : Type} [CommRing R] (Φ : Matrix (Fin 2) (Fin 2) R) (a r : R)
    (htr : Φ.trace = a) (hdet : Φ.det = r) : (Φ - r • (1 : Matrix (Fin 2) (Fin 2) R)).det =
      r * (r + 1 - a) := by
  rw [Matrix.trace_fin_two] at htr
  rw [Matrix.det_fin_two] at hdet ⊢
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), mul_zero, sub_zero]
  rw [← htr, ← hdet]
  ring

/-- **A nonzero `2`-adic integer of valuation at most `n` divides `2^n`.** PROVED. -/
theorem dvd_two_pow_of_valuation_le {x : ℤ_[2]} (hx : x ≠ 0) {n : ℕ} (hv : x.valuation ≤ n) :
    x ∣ 2 ^ n := by
  have hs := PadicInt.unitCoeff_spec hx
  set u := PadicInt.unitCoeff hx
  set v := x.valuation
  refine ⟨((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) * 2 ^ (n - v), ?_⟩
  rw [hs]
  push_cast
  rw [show (u : ℤ_[2]) * 2 ^ v * (((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) * 2 ^ (n - v)) =
      ((u : ℤ_[2]) * ((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2])) * (2 ^ v * 2 ^ (n - v)) by ring,
    ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, ← pow_add, Nat.add_sub_cancel' hv]

/-- The two singular disks `diag(Φ − r, Φ' − r)`. Definition. -/
def diskB (Φ Φ' : Matrix (Fin 2) (Fin 2) ℤ_[2]) (r : ℤ_[2]) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ_[2] :=
  Matrix.fromBlocks (Φ - r • 1) 0 0 (Φ' - r • 1)

theorem det_diskB (Φ Φ' : Matrix (Fin 2) (Fin 2) ℤ_[2]) (r : ℤ_[2]) :
    (diskB Φ Φ' r).det = (Φ - r • 1).det * (Φ' - r • 1).det :=
  Matrix.det_fromBlocks_zero₂₁ _ _ _

/-! ### The stage model at a retained stage -/

section BaseZero

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.SelmerComplex (Places)
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators GenuineCochainsInjective)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf (GenuineStageSTURS)
open ZInQ.Manuscript.RC.BaseZeroLeaf (curveOver isElliptic_curveOver)

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
  {C : TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  {P : StagedPresentation C D Fam x Ψ} [∀ s, DecidableEq (Places C.K (P.S₀ s))]
  {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators} {hInj : GenuineCochainsInjective}
  {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite} {G : Set ℕ}
  {HC : ∀ s, s ∈ G → StageClassesAtS P s}
  {K : Type} [Field K] [NumberField K] [(curveOver ℓ K).IsElliptic]
  {S : Set (HeightOneSpectrum (𝓞 K))}
  {hFull : ∀ n : ℕ, ZInQ.Manuscript.RC.CoefModules.FullTorsion K S (curveOver ℓ K) (2 ^ n)}
  {Q : GenuineStageSTURS P h28 hI hInj U hU G HC}
  (hP : KummerPerfect S (curveOver ℓ K) hFull)
  (I : StageMapsInput Q K S hFull)

/-- Reduction modulo `2^s`. -/
abbrev ρs (s : ℕ) : ℤ_[2] →+* Rz s := Ideal.Quotient.mk (twoAdicStage s)

/-- The two disk places. -/
abbrev δ2 := Fin 2 ⊕ Fin 2

/-- **The stage model at a retained stage `s`** (tex 5315–5353, 3925–3938): modulo `2^s` the
`t = 0` stage matrices `T` of the package are, in the coordinates `P` (inverse `Q`), the
differentials `A` of `M_K` extended by the two singular disks `Φ_w − r`, `Φ_{w'} − r` (`Φ` the
arithmetic Frobenius matrices on `T₂E` at the two places over the moving prime, trace `a`,
determinant `r`), with connecting blocks `X₁, X₂`; and the genuine composite `p ∘ ιₛ ∘ (j ⊗ 1)`
is `P ∘ inclusion` up to the homotopy `s₁, s₂, s₃` (the pin of `ιₛ`). Definition (data). -/
structure StageDiskModel (s : ℕ) (hs : s ∈ G) where
  /-- the moving prime, as a `2`-adic integer -/
  r : ℤ_[2]
  /-- the Frobenius trace `a_r` -/
  a : ℤ_[2]
  /-- the arithmetic Frobenius on `T₂E` at the first place over the moving prime -/
  Φ : Matrix (Fin 2) (Fin 2) ℤ_[2]
  /-- the same at the conjugate place -/
  Φ' : Matrix (Fin 2) (Fin 2) ℤ_[2]
  htr : Φ.trace = a
  hdet : Φ.det = r
  htr' : Φ'.trace = a
  hdet' : Φ'.det = r
  /-- the connecting blocks of the extension -/
  X1 : Matrix (A2 hP) δ2 (Rz s)
  X2 : Matrix (A3 hP) δ2 (Rz s)
  hX : (kummerModel hP).d2.map (ρs s) * X1 + X2 * (diskB Φ Φ' r).map (ρs s) = 0
  /-- the retained coordinates and their inverses -/
  P0 : Matrix (Fin Q.pre.m0) (A0 hP) (Rz s)
  P1 : Matrix (cD1 Q.pre.m0 Q.pre.m1 0) (A1 hP ⊕ δ2) (Rz s)
  P2 : Matrix (cD2 Q.pre.m1 Q.pre.m2 0) (A2 hP ⊕ δ2) (Rz s)
  P3 : Matrix (Fin Q.pre.m2) (A3 hP) (Rz s)
  Q0 : Matrix (A0 hP) (Fin Q.pre.m0) (Rz s)
  Q1 : Matrix (A1 hP ⊕ δ2) (cD1 Q.pre.m0 Q.pre.m1 0) (Rz s)
  Q2 : Matrix (A2 hP ⊕ δ2) (cD2 Q.pre.m1 Q.pre.m2 0) (Rz s)
  Q3 : Matrix (A3 hP) (Fin Q.pre.m2) (Rz s)
  hPQ0 : P0 * Q0 = 1
  hPQ1 : P1 * Q1 = 1
  hPQ2 : P2 * Q2 = 1
  hPQ3 : P3 * Q3 = 1
  hQP0 : Q0 * P0 = 1
  hQP1 : Q1 * P1 = 1
  hQP2 : Q2 * P2 = 1
  hQP3 : Q3 * P3 = 1
  /-- the stage matrices are `M_K` extended by the disks, in the coordinates `P` -/
  hT0 : (stageD0 Q.pre.mats s).map (ρs s) * P0 =
    P1 * splitT0 ((kummerModel hP).d0.map (ρs s))
  hT1 : ((Q.pre.mats s).d1.map PowerSeries.constantCoeff).map (ρs s) * P1 =
    P2 * splitT1 ((kummerModel hP).d1.map (ρs s)) X1 ((diskB Φ Φ' r).map (ρs s))
  hT2 : ((Q.pre.mats s).d2.map PowerSeries.constantCoeff).map (ρs s) * P2 =
    P3 * splitT2 ((kummerModel hP).d2.map (ρs s)) X2
  /-- the homotopy of the pin -/
  s1 : Matrix (Fin Q.pre.m0) (A1 hP) (Rz s)
  s2 : Matrix (cD1 Q.pre.m0 Q.pre.m1 0) (A2 hP) (Rz s)
  s3 : Matrix (cD2 Q.pre.m1 Q.pre.m2 0) (A3 hP) (Rz s)
  /-- **the pin of `ιₛ`**: the genuine composite is `P ∘ inclusion` up to the homotopy -/
  pin0 : compMat0 I (kummerModel hP) (kummerModelHom hP) s hs =
    P0 + s1 * (kummerModel hP).d0.map (ρs s)
  pin1 : compMat1 I (kummerModel hP) (kummerModelHom hP) s hs =
    P1 * Matrix.fromRows 1 0 + (stageD0 Q.pre.mats s).map (ρs s) * s1 +
      s2 * (kummerModel hP).d1.map (ρs s)
  pin2 : compMat2 I (kummerModel hP) (kummerModelHom hP) s hs =
    P2 * Matrix.fromRows 1 0 +
      ((Q.pre.mats s).d1.map PowerSeries.constantCoeff).map (ρs s) * s2 +
      s3 * (kummerModel hP).d2.map (ρs s)
  pin3 : compMat3 I (kummerModel hP) (kummerModelHom hP) s hs =
    P3 + ((Q.pre.mats s).d2.map PowerSeries.constantCoeff).map (ρs s) * s3

/-- **The stage-model input** (tex 5315–5353): a disk model at every retained stage, with the
valuation of the disk determinants bounded by `c` (tex 5331: "this determinant is nonzero and
has valuation at most `c_E`"). Definition (data). -/
structure StageDiskInput where
  /-- the bound `c_E` -/
  c : ℕ
  /-- the disk model at each retained stage -/
  M : ∀ s (hs : s ∈ G), StageDiskModel hP I s hs
  /-- the disk determinant is nonzero -/
  hne : ∀ s (hs : s ∈ G), (M s hs).r * ((M s hs).r + 1 - (M s hs).a) ≠ 0
  /-- its valuation is at most `c` -/
  hv : ∀ s (hs : s ∈ G), ((M s hs).r * ((M s hs).r + 1 - (M s hs).a)).valuation ≤ c

variable {hP I}

namespace StageDiskModel

variable {s : ℕ} {hs : s ∈ G} (M : StageDiskModel hP I s hs)

/-- The comparison over `ℤ₂/2^s` of the disk model. Definition. -/
def cmp : CmpR (Rz s) (A0 hP) (A1 hP) (A2 hP) (A3 hP) (Fin Q.pre.m0)
    (cD1 Q.pre.m0 Q.pre.m1 0) (cD2 Q.pre.m1 Q.pre.m2 0) (Fin Q.pre.m2) :=
  diskModelCmp ((kummerModel hP).d0.map (ρs s)) ((kummerModel hP).d1.map (ρs s))
    ((kummerModel hP).d2.map (ρs s)) ((stageD0 Q.pre.mats s).map (ρs s))
    (((Q.pre.mats s).d1.map PowerSeries.constantCoeff).map (ρs s))
    (((Q.pre.mats s).d2.map PowerSeries.constantCoeff).map (ρs s))
    M.X1 ((diskB M.Φ M.Φ' M.r).map (ρs s)) M.P0 M.P1 M.P2 M.P3 M.Q0 M.Q1 M.Q2 M.Q3 M.s1 M.s2 M.s3

/-- The scalar `λₛ = det(Φ_w − r) det(Φ_{w'} − r)`, integrally. Definition. -/
def lam : ℤ_[2] := (M.Φ - M.r • 1).det * (M.Φ' - M.r • 1).det

/-- `λₛ = r²(r + 1 − a)²` (tex 5326–5334). PROVED. -/
theorem lam_eq : M.lam = (M.r * (M.r + 1 - M.a)) * (M.r * (M.r + 1 - M.a)) := by
  rw [lam, det_frob_sub M.Φ M.a M.r M.htr M.hdet, det_frob_sub M.Φ' M.a M.r M.htr' M.hdet']

/-- **The disk model comparison is exact over `ℤ₂/2^s` with `λ = det(diskB)`.** PROVED. -/
theorem cmp_exact :
    M.cmp.Exact ((kummerModel hP).d0.map (ρs s)) ((kummerModel hP).d1.map (ρs s))
      ((kummerModel hP).d2.map (ρs s)) ((stageD0 Q.pre.mats s).map (ρs s))
      (((Q.pre.mats s).d1.map PowerSeries.constantCoeff).map (ρs s))
      (((Q.pre.mats s).d2.map PowerSeries.constantCoeff).map (ρs s)) ∧
      M.cmp.lam = (ρs s) M.lam := by
  have h10 : (kummerModel hP).d1.map (ρs s) * (kummerModel hP).d0.map (ρs s) = 0 := by
    rw [← Matrix.map_mul, (kummerModel hP).d1_d0, Matrix.map_zero _ (map_zero _)]
  have h21 : (kummerModel hP).d2.map (ρs s) * (kummerModel hP).d1.map (ρs s) = 0 := by
    rw [← Matrix.map_mul, (kummerModel hP).d2_d1, Matrix.map_zero _ (map_zero _)]
  obtain ⟨hE, hl⟩ := diskModelCmp_exact _ _ _ _ _ _ M.X1 M.X2 _ M.P0 M.P1 M.P2 M.P3 M.Q0 M.Q1
    M.Q2 M.Q3 M.s1 M.s2 M.s3 h10 h21 M.hX M.hPQ0 M.hPQ1 M.hPQ2 M.hPQ3 M.hQP0 M.hQP1 M.hQP2
    M.hQP3 M.hT0 M.hT1 M.hT2
  refine ⟨hE, ?_⟩
  change (diskModelCmp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).lam = _
  rw [hl, ← RingHom.mapMatrix_apply, ← RingHom.map_det, det_diskB]
  rfl

end StageDiskModel

variable (J : StageDiskInput hP I)

/-- `λₛ ∣ 2^{2c}`. PROVED. -/
theorem StageDiskInput.lam_dvd (s : ℕ) (hs : s ∈ G) : (J.M s hs).lam ∣ 2 ^ (2 * J.c) := by
  rw [StageDiskModel.lam_eq]
  have hne := J.hne s hs
  have hv := J.hv s hs
  have h1 := dvd_two_pow_of_valuation_le hne hv
  rw [two_mul, pow_add]
  exact mul_dvd_mul h1 h1

/-- The comparison over `ℤ₂` read off the disk model and the genuine composite. -/
theorem StageDiskInput.map_cmpWith (s : ℕ) (hs : s ∈ G) :
    (matsToR (cmpWith hP I s hs (liftMat s (J.M s hs).cmp.g0) (liftMat s (J.M s hs).cmp.g1)
      (liftMat s (J.M s hs).cmp.g2) (liftMat s (J.M s hs).cmp.g3) (liftMat s (J.M s hs).cmp.h1)
      (liftMat s (J.M s hs).cmp.h2) (liftMat s (J.M s hs).cmp.h3) (liftMat s (J.M s hs).cmp.k1)
      (liftMat s (J.M s hs).cmp.k2) (liftMat s (J.M s hs).cmp.k3) (J.M s hs).lam)).map (ρs s) =
      (J.M s hs).cmp := by
  have e := (J.M s hs).cmp_exact.2
  simp only [matsToR, cmpWith, CmpR.map, liftMat_map]
  rw [(J.M s hs).pin0, (J.M s hs).pin1, (J.M s hs).pin2, (J.M s hs).pin3, ← e]
  show _ = CmpR.mk (J.M s hs).cmp.f0 (J.M s hs).cmp.f1 (J.M s hs).cmp.f2 (J.M s hs).cmp.f3
    (J.M s hs).cmp.g0 (J.M s hs).cmp.g1 (J.M s hs).cmp.g2 (J.M s hs).cmp.g3 (J.M s hs).cmp.h1
    (J.M s hs).cmp.h2 (J.M s hs).cmp.h3 (J.M s hs).cmp.k1 (J.M s hs).cmp.k2 (J.M s hs).cmp.k3
    (J.M s hs).cmp.lam
  congr 1
  · exact (diskModelCmp_f0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
  · exact (diskModelCmp_f3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm

/-- **The `λₛ`-homotopy inverse from the disk model** (tex 5315–5353): `g, h, k` the integral
lifts of those of the disk-model comparison, `λₛ = det(Φ_w − r) det(Φ_{w'} − r)`, `B = 2c`; the
identities modulo `2^s` hold because the comparison with forward map the genuine composite
reduces to the exact disk-model comparison (`cmp_exact`). Definition (identities PROVED). -/
def StageDiskInput.toInverse : StageInverseInput hP I where
  g0 s hs := liftMat s (J.M s hs).cmp.g0
  g1 s hs := liftMat s (J.M s hs).cmp.g1
  g2 s hs := liftMat s (J.M s hs).cmp.g2
  g3 s hs := liftMat s (J.M s hs).cmp.g3
  h1 s hs := liftMat s (J.M s hs).cmp.h1
  h2 s hs := liftMat s (J.M s hs).cmp.h2
  h3 s hs := liftMat s (J.M s hs).cmp.h3
  k1 s hs := liftMat s (J.M s hs).cmp.k1
  k2 s hs := liftMat s (J.M s hs).cmp.k2
  k3 s hs := liftMat s (J.M s hs).cmp.k3
  lam s hs := (J.M s hs).lam
  B := 2 * J.c
  hlam := Filter.Eventually.of_forall fun s hs => J.lam_dvd s hs
  holds := Filter.Eventually.of_forall fun s hs => by
    rw [holds_iff_map_exact]
    change ((matsToR _).map (ρs s)).Exact _ _ _ _ _ _
    rw [J.map_cmpWith s hs]
    exact (J.M s hs).cmp_exact.1

/-- The scalar of the produced inverse is the disk determinant. PROVED. -/
theorem StageDiskInput.toInverse_lam (s : ℕ) (hs : s ∈ G) :
    J.toInverse.lam s hs = (J.M s hs).r * ((J.M s hs).r + 1 - (J.M s hs).a) *
      ((J.M s hs).r * ((J.M s hs).r + 1 - (J.M s hs).a)) :=
  (J.M s hs).lam_eq

/-! ### The pin excludes the zero map -/

/-- If the comparison `ιₛ` vanishes in degree `0`, the genuine composite vanishes in degree
`0`. PROVED. -/
theorem compMat0_eq_zero_of_iota (s : ℕ) (hs : s ∈ G)
    (h0 : ∀ y, (I.ι s hs).f 0 0 rfl y = 0) :
    compMat0 I (kummerModel hP) (kummerModelHom hP) s hs = 0 := by
  have : (compAt I (kummerModel hP) (kummerModelHom hP) s hs 0 :
      (MA0 (kummerModel hP) → Rz s) →ₗ[Rz s] (Fin Q.pre.m0 → Rz s)) = 0 := by
    ext y
    simp only [compAt, LinearMap.coe_comp, Function.comp_apply, h0, map_zero,
      LinearMap.zero_apply]
  simp only [compMat0, this]
  exact LinearEquiv.map_zero _

/-- **The pin excludes the zero map**: at a retained stage with a disk model, if `M_K` has a
nonzero degree-zero cycle modulo `2^s` (as it has: `H⁰(C_K ⊗ ℤ/2^s) = E(K)[2^s] ⊇ E[2]`, tex
5272–5273), the genuine composite is nonzero in degree `0`. PROVED. -/
theorem StageDiskModel.compMat0_ne_zero {s : ℕ} {hs : s ∈ G} (M : StageDiskModel hP I s hs)
    {v : A0 hP → Rz s} (hv : v ≠ 0) (hcyc : (kummerModel hP).d0.map (ρs s) *ᵥ v = 0) :
    compMat0 I (kummerModel hP) (kummerModelHom hP) s hs ≠ 0 := by
  intro h0
  have e := M.pin0
  rw [h0] at e
  have h1 : (M.P0 + M.s1 * (kummerModel hP).d0.map (ρs s)) *ᵥ v = M.P0 *ᵥ v := by
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hcyc, Matrix.mulVec_zero, add_zero]
  rw [← e, Matrix.zero_mulVec] at h1
  apply hv
  calc v = (M.Q0 * M.P0) *ᵥ v := by rw [M.hQP0, Matrix.one_mulVec]
    _ = M.Q0 *ᵥ (M.P0 *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [← h1, Matrix.mulVec_zero]

/-- **So `ιₛ` is not the zero map** under the same hypotheses. PROVED. -/
theorem StageDiskModel.iota_ne_zero {s : ℕ} {hs : s ∈ G} (M : StageDiskModel hP I s hs)
    {v : A0 hP → Rz s} (hv : v ≠ 0) (hcyc : (kummerModel hP).d0.map (ρs s) *ᵥ v = 0) :
    ∃ y, (I.ι s hs).f 0 0 rfl y ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  exact M.compMat0_ne_zero hv hcyc (compMat0_eq_zero_of_iota s hs h)

end BaseZero

end ZInQ.Contrib.OneProof.Ms7E4
