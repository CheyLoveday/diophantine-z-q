import ZInQKernel.Contrib.OneProof.MsProp96.StartSplit
import ZInQKernel.Contrib.OneProof.GenuineSelmer.Package
import ZInQKernel.Contrib.CloudB3RC53.UniformSwitch.PrimitiveKernel
import ZInQKernel.Contrib.OneProof.RC.Rings.HeightOne

/-!
# The actual start stage at a height-one prime

Manuscript `diophantine_zq.tex`, Proposition `ex:limits-uniform-lower-bound` (tex 4928–4934,
4958–4963), paragraph "Height-one regularity" (tex 4976–4993), on the limit chain of Lemma
`ex:limits-inner-limit` (tex 4385–4451).

The limit chain of an address package is a tuple of matrices over `Λ` (the ultralimit of the
retained stage models). Its model of `C_∅`,

  `Λ^{m₀} --d⁰--> Λ^{m₀} ⊕ Λ ⊕ Λ^{m₁} --d¹--> Λ^{m₁} ⊕ Λ ⊕ Λ^{m₂} --d²--> Λ^{m₂}`,

with the actual cycle `z_P` and the actual functional `λ_P`, has Knudsen–Mumford coordinate
`u_prim` over `Frac Λ` (`AddressPackage.uPrimG`). At a height-one prime `𝔭` of `Λ`, over the
discrete valuation ring `R = Λ_𝔭`:

* `startCx A 𝔭`, `startZ`, `startL`: the localized model and the images of the actual cycle and
  functional; `uPrimG_eq_start` (PROVED): `u_prim` is the coordinate of its generic fibre;
* `startCancel` (PROVED, from `u_prim ≠ 0`): the degree-zero and degree-three disks cancel over
  `R` (tex 4983–4986), leaving a square block `D` of size `m₁ + 1`;
* **`actualStartStage A 𝔭 h𝔭 hne : TwoTermStage (toFracAt 𝔭)`** (definition): `D`, the surviving
  coordinates of the actual cycle as `z`, the surviving coordinates of the actual functional times
  the torsion factor of the cancelled disks as `w`, and **`actualStartStage_u`** (PROVED):
  its coordinate is `A.uPrimG`;
* rank-one start (tex 4928–4934, 4987–4991): **`actualStartStage_finrank_ker`** (PROVED): the
  generic kernel of `D` has dimension one; `actualStartStage_z_ne_zero`, and
  **`actualStartStage_primitiveKernel`** (PROVED): a primitive kernel vector exists;
* `stageOf` (definition): the same construction from any cancellation datum over any domain, and
  `stageOf_u`; the Λ-level stage of a Λ-level cancellation and its base change to `Λ_𝔭`
  (`limitStage`, `limitStage_baseChange_u`).

The only hypothesis beyond the package is `A.uPrimG ≠ 0` (equivalently, the generic augmented
complex is exact: `H⁰ = H³ = 0`, `H¹` spanned by the actual cycle, `H²` detected by the actual
functional); when `u_prim = 0` regularity at `𝔭` is trivial.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.MsProp96

open NumberField IsDedekindDomain IsLocalRing
open Matrix Filter ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Central
  ZInQ.Manuscript.RC.Uniform ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CommonCoordinate
  ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Contrib.CloudB3RC53.ClearingComplex (σBlock)
open ZInQ.Contrib.CloudB3RC53.UniformSwitch (TwoTermStage toFracAt toFracAt_injective
  PrimitiveKernelVector exists_primitiveKernelVector)

/-! ### The stage of a cancellation datum -/

section Generic

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] {ι0 ι1 ι2 ι3 : Type*} [Fintype ι0]
  [Fintype ι1] [Fintype ι2] [Fintype ι3] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2]
  [DecidableEq ι3]

/-- **The square two-term stage of a cancellation datum** (tex 4983–4986): `D`, the surviving
coordinates of the cycle `z`, the surviving coordinates of the functional `λ` times the torsion
factor of the cancelled disks, and the Knudsen–Mumford coordinate of the generic fibre.
Kind: definition. -/
def stageOf (ι : R →+* K) (hι : Function.Injective ι) {C : FourCx R ι0 ι1 ι2 ι3} {m : ℕ}
    (cd : CancelData C (m + 1)) (z : ι1 → R) (lam : ι2 → R) (hz : C.d1 *ᵥ z = 0)
    (hlam : lam ᵥ* C.d1 = 0) (σ : (ι0 ⊕ Unit) ⊕ ι2 ≃ ι1 ⊕ (ι3 ⊕ Unit))
    (h : Nonempty (Contraction ((fcMap C ι).aug (ι ∘ z) (ι ∘ lam) (fcMap_hz C ι hz)
      (fcMap_hlam C ι hlam)).toBased)) : TwoTermStage ι where
  n := m
  D := cd.D
  z := cd.zS z
  w := cd.factor σ • cd.wS lam
  u := kmCoord (fcMap C ι) (ι ∘ z) (ι ∘ lam) (fcMap_hz C ι hz) (fcMap_hlam C ι hlam) σ
  hz := cd.hDz hz
  hw := by rw [smul_vecMul, cd.hwD hlam, smul_zero]
  hu := cd.coord ι hι z lam _ _ σ h.some

omit [IsDomain R] in
theorem stageOf_u (ι : R →+* K) (hι : Function.Injective ι) {C : FourCx R ι0 ι1 ι2 ι3} {m : ℕ}
    (cd : CancelData C (m + 1)) (z : ι1 → R) (lam : ι2 → R) (hz : C.d1 *ᵥ z = 0)
    (hlam : lam ᵥ* C.d1 = 0) (σ : (ι0 ⊕ Unit) ⊕ ι2 ≃ ι1 ⊕ (ι3 ⊕ Unit))
    (h : Nonempty (Contraction ((fcMap C ι).aug (ι ∘ z) (ι ∘ lam) (fcMap_hz C ι hz)
      (fcMap_hlam C ι hlam)).toBased)) :
    (stageOf ι hι cd z lam hz hlam σ h).u =
      kmCoord (fcMap C ι) (ι ∘ z) (ι ∘ lam) (fcMap_hz C ι hz) (fcMap_hlam C ι hlam) σ := rfl

omit [IsDomain R] in
/-- **The generic kernel of the stage has dimension one** and its class is nonzero (tex
4928–4934). Kind: PROVED. -/
theorem stageOf_kernel (ι : R →+* K) (hι : Function.Injective ι) {C : FourCx R ι0 ι1 ι2 ι3}
    {m : ℕ} (cd : CancelData C (m + 1)) (z : ι1 → R) (lam : ι2 → R) (hz : C.d1 *ᵥ z = 0)
    (hlam : lam ᵥ* C.d1 = 0) (σ : (ι0 ⊕ Unit) ⊕ ι2 ≃ ι1 ⊕ (ι3 ⊕ Unit))
    (h : Nonempty (Contraction ((fcMap C ι).aug (ι ∘ z) (ι ∘ lam) (fcMap_hz C ι hz)
      (fcMap_hlam C ι hlam)).toBased)) :
    Module.finrank K (LinearMap.ker ((stageOf ι hι cd z lam hz hlam σ h).D.map ι).mulVecLin) = 1 ∧
      ∃ i, (stageOf ι hι cd z lam hz hlam σ h).z i ≠ 0 := by
  obtain ⟨hne, hker, -⟩ := cd.kernel ι hι z lam _ _ h.some
  set v : Fin (m + 1) → K := ι ∘ cd.zS z with hv
  have hDv : (cd.D.map ι) *ᵥ v = 0 := by
    ext i
    have := RingHom.map_mulVec ι cd.D (cd.zS z) i
    rw [cd.hDz hz] at this
    simpa [hv] using this.symm
  have hspan : LinearMap.ker (cd.D.map ι).mulVecLin = K ∙ v := by
    ext x
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
    constructor
    · intro hx
      obtain ⟨a, rfl⟩ := hker x hx
      exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩
      rw [mulVec_smul, hDv, smul_zero]
  refine ⟨?_, ?_⟩
  · change Module.finrank K (LinearMap.ker (cd.D.map ι).mulVecLin) = 1
    rw [hspan, finrank_span_singleton hne]
  · by_contra hall
    simp only [not_exists, not_not] at hall
    apply hne
    ext i
    change ι (cd.zS z i) = 0
    rw [show cd.zS z i = 0 from hall i, map_zero]

/-- Congruence of the coordinate in the complex, the cycle and the functional. Kind: PROVED. -/
theorem kmCoord_congr' {C C' : FourCx K ι0 ι1 ι2 ι3} (hC : C = C') {z z' : ι1 → K}
    (hzz : z = z') {lam lam' : ι2 → K} (hll : lam = lam') (hz : C.d1 *ᵥ z = 0)
    (hz' : C'.d1 *ᵥ z' = 0) (hlam : lam ᵥ* C.d1 = 0) (hlam' : lam' ᵥ* C'.d1 = 0)
    (σ : (ι0 ⊕ Unit) ⊕ ι2 ≃ ι1 ⊕ (ι3 ⊕ Unit)) :
    kmCoord C z lam hz hlam σ = kmCoord C' z' lam' hz' hlam' σ := by
  subst hC hzz hll; rfl

end Generic

/-! ### The limit chain of an address package -/

section Package

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}
  (A : AddressPackage C D F x Ψ U hU h28 hI)

/-- **The limit chain over `Λ`** (tex 4444–4448): the ultralimit of the retained stage data.
Kind: definition. -/
abbrev limCh : ChainMat LamI A.Q.pre.m0 A.Q.pre.m1 A.Q.pre.m2 := limitChain A.Q.pre.mats U

/-- Its identities hold exactly over `Λ` (tex 4444–4448). Kind: PROVED. -/
theorem limCh_holds : ∃ f n, (limCh A).Holds ⊥ f n :=
  ⟨_, _, limit_holds A.Q.pre.mats hU _ _ (A.Q.pre.mats_hs U A.Q.hG)⟩

/-- **The model of `C_∅` of the limit chain, over `Λ`** (tex 4185–4193, 4444–4448).
Kind: definition. -/
def limitCx : FourCx Lambda (Fin A.Q.pre.m0) (cD1 A.Q.pre.m0 A.Q.pre.m1 0)
    (cD2 A.Q.pre.m1 A.Q.pre.m2 0) (Fin A.Q.pre.m2) where
  d0 := (limCh A).d0
  d1 := (limCh A).d1
  d2 := (limCh A).d2
  d10 := by
    obtain ⟨f, n, H⟩ := limCh_holds A
    exact Matrix.ext fun a b => Ideal.mem_bot.mp (H.h10 a b)
  d21 := by
    obtain ⟨f, n, H⟩ := limCh_holds A
    exact Matrix.ext fun a b => Ideal.mem_bot.mp (H.h21 a b)

/-- The actual cycle of the limit chain (tex 4153). Kind: definition. -/
def limZ : cD1 A.Q.pre.m0 A.Q.pre.m1 0 → Lambda := (limCh A).zP0

/-- The actual functional of the limit chain (tex 4171–4172). Kind: definition. -/
def limL : cD2 A.Q.pre.m1 A.Q.pre.m2 0 → Lambda := (limCh A).lP0

theorem limZ_cycle : (limitCx A).d1 *ᵥ limZ A = 0 := by
  obtain ⟨f, n, H⟩ := limCh_holds A
  exact funext fun a => Ideal.mem_bot.mp (H.hzP0 a)

theorem limL_closed : limL A ᵥ* (limitCx A).d1 = 0 := by
  obtain ⟨f, n, H⟩ := limCh_holds A
  exact funext fun a => Ideal.mem_bot.mp (H.hlP0 a)

/-- The orientation of the model of `C_∅` (tex 3877–3892). Kind: definition. -/
abbrev σ0 : (Fin A.Q.pre.m0 ⊕ Unit) ⊕ cD2 A.Q.pre.m1 A.Q.pre.m2 0 ≃
    cD1 A.Q.pre.m0 A.Q.pre.m1 0 ⊕ (Fin A.Q.pre.m2 ⊕ Unit) :=
  σBlock A.Q.pre.m0 (A.Q.pre.m1 + 4 * 0) A.Q.pre.m2

/-- **The primitive coordinate is the coordinate of the generic fibre of the limit model**
(tex 4153, 4185–4193). Kind: PROVED. -/
theorem uPrimG_eq_kmCoord : A.uPrimG = kmCoord (fcMap (limitCx A) lamToF) (lamToF ∘ limZ A)
    (lamToF ∘ limL A) (fcMap_hz _ _ (limZ_cycle A)) (fcMap_hlam _ _ (limL_closed A)) (σ0 A) := by
  unfold AddressPackage.uPrimG StageChainsS.limV ChainMat.chainV ChainMat.vPrim
  exact kmCoord_cx_congr (fourCx_eq_of rfl rfl rfl) _ _ _ _ _

variable (P : Ideal Lambda) [P.IsPrime]

/-- **The localized model** over `Λ_𝔭` (tex 4979): the image of the limit model. Kind:
definition. -/
def startCx := fcMap (limitCx A) (algebraMap Lambda (Localization.AtPrime P))

/-- The image of the actual cycle in `Λ_𝔭`. Kind: definition. -/
def startZ : cD1 A.Q.pre.m0 A.Q.pre.m1 0 → Localization.AtPrime P :=
  algebraMap Lambda (Localization.AtPrime P) ∘ limZ A

/-- The image of the actual functional in `Λ_𝔭`. Kind: definition. -/
def startL : cD2 A.Q.pre.m1 A.Q.pre.m2 0 → Localization.AtPrime P :=
  algebraMap Lambda (Localization.AtPrime P) ∘ limL A

theorem startZ_cycle : (startCx A P).d1 *ᵥ startZ A P = 0 := fcMap_hz _ _ (limZ_cycle A)

theorem startL_closed : startL A P ᵥ* (startCx A P).d1 = 0 := fcMap_hlam _ _ (limL_closed A)

theorem toFracAt_algebraMap (a : Lambda) :
    toFracAt P (algebraMap Lambda (Localization.AtPrime P) a) = lamToF a := by
  simp [toFracAt]

/-- **The primitive coordinate is the coordinate of the generic fibre of the localized model**.
Kind: PROVED. -/
theorem uPrimG_eq_start : A.uPrimG = kmCoord (fcMap (startCx A P) (toFracAt P))
    (toFracAt P ∘ startZ A P) (toFracAt P ∘ startL A P) (fcMap_hz _ _ (startZ_cycle A P))
    (fcMap_hlam _ _ (startL_closed A P)) (σ0 A) := by
  rw [uPrimG_eq_kmCoord]
  apply kmCoord_congr'
  · apply fourCx_eq_of <;>
      · ext i j
        simp [startCx, fcMap]
  · ext i; simp [startZ]
  · ext i; simp [startL]

/-- **A nonzero primitive coordinate makes the generic augmented fibre contractible**.
Kind: PROVED. -/
theorem start_contraction (hne : A.uPrimG ≠ 0) :
    Nonempty (Contraction ((fcMap (startCx A P) (toFracAt P)).aug (toFracAt P ∘ startZ A P)
      (toFracAt P ∘ startL A P) (fcMap_hz _ _ (startZ_cycle A P))
      (fcMap_hlam _ _ (startL_closed A P))).toBased) := by
  apply nonempty_contraction_of_kmCoord_ne_zero _ _ _ _ _ (σ0 A)
  rw [← uPrimG_eq_start]
  exact hne

/-- **The degree-zero and degree-three disks cancel over `Λ_𝔭`** (tex 4983–4986), for a
height-one prime and `u_prim ≠ 0`, leaving a square block of size `m₁ + 1`. Kind: PROVED. -/
theorem startCancel (hP : P.height = 1) (hne : A.uPrimG ≠ 0) :
    Nonempty (CancelData (startCx A P) (A.Q.pre.m1 + 1)) := by
  have := ZInQ.Manuscript.RC.Rings.isDiscreteValuationRing_atPrime_of_height_one P hP
  obtain ⟨h⟩ := start_contraction A P hne
  refine nonempty_cancelData _ ?_ ?_ _ ?_ ?_
  · exact injective_d0_of_map _ _ (toFracAt_injective P) (injective_d0_of_contraction _ _ _ _ _ h)
  · exact injective_d2T_of_map _ _ (toFracAt_injective P) (injective_d2T_of_contraction _ _ _ _ _ h)
  · simp [Fintype.card_sum]; omega
  · simp [Fintype.card_sum]; omega

/-- **The actual start stage at a height-one prime** (tex 4976–4993): over `R = Λ_𝔭`, the square
two-term model obtained from the localized limit model by cancelling the degree-zero and
degree-three disks, with the surviving coordinates of the actual cycle as class and the
surviving coordinates of the actual functional (times the torsion factor of the cancelled disks)
as functional. Kind: definition. -/
def actualStartStage (hP : P.height = 1) (hne : A.uPrimG ≠ 0) : TwoTermStage (toFracAt P) :=
  stageOf (toFracAt P) (toFracAt_injective P) (startCancel A P hP hne).some (startZ A P)
    (startL A P) (startZ_cycle A P) (startL_closed A P) (σ0 A) (start_contraction A P hne)

/-- **The coordinate of the actual start stage is the primitive coordinate** (tex 4153,
4983–4986). Kind: PROVED. -/
theorem actualStartStage_u (hP : P.height = 1) (hne : A.uPrimG ≠ 0) :
    (actualStartStage A P hP hne).u = A.uPrimG :=
  (uPrimG_eq_start A P).symm

/-- **Rank-one start** (tex 4928–4934, 4987–4991): the generic kernel of the start stage has
dimension one, and its class is nonzero. Kind: PROVED. -/
theorem actualStartStage_finrank_ker (hP : P.height = 1) (hne : A.uPrimG ≠ 0) :
    Module.finrank (FractionRing Lambda)
      (LinearMap.ker ((actualStartStage A P hP hne).D.map (toFracAt P)).mulVecLin) = 1 :=
  (stageOf_kernel _ _ _ _ _ _ _ _ _).1

theorem actualStartStage_z_ne_zero (hP : P.height = 1) (hne : A.uPrimG ≠ 0) :
    ∃ i, (actualStartStage A P hP hne).z i ≠ 0 :=
  (stageOf_kernel _ _ _ _ _ _ _ _ _).2

/-- **The primitive kernel vector of the start stage exists** (tex 4987–4991). Kind: PROVED. -/
theorem actualStartStage_primitiveKernel (hP : P.height = 1) (hne : A.uPrimG ≠ 0) :
    Nonempty (PrimitiveKernelVector (actualStartStage A P hP hne) (resAt P)) := by
  have := ZInQ.Manuscript.RC.Rings.isDiscreteValuationRing_atPrime_of_height_one P hP
  exact exists_primitiveKernelVector (toFracAt_injective P) (resAt P) _
    (actualStartStage_z_ne_zero A P hP hne)

/-! ### A Λ-level cancellation and its base change -/

theorem lamToF_injective : Function.Injective lamToF :=
  IsFractionRing.injective Lambda (FractionRing Lambda)

theorem algebraMap_atPrime_injective :
    Function.Injective (algebraMap Lambda (Localization.AtPrime P)) :=
  IsLocalization.injective (Localization.AtPrime P) (Ideal.primeCompl_le_nonZeroDivisors P)

/-- The generic augmented fibre of the limit model is contractible when `u_prim ≠ 0`.
Kind: PROVED. -/
theorem limit_contraction (hne : A.uPrimG ≠ 0) :
    Nonempty (Contraction ((fcMap (limitCx A) lamToF).aug (lamToF ∘ limZ A) (lamToF ∘ limL A)
      (fcMap_hz _ _ (limZ_cycle A)) (fcMap_hlam _ _ (limL_closed A))).toBased) := by
  apply nonempty_contraction_of_kmCoord_ne_zero _ _ _ _ _ (σ0 A)
  rw [← uPrimG_eq_kmCoord]
  exact hne

/-- **The Λ-level stage of a Λ-level cancellation** (when the degree-zero and degree-three disks
of the limit model split over `Λ`). Kind: definition. -/
def limitStage (cd : CancelData (limitCx A) (A.Q.pre.m1 + 1)) (hne : A.uPrimG ≠ 0) :
    TwoTermStage lamToF :=
  stageOf lamToF lamToF_injective cd (limZ A) (limL A) (limZ_cycle A) (limL_closed A) (σ0 A)
    (limit_contraction A hne)

theorem limitStage_u (cd : CancelData (limitCx A) (A.Q.pre.m1 + 1)) (hne : A.uPrimG ≠ 0) :
    (limitStage A cd hne).u = A.uPrimG :=
  (uPrimG_eq_kmCoord A).symm

/-- **Base change of the Λ-level stage to `Λ_𝔭`**: the stage of the image cancellation, whose
`D`, `z`, `w` are the images of the Λ-level ones. Kind: definition. -/
def limitStageAt (cd : CancelData (limitCx A) (A.Q.pre.m1 + 1)) (hne : A.uPrimG ≠ 0) :
    TwoTermStage (toFracAt P) :=
  stageOf (toFracAt P) (toFracAt_injective P) (cd.map _ (algebraMap_atPrime_injective P))
    (startZ A P) (startL A P) (startZ_cycle A P) (startL_closed A P) (σ0 A)
    (start_contraction A P hne)

theorem limitStageAt_u (cd : CancelData (limitCx A) (A.Q.pre.m1 + 1)) (hne : A.uPrimG ≠ 0) :
    (limitStageAt A P cd hne).u = A.uPrimG :=
  (uPrimG_eq_start A P).symm

theorem limitStageAt_D (cd : CancelData (limitCx A) (A.Q.pre.m1 + 1)) (hne : A.uPrimG ≠ 0) :
    (limitStageAt A P cd hne).D = cd.D.map (algebraMap Lambda (Localization.AtPrime P)) := rfl

theorem limitStageAt_z (cd : CancelData (limitCx A) (A.Q.pre.m1 + 1)) (hne : A.uPrimG ≠ 0) :
    (limitStageAt A P cd hne).z =
      algebraMap Lambda (Localization.AtPrime P) ∘ (limitStage A cd hne).z :=
  cd.map_zS _ (algebraMap_atPrime_injective P) (limZ A)

theorem limitStageAt_w (cd : CancelData (limitCx A) (A.Q.pre.m1 + 1)) (hne : A.uPrimG ≠ 0) :
    (limitStageAt A P cd hne).w =
      algebraMap Lambda (Localization.AtPrime P) ∘ (limitStage A cd hne).w :=
  cd.map_factor_wS _ (algebraMap_atPrime_injective P) (limL A) (σ0 A)

end Package

end ZInQ.Contrib.OneProof.MsProp96
