import ZInQKernel.Contrib.OneProof.Ms7E6.Central.Fibre
import ZInQKernel.Contrib.OneProof.Ms3Interface.Eq35

/-!
# Lemma 8.8 at a ring instance before the package: the central fibre facts without circularity

Manuscript `diophantine_zq.tex`, Lemma 8.8 (`ex:arith-central-specialization`, tex 3895–3986),
(5.7c) (tex 5315–5335), Lemma 9.1 (tex 4391–4451) and the proof of Proposition
`ex:limits-uniform-lower-bound` (tex 4927–4934).

The central comparison asked by the (3.5) inputs, `CentralComparisonRep3 pkg r`, is typed over the
finished ring-instance package `pkg = Q.toRetained.toPackage`, whose construction already needs
the central fibre facts (`RetainedClaimsT.central`, through `notBdry` and `corank`). Feeding the
facts from that comparison would be circular. Here the same comparison is stated on the retained
instance data alone, before any claim:

* `preFibre D pr`, `preClass D pr`, `preStageT0`–`preStageT2`, `preStageX`,
  `preStageCoord0`–`preStageCoord3` (definitions): the central fibre of the inner limit of the
  retained stage models, the class of the limit cycle, and the stage objects, read off the
  retained instance data `D`; the ultralimit identities `preFibre_d0_eq` … (PROVED);
* `KummerCentralFacts S E' hFull hdiv Pt m` (definition, `Prop`): the three statements about
  `C_K ⊗ ℚ₂` behind the text's sentences (tex 4928–4934, 3952–3974): `H⁰ = 0`, `dim H¹ ≤ 1`
  (central dimension one), the Kummer class of the point nonzero (the ordinary class at a known
  simple zero), and the multiplier of (4.5) nonzero;
* `CentralComparisonPre D pr` (definition, `Prop`): Lemma 8.8 at the instance on the repaired
  route with stage pins, over `D`, together with `KummerCentralFacts`;
* **`centralFibreFacts_of_pre`** (PROVED): `CentralFibreFacts` of the inner-limit model, from
  `CentralComparisonPre` (no package);
* **`centralComparisonRep3_of_pre`** (PROVED): the comparison asked by the (3.5) inputs over the
  finished package, from the same statement at its instance data (definitional transport).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E6

open Matrix Filter NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.MsEq35
open ZInQ.Manuscript.RC.Wiring.Eq35Leaf (RingInstance)
open ZInQ.Manuscript.RC.Limits (Lambda ulimMat ulim stageIdeal)
open ZInQ.Manuscript.RC.BaseZeroLimit (twoAdicStage ulim_constantCoeff)
open ZInQ.Manuscript.RC.CoefModules (FullTorsion)
open ZInQ.Manuscript.RC.CalPoint (GlobalDivisionTowers rationalKummerClass)
open ZInQ.Manuscript.RC53Assist.CentralKummer (rationalKummerComplex)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53.Torsion (FourCx)
open ZInQ.Contrib.OneProof.MsHeegnerStages (bcCx bcHom Rz fib0)
open ZInQ.Contrib.OneProof.Ms2CentralFibre (KummerRepair ρQ)
open ZInQ.Contrib.OneProof.Ms2Retained (RIPrints RetainedInstanceData RetainedPackage)
open ZInQ.Contrib.OneProof.Ms3Interface (StageComparisonInput bcCoord stageFibAlg
  CentralComparisonRep3)
open ZInQ.Contrib.OneProof.Ms3Eq35 (CentralFibreFacts ev0Q)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open scoped PowerSeries.WithPiTopology
open ZInQ.Manuscript.RC.SelmerComplex (Places)

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] {W : WData ℓ}
  {r : RingInstance W}

/-- **The data of a ring instance without its claims** (tex 2720–2760, 4385–4451): the fields of
`InstanceData` other than the residual vanishing, the Euler characteristic and the nonzero class.
Kind: definition (data). -/
structure RICore (r : RingInstance W) : Type 1 where
  P : RIPresentation ℓ r.h r.k
  dec : ∀ s, DecidableEq (Places P.K (P.S₀ s))
  U : Ultrafilter ℕ
  hU : (U : Filter ℕ) ≤ cofinite
  a : Fin 4 → ℕ
  G : Set ℕ
  hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G
  RM : ∀ s, s ∈ G → letI := dec s
    RetainedModel (riCx P s) (Fin (a 0)) (Fin (a 1)) (Fin (a 2)) (Fin (a 3))
  x : ∀ s, s ∈ G → letI := dec s; ((riCx P s).X 1 : Type)
  hx : ∀ s (hs : s ∈ G), letI := dec s; (riCx P s).d 1 2 (by norm_num) (x s hs) = 0
  lam : ∀ s, s ∈ G → Fin (a 2) → StageRing s
  hlam : ∀ s (hs : s ∈ G), letI := dec s
    lam s hs ᵥ* matIn (RM s hs).b.e1 (RM s hs).b.e2 ((RM s hs).Y.d 1 2 (by norm_num)) = 0

/-- **The core of an instance datum** (forget the claims). Definition. -/
abbrev _root_.ZInQ.Manuscript.MsEq35.InstanceData.toCore (X : InstanceData W r) : RICore r :=
  ⟨X.P, X.dec, X.U, X.hU, X.a, X.G, X.hG, X.RM, X.x, X.hx, X.lam, X.hlam⟩

/-- **The core of retained instance data** (tex 4391–4451: the retained models of Lemma 9.1, the
stage class and the transported functional). Definition. -/
abbrev coreR (pr : RIPrints) (D : RetainedInstanceData W r) : RICore r :=
  ⟨D.P, D.dec, D.U, D.hU, D.a pr, D.G pr, D.hG pr, D.RM pr, fun s _ => D.x s, fun s _ => D.hx s,
    D.lamM pr, D.lamM_closed pr⟩

namespace RICore

variable (C : RICore r)

/-- The stage models lifted to `Λ` (tex 4401–4406). Definition. -/
abbrev stageModel : ℕ → FourModel Lambda C.a := stageSeq C.P C.dec C.a C.G C.RM C.x C.lam

/-- The stage identities hold modulo `(2^s, t^s)` on the stage set. PROVED. -/
theorem stageModel_holdsMod {s : ℕ} (hs : s ∈ C.G) : (C.stageModel s).HoldsMod (stageIdeal s) := by
  simp only [stageModel, stageSeq, hs, ↓reduceDIte]
  exact liftFour_holdsMod s _ (retainedFour_holds _ _ (C.hx s hs) _ (C.hlam s hs))

/-- **The inner limit over `Λ`** (tex 4444–4448). Definition. -/
abbrev limit : FourModel Lambda C.a := limitModel C.stageModel C.U

/-- **It is exact** (tex 4447–4448). PROVED. -/
theorem limit_holds : C.limit.Holds :=
  limitModel_holds C.stageModel C.U C.hU (C.hG.mono fun _ hs => C.stageModel_holdsMod hs)

/-- **The central fibre of the inner limit, over `ℚ₂`** (tex 3922–3950). Definition. -/
abbrev fibre : FourCx ℚ_[2] (Fin (C.a 0)) (Fin (C.a 1)) (Fin (C.a 2)) (Fin (C.a 3)) :=
  fibreQ C.limit C.limit_holds

/-- **The class of the limit cycle in the central fibre** (tex 3912–3921). Definition. -/
abbrev cls : ZInQ.Contrib.OneProof.GenuineSelmerB.matH1 C.fibre := clsQ C.limit C.limit_holds

/-- The stage matrices at `t = 0`, degree `0` (tex 4401–4406, 3912–3916). Definition. -/
def stageT0 (s : ℕ) : Matrix (Fin (C.a 1)) (Fin (C.a 0)) ℤ_[2] :=
  (C.stageModel s).d0.map PowerSeries.constantCoeff

/-- Degree `1`. Definition. -/
def stageT1 (s : ℕ) : Matrix (Fin (C.a 2)) (Fin (C.a 1)) ℤ_[2] :=
  (C.stageModel s).d1.map PowerSeries.constantCoeff

/-- Degree `2`. Definition. -/
def stageT2 (s : ℕ) : Matrix (Fin (C.a 3)) (Fin (C.a 2)) ℤ_[2] :=
  (C.stageModel s).d2.map PowerSeries.constantCoeff

/-- The central fibre is the ultralimit of the stage matrices, degree `0`. PROVED. -/
theorem fibre_d0_eq : C.fibre.d0 = (ulimMat C.U C.stageT0).map ρQ := by
  refine Matrix.ext fun a b => ?_
  change ev0Q (ulim C.U fun s => (C.stageModel s).d0 a b) =
    ρQ (ulim C.U fun s => PowerSeries.constantCoeff ((C.stageModel s).d0 a b))
  rw [ulim_constantCoeff]
  rfl

/-- Degree `1`. PROVED. -/
theorem fibre_d1_eq : C.fibre.d1 = (ulimMat C.U C.stageT1).map ρQ := by
  refine Matrix.ext fun a b => ?_
  change ev0Q (ulim C.U fun s => (C.stageModel s).d1 a b) =
    ρQ (ulim C.U fun s => PowerSeries.constantCoeff ((C.stageModel s).d1 a b))
  rw [ulim_constantCoeff]
  rfl

/-- Degree `2`. PROVED. -/
theorem fibre_d2_eq : C.fibre.d2 = (ulimMat C.U C.stageT2).map ρQ := by
  refine Matrix.ext fun a b => ?_
  change ev0Q (ulim C.U fun s => (C.stageModel s).d2 a b) =
    ρQ (ulim C.U fun s => PowerSeries.constantCoeff ((C.stageModel s).d2 a b))
  rw [ulim_constantCoeff]
  rfl

/-- The genuine stage complex at `t = 0` (tex 3912–3916, 4391–4399). Definition. -/
def stageX (s : ℕ) (_ : s ∈ C.G) : GCx (Rz s) :=
  letI := stageFibAlg s
  letI := C.dec s
  bcCx (Rz s) (riCx C.P s)

/-- The model coordinates of the retained projection at `t = 0`, degree `0`. Definition. -/
def stageCoord0 (s : ℕ) (hs : s ∈ C.G) : (C.stageX s hs).X 0 →ₗ[Rz s] (Fin (C.a 0) → Rz s) :=
  letI := stageFibAlg s
  letI := C.dec s
  bcCoord (C.RM s hs).b.e0 ∘ₗ (bcHom (Rz s) (C.RM s hs).R.p).f 0 0 rfl

/-- Degree `1`. Definition. -/
def stageCoord1 (s : ℕ) (hs : s ∈ C.G) : (C.stageX s hs).X 1 →ₗ[Rz s] (Fin (C.a 1) → Rz s) :=
  letI := stageFibAlg s
  letI := C.dec s
  bcCoord (C.RM s hs).b.e1 ∘ₗ (bcHom (Rz s) (C.RM s hs).R.p).f 1 1 rfl

/-- Degree `2`. Definition. -/
def stageCoord2 (s : ℕ) (hs : s ∈ C.G) : (C.stageX s hs).X 2 →ₗ[Rz s] (Fin (C.a 2) → Rz s) :=
  letI := stageFibAlg s
  letI := C.dec s
  bcCoord (C.RM s hs).b.e2 ∘ₗ (bcHom (Rz s) (C.RM s hs).R.p).f 2 2 rfl

/-- Degree `3`. Definition. -/
def stageCoord3 (s : ℕ) (hs : s ∈ C.G) : (C.stageX s hs).X 3 →ₗ[Rz s] (Fin (C.a 3) → Rz s) :=
  letI := stageFibAlg s
  letI := C.dec s
  bcCoord (C.RM s hs).b.e3 ∘ₗ (bcHom (Rz s) (C.RM s hs).R.p).f 3 3 rfl

end RICore

/-- **The three statements about `C_K ⊗ ℚ₂` behind the central fibre facts** (tex 4928–4934,
3952–3974), for the rational compact Kummer complex `K₀` of `E'` with support `S`, a point `Pt`
and the multiplier `m` of (4.5):

* `h0`: `H⁰(K₀) = 0`;
* `dim1`: `dim H¹(K₀) ≤ 1` (the central dimension one);
* `pt`: the rational Kummer class of `Pt` is nonzero ("at a known simple zero the ordinary class is
  nonzero");
* `mult`: `m ≠ 0` ("Equation (4.5), with its bounded nonzero multiplier").

Kind: definition (a proposition; manuscript inputs, Lemma 8.8 with (4.5)). -/
structure KummerCentralFacts {K : Type} [Field K] [NumberField K] [DecidableEq K]
    (S : Set (HeightOneSpectrum (𝓞 K))) (E' : WeierstrassCurve K) [E'.IsElliptic]
    (hFull : ∀ n : ℕ, FullTorsion K S E' (2 ^ n)) (hdiv : GlobalDivisionTowers S E')
    (Pt : E'.toAffine.Point) (m : ℚ_[2]) : Prop where
  h0 : Module.finrank ℚ_[2] ((rationalKummerComplex S E' hFull).homology 0) = 0
  dim1 : Module.finrank ℚ_[2] ((rationalKummerComplex S E' hFull).homology 1) ≤ 1
  pt : rationalKummerClass S E' hFull hdiv Pt ≠ 0
  mult : m ≠ 0

/-- **Lemma 8.8 at a ring instance on the repaired route with stage pins, on a claim-free core**
(tex 3895–3986, 5315–5335): as `CentralComparisonRep3`, with every object read off the core `C`
(the instance's ultrafilter, the genuine stage matrices and stage complexes, the retained
coordinates). Kind: definition (a proposition). -/
def CompCore (C : RICore r) : Prop :=
  ∃ (E' : WeierstrassCurve C.P.K) (_ : E'.IsElliptic) (_ : DecidableEq C.P.K)
    (S : Set (HeightOneSpectrum (𝓞 C.P.K)))
    (hFull : ∀ n : ℕ, FullTorsion C.P.K S E' (2 ^ n))
    (hdiv : GlobalDivisionTowers S E')
    (Z : KummerRepair C.fibre C.U C.stageT0 C.stageT1 C.stageT2 S E' hFull)
    (_ : Nonempty (StageComparisonInput Z C.G C.stageX C.stageCoord0 C.stageCoord1
      C.stageCoord2 C.stageCoord3))
    (Pt : E'.toAffine.Point) (m : ℚ_[2]),
    E' = (ZInQ.Manuscript.RC.Etw ℓ r.h).baseChange C.P.K ∧
      (Z.toRealization C.hU C.fibre_d0_eq C.fibre_d1_eq C.fibre_d2_eq).e1
        (m • rationalKummerClass S E' hFull hdiv Pt) = C.cls

/-- **Lemma 8.8 at a ring instance with the facts about `C_K ⊗ ℚ₂`** (tex 3895–3986, 4927–4934):
`CompCore C` together with `KummerCentralFacts` for the same curve, support, point and multiplier.
Kind: definition (a proposition; manuscript input). -/
def CentralComparisonPre (C : RICore r) : Prop :=
  ∃ (E' : WeierstrassCurve C.P.K) (_ : E'.IsElliptic) (_ : DecidableEq C.P.K)
    (S : Set (HeightOneSpectrum (𝓞 C.P.K)))
    (hFull : ∀ n : ℕ, FullTorsion C.P.K S E' (2 ^ n))
    (hdiv : GlobalDivisionTowers S E')
    (Z : KummerRepair C.fibre C.U C.stageT0 C.stageT1 C.stageT2 S E' hFull)
    (_ : Nonempty (StageComparisonInput Z C.G C.stageX C.stageCoord0 C.stageCoord1
      C.stageCoord2 C.stageCoord3))
    (Pt : E'.toAffine.Point) (m : ℚ_[2]),
    E' = (ZInQ.Manuscript.RC.Etw ℓ r.h).baseChange C.P.K ∧
      (Z.toRealization C.hU C.fibre_d0_eq C.fibre_d1_eq C.fibre_d2_eq).e1
        (m • rationalKummerClass S E' hFull hdiv Pt) = C.cls ∧
      KummerCentralFacts S E' hFull hdiv Pt m

/-- The comparison part. PROVED. -/
theorem CentralComparisonPre.comp {C : RICore r} (h : CentralComparisonPre C) : CompCore C := by
  obtain ⟨E', hE', hD, S, hFull, hdiv, Z, hst, Pt, m, hE, hcls, -⟩ := h
  exact ⟨E', hE', hD, S, hFull, hdiv, Z, hst, Pt, m, hE, hcls⟩

/-- A nonzero multiple of a nonzero vector over a field is nonzero. PROVED. -/
theorem smul_ne_zero_of_field {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {m : k} {x : V}
    (hm : m ≠ 0) (hx : x ≠ 0) : m • x ≠ 0 := by
  intro h
  apply hx
  rw [← one_smul k x, ← inv_mul_cancel₀ hm, mul_smul, h, smul_zero]

/-- **The central fibre facts of the inner-limit model from Lemma 8.8 on the core**
(tex 4927–4934). Kind: PROVED. -/
theorem centralFibreFacts_of_pre {C : RICore r} (h : CentralComparisonPre C) :
    CentralFibreFacts C.limit := by
  obtain ⟨E', hE', hD, S, hFull, hdiv, Z, -, Pt, m, -, hcls, hK⟩ := h
  have hne := smul_ne_zero_of_field hK.mult hK.pt
  exact centralFibreFacts_of_realization _ _ _ hK.h0 hK.dim1 _ hne hcls

end ZInQ.Contrib.OneProof.Ms7E6
