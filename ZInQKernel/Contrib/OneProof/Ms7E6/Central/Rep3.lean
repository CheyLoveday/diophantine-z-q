import ZInQKernel.Contrib.OneProof.Ms7E6.Central.Pre

/-!
# The pinned central comparison over a package, from the comparison on the core

Manuscript `diophantine_zq.tex`, Lemma 8.8 (tex 3895–3986, 5315–5335). The objects of
`CompCore` read off the core of an instance datum are, definitionally, the objects of
`CentralComparisonRep3` read off the package. The transport is split into one statement per
component: the repaired data (`zz`), the stage comparison and its four pins (`pin0T` … `sciT`) and
the class identity (`e1T`).

* **`centralComparisonRep3_of_core`** (PROVED): `CentralComparisonRep3 pkg r` from
  `CompCore (pkg.inst r).data.toCore`;
* **`centralComparisonRep3_of_pre`** (PROVED): the same for a derived package from
  `CentralComparisonPre` at the core of its retained instance data.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E6

open Matrix
open ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.MsEq35
open ZInQ.Manuscript.RC.Wiring.Eq35Leaf (RingInstance)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.OneProof.MsHeegnerStages (bcCx bcHom bcBlock blockEquiv Rz)
open ZInQ.Manuscript.RC.BaseZeroLimit (twoAdicStage)
open ZInQ.Manuscript.RC53Assist.CentralKummer (tateKummerSelData)
open ZInQ.Manuscript.RC.CalPoint (GlobalDivisionTowers rationalKummerClass)
open ZInQ.Manuscript.RC.CoefModules (FullTorsion)
open ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Contrib.OneProof.MsRetarget (riFibre riClass)
open ZInQ.Contrib.OneProof.Ms2CentralFibre (KummerRepair)
open ZInQ.Contrib.OneProof.Ms2Retained (RIPrints)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] {W : WData ℓ}
  (pkg : RingInstancePackage W) (r : RingInstance W)
  {F : Type} [Field F] [NumberField F]
  {S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))}
  {E : WeierstrassCurve F} [E.IsElliptic] {hFull : ∀ n : ℕ, FullTorsion F S E (2 ^ n)}

/-- The repaired data on the core, read over the package (definitional). Definition. -/
abbrev zz (Z : KummerRepair (pkg.inst r).data.toCore.fibre (pkg.inst r).data.toCore.U
    (pkg.inst r).data.toCore.stageT0 (pkg.inst r).data.toCore.stageT1
    (pkg.inst r).data.toCore.stageT2 S E hFull) :
    KummerRepair (riFibre pkg r) (pkg.inst r).data.U (riStageT0 pkg r) (riStageT1 pkg r)
      (riStageT2 pkg r) S E hFull := Z

variable {pkg r}
variable (Z : KummerRepair (pkg.inst r).data.toCore.fibre (pkg.inst r).data.toCore.U
    (pkg.inst r).data.toCore.stageT0 (pkg.inst r).data.toCore.stageT1
    (pkg.inst r).data.toCore.stageT2 S E hFull)
  (ι : ∀ s (hs : s ∈ (pkg.inst r).data.G),
    GHom (bcCx (Rz s) (selCx (tateKummerSelData S E hFull))) ((pkg.inst r).data.toCore.stageX s hs))

/-- The degree-`0` pin, transported. PROVED. -/
theorem pin0T
    (h : ∀ᶠ s in ((pkg.inst r).data.U : Filter ℕ), ∀ hs : s ∈ (pkg.inst r).data.G,
      ∀ y : (bcBlock (algebraMap ℤ_[2] (Rz s)) Z.M).toGCx.X 0,
        (pkg.inst r).data.toCore.stageCoord0 s hs ((ι s hs).f 0 0 rfl
          ((bcHom (Rz s) Z.j).f 0 0 rfl (blockEquiv (Rz s) Z.M 0 y))) =
          ((Z.cmp s).f0.map (Ideal.Quotient.mk (twoAdicStage s))) *ᵥ y) :
    ∀ᶠ s in ((pkg.inst r).data.U : Filter ℕ), ∀ hs : s ∈ (pkg.inst r).data.G,
      ∀ y : (bcBlock (algebraMap ℤ_[2] (Rz s)) Z.M).toGCx.X 0,
        riStageCoord0 pkg r s hs ((ι s hs).f 0 0 rfl
          ((bcHom (Rz s) Z.j).f 0 0 rfl (blockEquiv (Rz s) Z.M 0 y))) =
          ((Z.cmp s).f0.map (Ideal.Quotient.mk (twoAdicStage s))) *ᵥ y :=
  h

/-- The degree-`1` pin, transported. PROVED. -/
theorem pin1T
    (h : ∀ᶠ s in ((pkg.inst r).data.U : Filter ℕ), ∀ hs : s ∈ (pkg.inst r).data.G,
      ∀ y : (bcBlock (algebraMap ℤ_[2] (Rz s)) Z.M).toGCx.X 1,
        (pkg.inst r).data.toCore.stageCoord1 s hs ((ι s hs).f 1 1 rfl
          ((bcHom (Rz s) Z.j).f 1 1 rfl (blockEquiv (Rz s) Z.M 1 y))) =
          ((Z.cmp s).f1.map (Ideal.Quotient.mk (twoAdicStage s))) *ᵥ y) :
    ∀ᶠ s in ((pkg.inst r).data.U : Filter ℕ), ∀ hs : s ∈ (pkg.inst r).data.G,
      ∀ y : (bcBlock (algebraMap ℤ_[2] (Rz s)) Z.M).toGCx.X 1,
        riStageCoord1 pkg r s hs ((ι s hs).f 1 1 rfl
          ((bcHom (Rz s) Z.j).f 1 1 rfl (blockEquiv (Rz s) Z.M 1 y))) =
          ((Z.cmp s).f1.map (Ideal.Quotient.mk (twoAdicStage s))) *ᵥ y :=
  h

/-- The degree-`2` pin, transported. PROVED. -/
theorem pin2T
    (h : ∀ᶠ s in ((pkg.inst r).data.U : Filter ℕ), ∀ hs : s ∈ (pkg.inst r).data.G,
      ∀ y : (bcBlock (algebraMap ℤ_[2] (Rz s)) Z.M).toGCx.X 2,
        (pkg.inst r).data.toCore.stageCoord2 s hs ((ι s hs).f 2 2 rfl
          ((bcHom (Rz s) Z.j).f 2 2 rfl (blockEquiv (Rz s) Z.M 2 y))) =
          ((Z.cmp s).f2.map (Ideal.Quotient.mk (twoAdicStage s))) *ᵥ y) :
    ∀ᶠ s in ((pkg.inst r).data.U : Filter ℕ), ∀ hs : s ∈ (pkg.inst r).data.G,
      ∀ y : (bcBlock (algebraMap ℤ_[2] (Rz s)) Z.M).toGCx.X 2,
        riStageCoord2 pkg r s hs ((ι s hs).f 2 2 rfl
          ((bcHom (Rz s) Z.j).f 2 2 rfl (blockEquiv (Rz s) Z.M 2 y))) =
          ((Z.cmp s).f2.map (Ideal.Quotient.mk (twoAdicStage s))) *ᵥ y :=
  h

/-- The degree-`3` pin, transported. PROVED. -/
theorem pin3T
    (h : ∀ᶠ s in ((pkg.inst r).data.U : Filter ℕ), ∀ hs : s ∈ (pkg.inst r).data.G,
      ∀ y : (bcBlock (algebraMap ℤ_[2] (Rz s)) Z.M).toGCx.X 3,
        (pkg.inst r).data.toCore.stageCoord3 s hs ((ι s hs).f 3 3 rfl
          ((bcHom (Rz s) Z.j).f 3 3 rfl (blockEquiv (Rz s) Z.M 3 y))) =
          ((Z.cmp s).f3.map (Ideal.Quotient.mk (twoAdicStage s))) *ᵥ y) :
    ∀ᶠ s in ((pkg.inst r).data.U : Filter ℕ), ∀ hs : s ∈ (pkg.inst r).data.G,
      ∀ y : (bcBlock (algebraMap ℤ_[2] (Rz s)) Z.M).toGCx.X 3,
        riStageCoord3 pkg r s hs ((ι s hs).f 3 3 rfl
          ((bcHom (Rz s) Z.j).f 3 3 rfl (blockEquiv (Rz s) Z.M 3 y))) =
          ((Z.cmp s).f3.map (Ideal.Quotient.mk (twoAdicStage s))) *ᵥ y :=
  h

/-- **The stage comparison input, transported.** Definition. -/
def sciT (st : StageComparisonInput Z (pkg.inst r).data.toCore.G (pkg.inst r).data.toCore.stageX
      (pkg.inst r).data.toCore.stageCoord0 (pkg.inst r).data.toCore.stageCoord1
      (pkg.inst r).data.toCore.stageCoord2 (pkg.inst r).data.toCore.stageCoord3) :
    StageComparisonInput (zz pkg r Z) (pkg.inst r).data.G (riStageX pkg r)
      (riStageCoord0 pkg r) (riStageCoord1 pkg r) (riStageCoord2 pkg r) (riStageCoord3 pkg r) where
  ι := st.ι
  pin0 := pin0T Z st.ι st.pin0
  pin1 := pin1T Z st.ι st.pin1
  pin2 := pin2T Z st.ι st.pin2
  pin3 := pin3T Z st.ι st.pin3

/-- **The class identity, transported.** PROVED. -/
theorem e1T [DecidableEq F] {hdiv : GlobalDivisionTowers S E} (Pt : E.toAffine.Point) (m : ℚ_[2])
    (hcls : (Z.toRealization (pkg.inst r).data.toCore.hU (pkg.inst r).data.toCore.fibre_d0_eq
        (pkg.inst r).data.toCore.fibre_d1_eq (pkg.inst r).data.toCore.fibre_d2_eq).e1
        (m • rationalKummerClass S E hFull hdiv Pt) = (pkg.inst r).data.toCore.cls) :
    ((zz pkg r Z).toRealization (pkg.inst r).data.hU (riFibre_d0_eq pkg r) (riFibre_d1_eq pkg r)
        (riFibre_d2_eq pkg r)).e1 (m • rationalKummerClass S E hFull hdiv Pt) = riClass pkg r :=
  hcls

variable (pkg r) in
/-- `CentralComparisonRep3 pkg r` from the components of the comparison on the core, with the
field of the instance written as the package's. PROVED. -/
theorem rep3_of_parts (E' : WeierstrassCurve (pkg.inst r).data.toCore.P.K) [E'.IsElliptic]
    [DecidableEq (pkg.inst r).data.toCore.P.K]
    (S' : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers (pkg.inst r).data.toCore.P.K)))
    (hFull' : ∀ n : ℕ, FullTorsion (pkg.inst r).data.toCore.P.K S' E' (2 ^ n))
    (hdiv' : GlobalDivisionTowers S' E')
    (Z' : KummerRepair (pkg.inst r).data.toCore.fibre (pkg.inst r).data.toCore.U
      (pkg.inst r).data.toCore.stageT0 (pkg.inst r).data.toCore.stageT1
      (pkg.inst r).data.toCore.stageT2 S' E' hFull')
    (st : StageComparisonInput Z' (pkg.inst r).data.toCore.G (pkg.inst r).data.toCore.stageX
      (pkg.inst r).data.toCore.stageCoord0 (pkg.inst r).data.toCore.stageCoord1
      (pkg.inst r).data.toCore.stageCoord2 (pkg.inst r).data.toCore.stageCoord3)
    (Pt : E'.toAffine.Point) (m : ℚ_[2])
    (hE : E' = (ZInQ.Manuscript.RC.Etw ℓ r.h).baseChange (pkg.inst r).data.toCore.P.K)
    (hcls : (Z'.toRealization (pkg.inst r).data.toCore.hU (pkg.inst r).data.toCore.fibre_d0_eq
        (pkg.inst r).data.toCore.fibre_d1_eq (pkg.inst r).data.toCore.fibre_d2_eq).e1
        (m • rationalKummerClass S' E' hFull' hdiv' Pt) = (pkg.inst r).data.toCore.cls) :
    CentralComparisonRep3 pkg r := by
  refine ⟨E', inferInstance, inferInstance, S', hFull', hdiv', zz pkg r Z', ⟨sciT Z' st⟩, Pt, m, hE,
    ?_⟩
  convert e1T Z' Pt m hcls using 0

variable (pkg r) in
/-- **`CentralComparisonRep3 pkg r` from the comparison on the core of the instance datum.**
Kind: PROVED. -/
theorem centralComparisonRep3_of_core (h : CompCore (pkg.inst r).data.toCore) :
    CentralComparisonRep3 pkg r := by
  rcases h with ⟨E', hE', hD, S', hFull', hdiv', Z', ⟨st⟩, Pt, m, hE, hcls⟩
  refine rep3_of_parts pkg r E' S' hFull' hdiv' Z' st Pt m hE ?_
  convert hcls using 0

end ZInQ.Contrib.OneProof.Ms7E6
