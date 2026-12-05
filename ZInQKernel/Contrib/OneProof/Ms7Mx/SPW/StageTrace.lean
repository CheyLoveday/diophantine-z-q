import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.StageCoef
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.Baer
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPF.Pin

/-!
# The stage trace of the start pin (S2, lane a1-T)

Manuscript `diophantine_zq.tex`: the global trace on the cone of the Weil cup-product pair data,
closed and inducing `H³ ≅ A_s` (tex 3750–3752, 3820–3831, 3980–3981); Nekovář, *Selmer complexes*,
5.3.1.1, 5.4.1, 6.3.1. Counted inputs only: `hPT : PoitouTateH2Tail` (Milne ADT I.4.10(b)) and
`hGD : MilneGlobalDimensionTwo` (Milne ADT I.4.10(c)); no print row.

For a no-chain presentation `N` and Nekovář isotropy data `I` (any; the trace does not depend on
the homotopies):

* `presPrime_mem`, `presPrime_bijective`, `two_mem_S₀` (PROVED): the places of the presentation are
  the places of `S₀(s)`, which contains the places above `2`;
* **`stageTrace N hPT hGD hK hfin s I`** (definition): a linear functional on degree three of
  `Cone(pairD N s I).resE`: the Baer extension (`stageRing_baer`) of the cokernel functional
  `x ↦ Ψ⁻¹(Σ_v lam_v([x_v]))` of the Poitou–Tate tail, descended to the `τ≥2` target;
* **`stageTrace_closed`** (PROVED): it kills coboundaries (`StagePin.htr`);
* **`stageTrace_inducesIsoH3`** (PROVED): it induces `H³ ≅ StageRing s` (`StagePin.hiso`).

The extra binders `hK : IsTotallyComplex C.K` and `hfin : ∀ s, (N.S₀ s).Finite` are the
hypotheses of the counted rows; both hold at the headline's data (imaginary quadratic `K`, finite
support). Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Limits (stageIdeal stageEquiv)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SwitchInputs
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.FibreDuality
open ZInQ.Contrib.OneProof.Ms7E9 ZInQ.Contrib.OneProof.Ms7Mx.SPF
open ZInQ.Contrib.OneProof.Ms7Mx.E6

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q} (N : NoChainPres C D F x Ψ)

omit [(Ecurve ℓ).IsElliptic] in
/-- The places of the presentation lie in `S₀(s)`. PROVED. -/
theorem presPrime_mem (s : ℕ) (w : Places C.K (N.S₀ s) ⊕ (Empty × Bool)) :
    presPrime C.K (N.S₀ s) (N.S₀ s) (placeE N s) w ∈ N.S₀ s := by
  rcases w with v | j
  · exact v.2
  · exact j.1.elim

omit [(Ecurve ℓ).IsElliptic] in
/-- **The places of the presentation are the places of `S₀(s)`.** PROVED. -/
theorem presPrime_bijective (s : ℕ) :
    Function.Bijective (fun w => (⟨presPrime C.K (N.S₀ s) (N.S₀ s) (placeE N s) w,
      presPrime_mem N s w⟩ : Places C.K (N.S₀ s))) := by
  refine ⟨?_, fun v => ⟨Sum.inl v, rfl⟩⟩
  rintro (v | j) (v' | j') h
  · exact congrArg Sum.inl (Subtype.ext (congrArg Subtype.val h))
  · exact j'.1.elim
  · exact j.1.elim
  · exact j.1.elim

omit [(Ecurve ℓ).IsElliptic] in
/-- **`S₀(s)` contains the places above `2`** (they divide `2N`; the level is used by name
only). PROVED. -/
theorem two_mem_S₀ (s : ℕ) (v : HeightOneSpectrum (𝓞 C.K)) (hv : (2 : 𝓞 C.K) ∈ v.asIdeal) :
    v ∈ N.S₀ s := by
  rw [N.hS₀ s]
  refine Or.inl (Or.inl ?_)
  change ((2 * CST.newformLevel (Ecurve ℓ) : ℕ) : 𝓞 C.K) ∈ v.asIdeal
  rw [Nat.cast_mul, Nat.cast_ofNat]
  exact v.asIdeal.mul_mem_right _ hv

/-- The stage ring at `s = 0` is the zero ring. PROVED. -/
theorem stageRing_zero_subsingleton : Subsingleton (StageRing 0) := by
  refine Ideal.Quotient.subsingleton_iff.2 (Ideal.eq_top_of_isUnit_mem _
    (Ideal.subset_span (Set.mem_insert _ _)) ?_)
  rw [pow_zero]
  exact isUnit_one

/-- **The cone trace input of the stage `s`** (definition): the restriction of
`A_s(1) = tateD N s s` to the presentation's places. -/
def stageConeInputN (hPT : PoitouTateH2Tail)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (hK : IsTotallyComplex C.K) (hfin : ∀ s, (N.S₀ s).Finite) (s : ℕ) (hs : 0 < s) :
    ConeTraceInput (resS (StageRing s) (GKS C.K (N.S₀ s)) (presGv C.K (N.S₀ s) (N.S₀ s) (placeE N s))
      (presLoc C.K (N.S₀ s) (N.S₀ s) (placeE N s)) (tateD N s s)) :=
  haveI := N.full s
  haveI := hasTwoPowerRoots_of_fullTwoTorsion C.K (N.S₀ s) ((Ecurve ℓ).baseChange C.K)
  stageConeInput C.K (N.S₀ s) s (hmu N s s) hPT hGD hK (hfin s) (two_mem_S₀ N s) hs
    (presPrime C.K (N.S₀ s) (N.S₀ s) (placeE N s)) (presPrime_mem N s) (presPrime_bijective N s)

/-- The isotropy data of a stage pin (the type of `StagePin.I`). -/
abbrev StageIso (s : ℕ) : Type :=
  TruncIsotropyData (StageRing s) (GKS C.K (N.S₀ s)) (presGv C.K (N.S₀ s) (N.S₀ s) (placeE N s))
    (presLoc C.K (N.S₀ s) (N.S₀ s) (placeE N s)) (betaD N s s) (betaD_smul N s s)
    (betaD_continuous N s s) (presCondD N s) (condsE N s)

/-- The truncated pair data of a stage pin (`pairD N s I` is its `toSelPairData`). -/
abbrev stagePairTrunc (s : ℕ) (I : StageIso N s) :=
  genuinePairDataTrunc (StageRing s) (GKS C.K (N.S₀ s))
    (presGv C.K (N.S₀ s) (N.S₀ s) (placeE N s)) (presLoc C.K (N.S₀ s) (N.S₀ s) (placeE N s))
    (betaD N s s) (betaD_smul N s s) (betaD_continuous N s s) (presCondD N s) (condsE N s) I

/-- The stage trace at `s > 0` (definition). -/
def stageTracePos (hPT : PoitouTateH2Tail)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (hK : IsTotallyComplex C.K) (hfin : ∀ s, (N.S₀ s).Finite) (s : ℕ) (I : StageIso N s)
    (hs : 0 < s) : ↑((coneCx (pairD N s I).resE).X 3) →ₗ[StageRing s] StageRing s :=
  (stagePairTrunc N s I).trT ((stageConeInputN N hPT hGD hK hfin s hs).trace (stageRing_baer s))
    ((stageConeInputN N hPT hGD hK hfin s hs).trace_closed (stageRing_baer s))

theorem stageTracePos_closed (hPT : PoitouTateH2Tail)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (hK : IsTotallyComplex C.K) (hfin : ∀ s, (N.S₀ s).Finite) (s : ℕ) (I : StageIso N s)
    (hs : 0 < s) (y : ↑((coneCx (pairD N s I).resE).X 2)) :
    stageTracePos N hPT hGD hK hfin s I hs (((coneCx (pairD N s I).resE).d 2 3 rfl) y) = 0 :=
  (stagePairTrunc N s I).trT_kills _ _ y

theorem stageTracePos_inducesIsoH3 (hPT : PoitouTateH2Tail)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (hK : IsTotallyComplex C.K) (hfin : ∀ s, (N.S₀ s).Finite) (s : ℕ) (I : StageIso N s)
    (hs : 0 < s) : InducesIsoH3 (stageTracePos N hPT hGD hK hfin s I hs) :=
  inducesIsoH3_trT (stagePairTrunc N s I) _ _
    ((stageConeInputN N hPT hGD hK hfin s hs).trace_inducesIsoH3 (stageRing_baer s))

/-- **The stage trace** (definition): on degree three of the cone of `pairD N s I`, the descent
to `τ≥2` of the Baer extension of the Poitou–Tate cokernel functional (zero at the zero ring
`s = 0`). -/
def stageTrace (hPT : PoitouTateH2Tail)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (hK : IsTotallyComplex C.K) (hfin : ∀ s, (N.S₀ s).Finite) (s : ℕ) (I : StageIso N s) :
    ↑((coneCx (pairD N s I).resE).X 3) →ₗ[StageRing s] StageRing s :=
  if hs : 0 < s then stageTracePos N hPT hGD hK hfin s I hs else 0

/-- **The stage trace is closed** (`StagePin.htr`). PROVED. -/
theorem stageTrace_closed (hPT : PoitouTateH2Tail)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (hK : IsTotallyComplex C.K) (hfin : ∀ s, (N.S₀ s).Finite) (s : ℕ) (I : StageIso N s)
    (y : ↑((coneCx (pairD N s I).resE).X 2)) :
    stageTrace N hPT hGD hK hfin s I (((coneCx (pairD N s I).resE).d 2 3 rfl) y) = 0 := by
  unfold stageTrace
  by_cases hs : 0 < s
  · simp only [hs, ↓reduceDIte]
    exact stageTracePos_closed N hPT hGD hK hfin s I hs y
  · simp only [hs, ↓reduceDIte]
    rfl

/-- **The stage trace induces `H³ ≅ StageRing s`** (`StagePin.hiso`). PROVED. -/
theorem stageTrace_inducesIsoH3 (hPT : PoitouTateH2Tail)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (hK : IsTotallyComplex C.K) (hfin : ∀ s, (N.S₀ s).Finite) (s : ℕ) (I : StageIso N s) :
    InducesIsoH3 (stageTrace N hPT hGD hK hfin s I) := by
  unfold stageTrace
  by_cases hs : 0 < s
  · simp only [hs, ↓reduceDIte]
    exact stageTracePos_inducesIsoH3 N hPT hGD hK hfin s I hs
  · simp only [hs, ↓reduceDIte]
    obtain rfl : s = 0 := by omega
    have := stageRing_zero_subsingleton
    refine ⟨fun z _ _ => ⟨0, (Module.subsingleton (StageRing 0) _).elim _ _⟩,
      ⟨0, map_zero _, Subsingleton.elim _ _⟩⟩

end ZInQ.Contrib.OneProof.Ms7Mx.SPW
