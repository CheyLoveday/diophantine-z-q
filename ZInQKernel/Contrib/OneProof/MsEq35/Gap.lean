import ZInQKernel.Contrib.OneProof.MsEq35.CalibrationPinned

/-!
# The genuineness clause of the pinned (3.5) leaf: an isolated gap

Manuscript `diophantine_zq.tex`: Lemma `ex:limits-inner-limit` (tex 4391–4451), the moving
character (tex 2729–2741), and the proof of Proposition `ex:limits-uniform-lower-bound`
(tex 4927–4940).

**The clause.** The pinned form `Eq35InputsPinned W` contains, through its datum
(`RingInstanceDatum.hgen`) and its outer family, the clause `IsGenuineTwoTermModel M`: the
two-term complex `[𝒪^{n+1} --M--> 𝒪^{n+1}]` is homotopy equivalent to the Selmer complex of
genuine Galois Selmer data over `𝒪` (continuous cochains of some `G_{K,S}` with coefficients in a
topological `𝒪[G_{K,S}]`-module). For the package's models this is `HgenGap pkg`.

**What the manuscript constructs.** The minimal completed model of a ring instance is obtained
from retained finite free models of the genuine stage complexes over the Artin rings
`A_s = Λ/(2^s, t^s)` (Lemma `ex:limits-inner-limit`: retracts with actual homotopies, at finite
stages only), by the entrywise ultralimit of their matrices over `Λ` (tex 4444–4448: "Each finite
tuple of matrix entries then has a compatible limit [...] giving matrices over `Λ`. Every
polynomial identity between the matrices survives"), base change and minimal cancellation. This
is exactly the package's construction (`Package.lean`). The coefficient character of the stage
`s` is ramified at the moving prime `r_s`, and the moving primes are pairwise distinct
(tex 2737–2741: "There is no assertion that one fixed odd prime supports an infinitely ramified
`ℤ₂` character"): `moving_primes_infinite` below records that the supports of the stage complexes
contain the places above infinitely many distinct primes. So the limit model is not the reduction
of any one Galois complex over `𝒪`, and the manuscript does not assert, for the limit model, a
homotopy equivalence with a Galois Selmer complex over `𝒪`. `HgenGap pkg` is therefore NOT
supplied by the manuscript's argument; it is kept as an explicit hypothesis of
`eq35InputsPinned_of_package`.

**The clause is inert for (3.5).** The derivation of (3.5) never uses it:
`eq35Target_of_package_noGen` proves `Eq35Target W` from the package, (4.6) and regularity at the
package's coordinates, and the outer family with the starting models pinned to the package and
WITHOUT any genuineness clause (`OuterPinnedNoGen`). (The same holds for the current leaf: its
proof discards the genuineness conjunct.)

PROVED: `moving_primes_infinite`, `eq35Target_of_package_noGen`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Manuscript.MsEq35

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
  ZInQ.Manuscript.RC.Uniform ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.Wiring Filter
open ZInQ.Manuscript.RC.Wiring.Eq35Leaf (RingInstance mem_lambdaHalf_of_ILP)
open ZInQ.Manuscript.RC.Determinant (OO)
open ZInQ.Contrib.RC53Assist.OuterRealization (RetainedInstanceModel RetainedOuterModels
  RetainedOuterSwitchData IsGenuineTwoTermModel)

attribute [local instance] Nat.fact_prime_two

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **The isolated gap**: the package's minimal completed models are homotopy equivalent to Selmer
complexes of genuine Galois data over `𝒪` (the clause `hgen` of the pinned datum). NOT supplied by
the manuscript (see the module docstring). Kind: definition (a statement, not proved). -/
def HgenGap (pkg : RingInstancePackage W) : Prop :=
  ∀ r, IsGenuineTwoTermModel (pkg.X r).M

/-- **The supports of the stage complexes contain the places above infinitely many distinct moving
primes** (tex 2729–2741): the moving primes `r_s` are pairwise distinct, and the places above
`r_s` lie in the support `S₀ s` of the stage `s`. Kind: PROVED. -/
theorem moving_primes_infinite {r : RingInstance W} (D : InstanceData W r) :
    (Set.range D.P.Ψ.r).Infinite ∧ ∀ s, placesOf D.P.K (D.P.Ψ.r s) ⊆ D.P.S₀ s :=
  ⟨Set.infinite_range_of_injective D.P.Ψ.r_injective,
    fun s => (D.P.Ψ.Sr_r s).trans (D.P.hSr s)⟩

/-- **The outer conjunct at `A` pinned to the package, without genuineness** (tex 4936–4964).
Kind: definition. -/
def OuterPinnedNoGen (pkg : RingInstancePackage W) (A : ℕ) : Prop :=
  ∃ (Pl : Type) (T : RetainedOuterModels OO (FractionRing OO) (CompanionPair W A) Pl),
    (∀ i : CompanionPair W A,
      (⟨T.nOf [], T.model i []⟩ : Σ n, RetainedInstanceModel OO (FractionRing OO) n) =
        ⟨pkg.n i.toRingInstance, pkg.X i.toRingInstance⟩) ∧
    ∀ inst : ℕ → CompanionPair W A,
      RetainedOuterSwitchData (Filter.hyperfilter ℕ) (2 : OO) T inst

/-- The pinned outer conjunct gives the one without genuineness. Kind: PROVED. -/
theorem OuterPinned.noGen {pkg : RingInstancePackage W} {A : ℕ} (h : OuterPinned pkg A) :
    OuterPinnedNoGen pkg A := by
  obtain ⟨Pl, T, -, -, hpin, hsw⟩ := h
  exact ⟨Pl, T, hpin, hsw⟩

/-- **(3.5) from the package without the genuineness clause** (tex 2441–2446, 4909–5202): from
(4.6) and the faithful-pin regularity at the package's coordinates and the outer families pinned
to the package (no genuineness asked), with `C_R(E, A) = C + C₀ + 2A`. The proof is that of the
current leaf (`eq35Target_of_inputsARL`), which never uses genuineness. Kind: PROVED (from the
inputs). -/
theorem eq35Target_of_package_noGen (pkg : RingInstancePackage W) (C₀ : ℤ)
    (h46 : ∀ r, Eq46At W C₀ r (pkg.uprim r))
    (hreg : ∀ r : RingInstance W, RegularityInputsILP ℓ r.h r.k (pkg.uprim r))
    (hout : ∀ A, OuterPinnedNoGen pkg A) : Eq35Target W := by
  intro A
  obtain ⟨Pl, T, hpin, hsw⟩ := hout A
  have hcoord : ∀ i : CompanionPair W A,
      vO ((T.toGenuine (2 : OO) injective_algebraMap_OO).model i []).coordOf =
        vO (iotaO (pkg.uprim i.toRingInstance)) := by
    intro i
    rw [T.toGenuine_coordOf injective_algebraMap_OO i []]
    have hc := congrArg
      (fun p : Σ n, RetainedInstanceModel OO (FractionRing OO) n => p.2.coord) (hpin i)
    simp only at hc
    rw [hc, pkg.iotaO_uprim]
  obtain ⟨C, -, hC⟩ := exLimitsUniformLowerBound vO iotaO valuationOfO_genuine A
    (fun i : CompanionPair W A => pkg.uprim i.toRingInstance)
    (fun inst => ⟨0, (((hsw inst).toGenuine injective_algebraMap_OO).toOuterSwitchData
      injective_algebraMap_OO isPiAdicOn_two_vO 0).toProcess vO _, [],
      Eventually.of_forall fun j => hcoord (inst j)⟩)
    (fun i => (eq35RegularHyp_iff_mem_lambdaHalf _).mpr
      (mem_lambdaHalf_of_ILP (hreg i.toRingInstance)))
  refine ⟨(C : ℤ) + (C₀ + 2 * (A : ℤ)), ?_⟩
  intro h k' hprep hrank hrough hω
  obtain ⟨uh, huh, -, h35⟩ := hC ⟨h, k', hprep, hrank, hrough, hω⟩
  obtain ⟨t, err, ht, herr, hv⟩ := h46 ⟨h, k', hprep, hrank, hrough⟩ uh huh
  obtain ⟨hne, hval⟩ := v2_eq_coe_iff.mp hv
  have hcard : k'.natAbs.primeFactors.card ≤ A := by
    have := card_primeFactors_natAbs k'
    omega
  have h46' : |Padic.valuation (centralSpecialization uh) -
      (2 * W.jrc h k' - 4 * (ZInQ.Manuscript.RC.omega h : ℤ) - sFun ℓ h - sFun ℓ (h * k') -
        ∑ p ∈ k'.natAbs.primeFactors, (t p : ℤ))| ≤ C₀ := by
    rw [hval]
    convert herr using 2
    ring
  have key := h35 (W.jrc h k') (ZInQ.Manuscript.RC.omega h : ℤ) (sFun ℓ h) (sFun ℓ (h * k')) C₀
    k'.natAbs.primeFactors (fun p => (t p : ℤ)) hne
    (fun p _ => ⟨Int.natCast_nonneg _, by exact_mod_cast ht p⟩) hcard h46'
  linarith

end ZInQ.Manuscript.MsEq35
