import ZInQKernel.Contrib.OneProof.MsEq35.Gap
import ZInQKernel.Contrib.OneProof.MsLemma88.Realization

/-!
# The (3.5) leaf in its stagewise form

Manuscript `diophantine_zq.tex`: (3.5) (tex 2441–2446) at the ring instances of Proposition
`ex:sec7-genus-lower` (tex 2418–2446), through Proposition `ex:limits-uniform-lower-bound`
(tex 4909–5202), the calibration (4.6) (tex 3987–4141), Lemma 9.1 (tex 4391–4451) and
Lemma 8.8 (tex 3895–3986).

The current (3.5) leaves ask that the minimal completed models of the ring instances, and every
switched outer model, be homotopy equivalent to Selmer complexes of genuine Galois data over `𝒪`
(`IsGenuineTwoTermModel`, the field `hgen` of the pinned datum and a conjunct of the outer
family). The manuscript builds no such Galois object: the limit model is the inner limit of
retained stage models whose moving characters are ramified at pairwise distinct moving primes
(`moving_primes_infinite`), and the derivation of (3.5) never reads the clause. The only
comparison of the limit model with a genuine global Galois complex is at `t = 0`, over `ℤ₂`
(Lemma 8.8). Here the leaf is restated in that form.

* `riFibre pkg r` (definition): the central fibre over `ℚ₂` of the inner-limit model of the
  ring instance `r`; `riClass pkg r`: the class of its limit cycle.
* `CentralComparison pkg r` (definition): Lemma 8.8 at `r`: a realization of the central fibre by
  the genuine rational compact Kummer complex `C_K ⊗ ℚ₂` of `E^{(h)}` over `K = ℚ(√k')`, under
  which the class of the limit cycle is a multiple of the rational Kummer class of a point,
  `z₀ = i(L m P)`.
* `Eq35StagewiseInputs pkg` (definition): the central comparison, (4.6) and regularity at the
  package's coordinates, and the outer families pinned to the package with no genuineness clause.
* `Eq35LeafStagewise W` (definition): a ring-instance package with these inputs.
* **`Eq35LeafStagewise.toTarget`** (PROVED): the leaf gives `Eq35Target W`
  (`eq35Target_of_package_noGen`).
* **`eq35StagewiseInputs_of_packageInputs`**, **`…_of_packageInputsCal`** (PROVED): the package
  inputs `PackageInputs`, without `hgen`, and the central comparison give the stagewise inputs.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.MsRetarget

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
  ZInQ.Manuscript.RC.Uniform ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.Wiring Filter
open ZInQ.Manuscript.MsEq35
open ZInQ.Manuscript.RC.Wiring.Eq35Leaf (RingInstance)
open ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Contrib.OneProof.GenuineSelmerB
open ZInQ.Manuscript.RC.CoefModules (FullTorsion)
open ZInQ.Manuscript.RC.CalPoint (GlobalDivisionTowers rationalKummerClass)
open ZInQ.Manuscript.RC53Assist.CentralKummer (rationalKummerComplex)

attribute [local instance] Nat.fact_prime_two

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- `Λ → ℚ₂`, `t ↦ 0`. Kind: definition. -/
abbrev centralQL : LamL →+* ℚ_[2] := (algebraMap ℤ_[2] ℚ_[2]).comp PowerSeries.constantCoeff

/-- The limit model of the ring instance `r` at `t = 0`, over `ℚ₂`. Kind: definition. -/
abbrev riModel0 (pkg : RingInstancePackage W) (r : RingInstance W) :
    FourModel ℚ_[2] (pkg.inst r).data.a :=
  (pkg.inst r).data.limitΛ.map centralQL

theorem riModel0_holds (pkg : RingInstancePackage W) (r : RingInstance W) :
    (riModel0 pkg r).Holds :=
  (pkg.inst r).data.limitΛ_holds.map centralQL

/-- **The central fibre of the inner-limit model of the ring instance `r`** (tex 3922–3950,
4444–4448). Kind: definition. -/
def riFibre (pkg : RingInstancePackage W) (r : RingInstance W) :
    FourCx ℚ_[2] (Fin ((pkg.inst r).data.a 0)) (Fin ((pkg.inst r).data.a 1))
      (Fin ((pkg.inst r).data.a 2)) (Fin ((pkg.inst r).data.a 3)) where
  d0 := (riModel0 pkg r).d0
  d1 := (riModel0 pkg r).d1
  d2 := (riModel0 pkg r).d2
  d10 := (riModel0_holds pkg r).h10
  d21 := (riModel0_holds pkg r).h21

theorem riCycle_mem (pkg : RingInstancePackage W) (r : RingInstance W) :
    (riModel0 pkg r).z ∈ LinearMap.ker (riFibre pkg r).d1.mulVecLin := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  exact (riModel0_holds pkg r).hz

/-- **The class `z₀` of the limit cycle in the central fibre** (tex 3912–3921, 3958–3962). Kind:
definition. -/
def riClass (pkg : RingInstancePackage W) (r : RingInstance W) :
    ZInQ.Contrib.OneProof.GenuineSelmerB.matH1 (riFibre pkg r) :=
  Submodule.Quotient.mk ⟨(riModel0 pkg r).z, riCycle_mem pkg r⟩

/-- **Lemma 8.8 at the ring instance `r`** (tex 3895–3986): the curve `E^{(h)}` over
`K = ℚ(√k')`, a support `S` with full `2`-power torsion and global division towers, a realization
of the central fibre of the inner-limit model by the genuine rational compact Kummer complex
`C_K ⊗ ℚ₂` (the comparison `i : K₀ → R₀`, a quasi-isomorphism, with `Hⁱ(R₀)` the matrix cohomology
of the central fibre), and a point `P` with a scalar `m` such that the class of the limit cycle is
`i(m P)` (`z₀ = i(L m P)`). The only comparison of the limit model with a genuine global Galois
complex. Kind: definition. -/
def CentralComparison (pkg : RingInstancePackage W) (r : RingInstance W) : Prop :=
  ∃ (E' : WeierstrassCurve (pkg.inst r).data.P.K) (_ : E'.IsElliptic)
    (_ : DecidableEq (pkg.inst r).data.P.K)
    (S : Set (HeightOneSpectrum (𝓞 (pkg.inst r).data.P.K)))
    (hFull : ∀ n : ℕ, FullTorsion (pkg.inst r).data.P.K S E' (2 ^ n))
    (hdiv : GlobalDivisionTowers S E')
    (R : ZInQ.Contrib.OneProof.MsLemma88.CentralRealization (riFibre pkg r)
      (rationalKummerComplex S E' hFull))
    (Pt : E'.toAffine.Point) (m : ℚ_[2]),
    E' = (ZInQ.Manuscript.RC.Etw ℓ r.h).baseChange (pkg.inst r).data.P.K ∧
      R.e1 (m • rationalKummerClass S E' hFull hdiv Pt) = riClass pkg r

/-- **The inputs of the stagewise (3.5) leaf over a ring-instance package** (tex 2441–2446,
4909–5202, 3987–4141, 3895–3986). Fields and kinds:

* `central` (manuscript, Lemma 8.8): `CentralComparison pkg r` at every ring instance;
* `h46` (manuscript, (4.6), tex 3987–4047): (4.6) at the package's coordinates, one `C₀`;
* `hreg` (manuscript, Proposition 9.6's regularity, tex 4976–5200): at the package's coordinates;
* `hout` (manuscript, tex 4936–4964): for every `A`, the outer family with the starting models the
  package's and the switch data from the retained stage dualities, with no genuineness clause.

Kind: definition. -/
structure Eq35StagewiseInputs (pkg : RingInstancePackage W) : Prop where
  central : ∀ r, CentralComparison pkg r
  h46 : ∃ C₀ : ℤ, ∀ r, Eq46At W C₀ r (pkg.uprim r)
  hreg : ∀ r : RingInstance W, RegularityInputsILP ℓ r.h r.k (pkg.uprim r)
  hout : ∀ A, OuterPinnedNoGen pkg A

/-- **The stagewise (3.5) leaf**: a ring-instance package (inner limits of retained finite free
models of the genuine stage complexes, the actual stage classes and functionals) with the inputs
`Eq35StagewiseInputs`. Kind: definition. -/
def Eq35LeafStagewise (W : WData ℓ) : Prop :=
  ∃ pkg : RingInstancePackage W, Eq35StagewiseInputs pkg

/-- **The stagewise leaf gives (3.5)** (tex 2441–2446, 4909–5202). Kind: PROVED. -/
theorem Eq35LeafStagewise.toTarget (h : Eq35LeafStagewise W) : Eq35Target W := by
  obtain ⟨pkg, hin⟩ := h
  obtain ⟨C₀, h46⟩ := hin.h46
  exact eq35Target_of_package_noGen pkg C₀ h46 hin.hreg hin.hout

/-- **The package inputs `PackageInputs`, without the genuineness clause, give the stagewise inputs** with
the central comparison (PROVED: `hgen` is dropped; the outer conjunct forgets its genuineness and
size clauses, `OuterPinned.noGen`). -/
theorem eq35StagewiseInputs_of_packageInputs {pkg : RingInstancePackage W}
    (hin : PackageInputs pkg) (hc : ∀ r, CentralComparison pkg r) : Eq35StagewiseInputs pkg :=
  ⟨hc, hin.C₀, hin.hreg, fun A => (hin.hout A).noGen⟩

/-- The same from the inputs with ring-instance calibration models. Kind: PROVED. -/
theorem eq35StagewiseInputs_of_packageInputsCal {pkg : RingInstancePackage W}
    (hin : PackageInputsCal pkg) (hc : ∀ r, CentralComparison pkg r) : Eq35StagewiseInputs pkg :=
  eq35StagewiseInputs_of_packageInputs hin.toInputs hc

/-- The stagewise leaf at every curve: `E_ℓ` elliptic and the leaf. Kind: definition. -/
def Eq35LeafS (ℓ : ℕ) (W : WData ℓ) : Prop :=
  ∃ _ : (Ecurve ℓ).IsElliptic, Eq35LeafStagewise W

/-- `Eq35LeafS` gives (3.5). Kind: PROVED. -/
theorem Eq35LeafS.toTarget {ℓ : ℕ} {W : WData ℓ} (h : Eq35LeafS ℓ W) : Eq35Target W :=
  let ⟨_, h'⟩ := h
  h'.toTarget

end ZInQ.Contrib.OneProof.MsRetarget
