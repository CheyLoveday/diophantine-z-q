import ZInQKernel.Contrib.OneProof.Ms3StageMaps.StagePin

/-!
# The pin of the matrices `T₀–T₂` to the stage composites, for any central fibre

Manuscript `diophantine_zq.tex`, Lemma 8.8 (tex 3895–3986) and (5.7c) (tex 5251–5353): "This
comparison is retained before the inner limit … Pass to their limit at every coefficient precision
using the same retained finite diagram."

In the (3.5) inputs (`CentralComparisonRep`, field `central`) and in the clearing inputs
(`W8aStageRest`, fields `T0, T1, T2, rep, hC0–hC2`) the stage matrices `T₀–T₂` of the repaired
central fibre were pinned only by their ultralimit (`hC0–hC2`). Here they are pinned at every
retained stage to a genuine stage model, and the comparison maps to the genuine stage composites:

* `StageModel s β₀ β₁ β₂ β₃` (definition, data): a Selmer complex over `ℤ₂/2^s` (the fibre `t = 0`
  of a stage Selmer cone), a retract of it onto a finite complex, and coordinates of that complex
  in the bases `β₀ … β₃`;
* `StageModel.TPinned F T₀ T₁ T₂` (definition): the differentials of the retained model are the
  reductions of `T₀, T₁, T₂` modulo `2^s`;
* `StagePinnedRepair C U T₀ T₁ T₂ S W hFull` (definition, data): S1 (`KummerPerfect`), the
  retained stages `G` (`U`-many), stage models with the `T`-pin, the stage comparisons `ιₛ`, and a
  `λₛ`-homotopy inverse of the genuine composites modulo `2^s` with `λₛ ∣ 2^B`;
* **`StagePinnedRepair.toRepair`** (definition): the repaired data `KummerRepair`, with `M = M_K`,
  `j` of S1 and comparison maps the lifts of the genuine composites;
* **`StagePinnedRepair.pin0 … pin3`** (PROVED): the comparison maps are the genuine composites
  `e ∘ p ∘ ιₛ ∘ (j ⊗ 1)`;
* **`CentralComparisonPinned`** (definition) and **`CentralComparisonPinned.toRep`** (PROVED):
  Lemma 8.8 at a ring instance with pinned stage matrices gives `CentralComparisonRep`;
* **`clearingCentral_of_pinned`** (PROVED): the clearing central field from pinned data.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3StageMaps

open CategoryTheory Matrix Filter NumberField IsDedekindDomain
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53.ClearingComplex (BlockComplex)
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (GHom.toCC)
open ZInQ.Manuscript.RC.Limits (ulim ulimMat GRetract)
open ZInQ.Manuscript.RC.BaseZeroLimit (twoAdicStage)
open ZInQ.Manuscript.RC53Assist.CentralKummer (tateKummerSelData)
open ZInQ.Contrib.OneProof.MsHeegnerStages (bcCx bcHom bcBlock blockEquiv Rz)
open ZInQ.Contrib.OneProof.Ms2CentralFibre (CmpMats KummerRepair ρQ)
open ZInQ.Contrib.CloudB3RC53.Torsion (FourCx)

/-- **A retained stage model at precision `s`** (tex 3912–3919, 4391–4437): the Selmer data of
the fibre `t = 0` of a stage Selmer cone over `ℤ₂/2^s`, a retract of its cone onto a finite
complex `Y`, and coordinates of `Y` in degrees `0 … 3`. Definition (data). -/
structure StageModel (s : ℕ) (β0 β1 β2 β3 : Type) where
  /-- the Selmer data of the stage fibre -/
  X : SelData (Rz s)
  /-- the retained finite complex -/
  Y : GCx (Rz s)
  /-- the retract of the stage cone onto it -/
  R : GRetract (selCx X) Y
  e0 : Y.X 0 ≃ₗ[Rz s] (β0 → Rz s)
  e1 : Y.X 1 ≃ₗ[Rz s] (β1 → Rz s)
  e2 : Y.X 2 ≃ₗ[Rz s] (β2 → Rz s)
  e3 : Y.X 3 ≃ₗ[Rz s] (β3 → Rz s)

variable {β0 β1 β2 β3 : Type} [Fintype β0] [Fintype β1] [Fintype β2] [Fintype β3]
  [DecidableEq β0] [DecidableEq β1] [DecidableEq β2] [DecidableEq β3]

/-- **The `T`-pin**: the differentials of the retained stage model are the reductions modulo
`2^s` of `T₀, T₁, T₂`. Definition. -/
structure StageModel.TPinned {s : ℕ} (F : StageModel s β0 β1 β2 β3) (T0 : Matrix β1 β0 ℤ_[2])
    (T1 : Matrix β2 β1 ℤ_[2]) (T2 : Matrix β3 β2 ℤ_[2]) : Prop where
  d0 : ∀ y, F.e1 (F.Y.d 0 1 rfl y) = (T0.map (Ideal.Quotient.mk (twoAdicStage s))) *ᵥ F.e0 y
  d1 : ∀ y, F.e2 (F.Y.d 1 2 rfl y) = (T1.map (Ideal.Quotient.mk (twoAdicStage s))) *ᵥ F.e1 y
  d2 : ∀ y, F.e3 (F.Y.d 2 3 rfl y) = (T2.map (Ideal.Quotient.mk (twoAdicStage s))) *ᵥ F.e2 y

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  {W : WeierstrassCurve K} [W.IsElliptic]
  {hFull : ∀ n : ℕ, ZInQ.Manuscript.RC.CoefModules.FullTorsion K S W (2 ^ n)}

/-- The genuine composite `e ∘ p ∘ ιₛ ∘ (j ⊗ 1)` in coordinates, degree `0`. Definition. -/
def stComp0 {s : ℕ} (F : StageModel s β0 β1 β2 β3) (M : BlockComplex ℤ_[2])
    (j : GHom M.toGCx (selCx (tateKummerSelData S W hFull)))
    (ι : GHom (bcCx (Rz s) (selCx (tateKummerSelData S W hFull))) (selCx F.X)) :
    (MA0 M → Rz s) →ₗ[Rz s] (β0 → Rz s) :=
  F.e0.toLinearMap.comp ((F.R.p.f 0 0 rfl).comp ((ι.f 0 0 rfl).comp
    (((bcHom (Rz s) j).f 0 0 rfl).comp (blockEquiv (Rz s) M 0).toLinearMap)))

/-- Degree `1`. Definition. -/
def stComp1 {s : ℕ} (F : StageModel s β0 β1 β2 β3) (M : BlockComplex ℤ_[2])
    (j : GHom M.toGCx (selCx (tateKummerSelData S W hFull)))
    (ι : GHom (bcCx (Rz s) (selCx (tateKummerSelData S W hFull))) (selCx F.X)) :
    (MA1 M → Rz s) →ₗ[Rz s] (β1 → Rz s) :=
  F.e1.toLinearMap.comp ((F.R.p.f 1 1 rfl).comp ((ι.f 1 1 rfl).comp
    (((bcHom (Rz s) j).f 1 1 rfl).comp (blockEquiv (Rz s) M 1).toLinearMap)))

/-- Degree `2`. Definition. -/
def stComp2 {s : ℕ} (F : StageModel s β0 β1 β2 β3) (M : BlockComplex ℤ_[2])
    (j : GHom M.toGCx (selCx (tateKummerSelData S W hFull)))
    (ι : GHom (bcCx (Rz s) (selCx (tateKummerSelData S W hFull))) (selCx F.X)) :
    (MA2 M → Rz s) →ₗ[Rz s] (β2 → Rz s) :=
  F.e2.toLinearMap.comp ((F.R.p.f 2 2 rfl).comp ((ι.f 2 2 rfl).comp
    (((bcHom (Rz s) j).f 2 2 rfl).comp (blockEquiv (Rz s) M 2).toLinearMap)))

/-- Degree `3`. Definition. -/
def stComp3 {s : ℕ} (F : StageModel s β0 β1 β2 β3) (M : BlockComplex ℤ_[2])
    (j : GHom M.toGCx (selCx (tateKummerSelData S W hFull)))
    (ι : GHom (bcCx (Rz s) (selCx (tateKummerSelData S W hFull))) (selCx F.X)) :
    (MA3 M → Rz s) →ₗ[Rz s] (β3 → Rz s) :=
  F.e3.toLinearMap.comp ((F.R.p.f 3 3 rfl).comp ((ι.f 3 3 rfl).comp
    (((bcHom (Rz s) j).f 3 3 rfl).comp (blockEquiv (Rz s) M 3).toLinearMap)))

/-- **Stage-pinned repaired data** (tex 3951–3968, 5315–5353, 4391–4451): S1, the retained
stages, stage models whose differentials are the `T`'s modulo `2^s` (the `T`-pin), the stage
comparisons `ιₛ` (the input of Lemma 8.8 at the stage: inflation to the stage support and the
change of local condition at the moving prime, M: tex 3933–3938, 5315–5324), and a `λₛ`-homotopy
inverse modulo `2^s` of the genuine composites with `λₛ ∣ 2^B` (M: tex 5315–5353). The comparison
maps are not data: they are the lifts of the genuine composites. Definition (data). -/
structure StagePinnedRepair (U : Ultrafilter ℕ) (T0 : ℕ → Matrix β1 β0 ℤ_[2])
    (T1 : ℕ → Matrix β2 β1 ℤ_[2]) (T2 : ℕ → Matrix β3 β2 ℤ_[2])
    (S : Set (HeightOneSpectrum (𝓞 K))) (W : WeierstrassCurve K) [W.IsElliptic]
    (hFull : ∀ n : ℕ, ZInQ.Manuscript.RC.CoefModules.FullTorsion K S W (2 ^ n)) : Type 1 where
  /-- S1: the inputs of the finite free model of `C_K` -/
  hP : KummerPerfect S W hFull
  /-- the retained stages -/
  G : Set ℕ
  hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G
  /-- the retained stage models -/
  F : ∀ s, s ∈ G → StageModel s β0 β1 β2 β3
  /-- the `T`-pin -/
  hT : ∀ s (hs : s ∈ G), (F s hs).TPinned (T0 s) (T1 s) (T2 s)
  /-- the stage comparisons `C_K ⊗ ℤ/2^s → (stage fibre)` -/
  ι : ∀ s (hs : s ∈ G), GHom (bcCx (Rz s) (selCx (tateKummerSelData S W hFull))) (selCx (F s hs).X)
  /-- the scaled inverse, the homotopies and the scalar -/
  g0 : ∀ s, s ∈ G → Matrix (MA0 (kummerModel hP)) β0 ℤ_[2]
  g1 : ∀ s, s ∈ G → Matrix (MA1 (kummerModel hP)) β1 ℤ_[2]
  g2 : ∀ s, s ∈ G → Matrix (MA2 (kummerModel hP)) β2 ℤ_[2]
  g3 : ∀ s, s ∈ G → Matrix (MA3 (kummerModel hP)) β3 ℤ_[2]
  h1 : ∀ s, s ∈ G → Matrix (MA0 (kummerModel hP)) (MA1 (kummerModel hP)) ℤ_[2]
  h2 : ∀ s, s ∈ G → Matrix (MA1 (kummerModel hP)) (MA2 (kummerModel hP)) ℤ_[2]
  h3 : ∀ s, s ∈ G → Matrix (MA2 (kummerModel hP)) (MA3 (kummerModel hP)) ℤ_[2]
  k1 : ∀ s, s ∈ G → Matrix β0 β1 ℤ_[2]
  k2 : ∀ s, s ∈ G → Matrix β1 β2 ℤ_[2]
  k3 : ∀ s, s ∈ G → Matrix β2 β3 ℤ_[2]
  lam : ∀ s, s ∈ G → ℤ_[2]
  /-- `v₂(λₛ) ≤ B` -/
  B : ℕ
  hlam : ∀ᶠ s in (U : Filter ℕ), ∀ hs : s ∈ G, lam s hs ∣ 2 ^ B
  /-- the identities modulo `2^s`, with `fₛ` the lifts of the genuine composites -/
  holds : ∀ᶠ s in (U : Filter ℕ), ∀ hs : s ∈ G,
    (⟨liftMat s (LinearMap.toMatrix' (stComp0 (F s hs) (kummerModel hP) (kummerModelHom hP)
        (ι s hs))),
      liftMat s (LinearMap.toMatrix' (stComp1 (F s hs) (kummerModel hP) (kummerModelHom hP)
        (ι s hs))),
      liftMat s (LinearMap.toMatrix' (stComp2 (F s hs) (kummerModel hP) (kummerModelHom hP)
        (ι s hs))),
      liftMat s (LinearMap.toMatrix' (stComp3 (F s hs) (kummerModel hP) (kummerModelHom hP)
        (ι s hs))),
      g0 s hs, g1 s hs, g2 s hs, g3 s hs, h1 s hs, h2 s hs, h3 s hs, k1 s hs, k2 s hs, k3 s hs,
      lam s hs⟩ : CmpMats (MA0 (kummerModel hP)) (MA1 (kummerModel hP)) (MA2 (kummerModel hP))
        (MA3 (kummerModel hP)) β0 β1 β2 β3).Holds
      (kummerModel hP).d0 (kummerModel hP).d1 (kummerModel hP).d2 (T0 s) (T1 s) (T2 s)
      (twoAdicStage s)

namespace StagePinnedRepair

variable {U : Ultrafilter ℕ} {T0 : ℕ → Matrix β1 β0 ℤ_[2]} {T1 : ℕ → Matrix β2 β1 ℤ_[2]}
  {T2 : ℕ → Matrix β3 β2 ℤ_[2]} (Z : StagePinnedRepair U T0 T1 T2 S W hFull)

open Classical in
/-- The comparisons at every stage; outside the retained set (a `U`-null set) the entries are
zero, which no ultralimit sees. Definition. -/
def cmp (s : ℕ) : CmpMats (MA0 (kummerModel Z.hP)) (MA1 (kummerModel Z.hP))
    (MA2 (kummerModel Z.hP)) (MA3 (kummerModel Z.hP)) β0 β1 β2 β3 :=
  if hs : s ∈ Z.G then
    ⟨liftMat s (LinearMap.toMatrix' (stComp0 (Z.F s hs) (kummerModel Z.hP)
        (kummerModelHom Z.hP) (Z.ι s hs))),
      liftMat s (LinearMap.toMatrix' (stComp1 (Z.F s hs) (kummerModel Z.hP)
        (kummerModelHom Z.hP) (Z.ι s hs))),
      liftMat s (LinearMap.toMatrix' (stComp2 (Z.F s hs) (kummerModel Z.hP)
        (kummerModelHom Z.hP) (Z.ι s hs))),
      liftMat s (LinearMap.toMatrix' (stComp3 (Z.F s hs) (kummerModel Z.hP)
        (kummerModelHom Z.hP) (Z.ι s hs))),
      Z.g0 s hs, Z.g1 s hs, Z.g2 s hs, Z.g3 s hs, Z.h1 s hs, Z.h2 s hs, Z.h3 s hs, Z.k1 s hs,
      Z.k2 s hs, Z.k3 s hs, Z.lam s hs⟩
  else ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

theorem cmp_of_mem {s : ℕ} (hs : s ∈ Z.G) :
    Z.cmp s = ⟨liftMat s (LinearMap.toMatrix' (stComp0 (Z.F s hs) (kummerModel Z.hP)
        (kummerModelHom Z.hP) (Z.ι s hs))),
      liftMat s (LinearMap.toMatrix' (stComp1 (Z.F s hs) (kummerModel Z.hP)
        (kummerModelHom Z.hP) (Z.ι s hs))),
      liftMat s (LinearMap.toMatrix' (stComp2 (Z.F s hs) (kummerModel Z.hP)
        (kummerModelHom Z.hP) (Z.ι s hs))),
      liftMat s (LinearMap.toMatrix' (stComp3 (Z.F s hs) (kummerModel Z.hP)
        (kummerModelHom Z.hP) (Z.ι s hs))),
      Z.g0 s hs, Z.g1 s hs, Z.g2 s hs, Z.g3 s hs, Z.h1 s hs, Z.h2 s hs, Z.h3 s hs, Z.k1 s hs,
      Z.k2 s hs, Z.k3 s hs, Z.lam s hs⟩ := by
  simp only [cmp, hs, dite_true]

/-- **The repaired data from stage-pinned data** (tex 3951–3968, 5315–5353). Definition. -/
def toRepair (hU : (U : Filter ℕ) ≤ cofinite) (C : FourCx ℚ_[2] β0 β1 β2 β3) :
    KummerRepair C U T0 T1 T2 S W hFull where
  M := kummerModel Z.hP
  j := kummerModelHom Z.hP
  qis := kummerModelHom_quasiIso Z.hP
  cmp := Z.cmp
  holds := (Z.holds.and Z.hG).mono fun s ⟨h, hs⟩ => by
    rw [Z.cmp_of_mem hs]
    exact h hs
  lam_ne := by
    refine ulim_ne_zero_of_dvd hU (fun s => (Z.cmp s).lam) Z.B ((Z.hlam.and Z.hG).mono ?_)
    rintro s ⟨h, hs⟩
    rw [Z.cmp_of_mem hs]
    exact h hs

/-- **The comparison maps are the genuine stage composites**, degree `0` (tex 3951–3968,
5315–5335): `e ∘ p ∘ ιₛ ∘ (j ⊗ 1) = fₛ` modulo `2^s` at every retained stage. PROVED. -/
theorem pin0 : ∀ᶠ s in (U : Filter ℕ), ∀ hs : s ∈ Z.G,
    ∀ y : MA0 (kummerModel Z.hP) → Rz s,
      stComp0 (Z.F s hs) (kummerModel Z.hP) (kummerModelHom Z.hP) (Z.ι s hs) y =
        ((Z.cmp s).f0.map (Ideal.Quotient.mk (twoAdicStage s))) *ᵥ y :=
  Filter.Eventually.of_forall fun s hs y => by
    rw [Z.cmp_of_mem hs]
    exact (liftMat_toMatrix'_mulVec s _ y).symm

/-- **The comparison maps are the genuine stage composites**, degree `1` (tex 3951–3968,
5315–5335): `e ∘ p ∘ ιₛ ∘ (j ⊗ 1) = fₛ` modulo `2^s` at every retained stage. PROVED. -/
theorem pin1 : ∀ᶠ s in (U : Filter ℕ), ∀ hs : s ∈ Z.G,
    ∀ y : MA1 (kummerModel Z.hP) → Rz s,
      stComp1 (Z.F s hs) (kummerModel Z.hP) (kummerModelHom Z.hP) (Z.ι s hs) y =
        ((Z.cmp s).f1.map (Ideal.Quotient.mk (twoAdicStage s))) *ᵥ y :=
  Filter.Eventually.of_forall fun s hs y => by
    rw [Z.cmp_of_mem hs]
    exact (liftMat_toMatrix'_mulVec s _ y).symm

/-- **The comparison maps are the genuine stage composites**, degree `2` (tex 3951–3968,
5315–5335): `e ∘ p ∘ ιₛ ∘ (j ⊗ 1) = fₛ` modulo `2^s` at every retained stage. PROVED. -/
theorem pin2 : ∀ᶠ s in (U : Filter ℕ), ∀ hs : s ∈ Z.G,
    ∀ y : MA2 (kummerModel Z.hP) → Rz s,
      stComp2 (Z.F s hs) (kummerModel Z.hP) (kummerModelHom Z.hP) (Z.ι s hs) y =
        ((Z.cmp s).f2.map (Ideal.Quotient.mk (twoAdicStage s))) *ᵥ y :=
  Filter.Eventually.of_forall fun s hs y => by
    rw [Z.cmp_of_mem hs]
    exact (liftMat_toMatrix'_mulVec s _ y).symm

/-- **The comparison maps are the genuine stage composites**, degree `3` (tex 3951–3968,
5315–5335): `e ∘ p ∘ ιₛ ∘ (j ⊗ 1) = fₛ` modulo `2^s` at every retained stage. PROVED. -/
theorem pin3 : ∀ᶠ s in (U : Filter ℕ), ∀ hs : s ∈ Z.G,
    ∀ y : MA3 (kummerModel Z.hP) → Rz s,
      stComp3 (Z.F s hs) (kummerModel Z.hP) (kummerModelHom Z.hP) (Z.ι s hs) y =
        ((Z.cmp s).f3.map (Ideal.Quotient.mk (twoAdicStage s))) *ᵥ y :=
  Filter.Eventually.of_forall fun s hs y => by
    rw [Z.cmp_of_mem hs]
    exact (liftMat_toMatrix'_mulVec s _ y).symm

end StagePinnedRepair

/-! ### (3.5): Lemma 8.8 at a ring instance with pinned stage matrices -/

section Eq35

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
  ZInQ.Manuscript.RC.Uniform ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.MsEq35
open ZInQ.Manuscript.RC.Wiring.Eq35Leaf (RingInstance)
open ZInQ.Manuscript.RC.CoefModules (FullTorsion)
open ZInQ.Manuscript.RC.CalPoint (GlobalDivisionTowers rationalKummerClass)
open ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Contrib.OneProof.Ms2CentralFibre (CentralComparisonRep)

attribute [local instance] Nat.fact_prime_two

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W' : WData ℓ}

/-- **Lemma 8.8 at the ring instance `r` with pinned stage matrices** (tex 3895–3986,
5315–5335): as `CentralComparisonRep`, but the stage matrices `Tᵢ` are the differentials of
retained stage models (the `T`-pin) and the comparison maps are the genuine stage composites
(`StagePinnedRepair`), besides `hC0–hC2`. Definition. -/
def CentralComparisonPinned (pkg : RingInstancePackage W') (r : RingInstance W') : Prop :=
  ∃ (E' : WeierstrassCurve (pkg.inst r).data.P.K) (_ : E'.IsElliptic)
    (_ : DecidableEq (pkg.inst r).data.P.K)
    (S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers
      (pkg.inst r).data.P.K)))
    (hFull : ∀ n : ℕ, FullTorsion (pkg.inst r).data.P.K S E' (2 ^ n))
    (hdiv : GlobalDivisionTowers S E') (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ Filter.cofinite)
    (T0 : ℕ → Matrix (Fin ((pkg.inst r).data.a 1)) (Fin ((pkg.inst r).data.a 0)) ℤ_[2])
    (T1 : ℕ → Matrix (Fin ((pkg.inst r).data.a 2)) (Fin ((pkg.inst r).data.a 1)) ℤ_[2])
    (T2 : ℕ → Matrix (Fin ((pkg.inst r).data.a 3)) (Fin ((pkg.inst r).data.a 2)) ℤ_[2])
    (Z : StagePinnedRepair U T0 T1 T2 S E' hFull)
    (hC0 : (riFibre pkg r).d0 = (ulimMat U T0).map ρQ)
    (hC1 : (riFibre pkg r).d1 = (ulimMat U T1).map ρQ)
    (hC2 : (riFibre pkg r).d2 = (ulimMat U T2).map ρQ)
    (Pt : E'.toAffine.Point) (m : ℚ_[2]),
    E' = (ZInQ.Manuscript.RC.Etw ℓ r.h).baseChange (pkg.inst r).data.P.K ∧
      ((Z.toRepair hU (riFibre pkg r)).toRealization hU hC0 hC1 hC2).e1
        (m • rationalKummerClass S E' hFull hdiv Pt) = riClass pkg r

/-- **It gives `CentralComparisonRep`** (the field `central` of the (3.5) inputs). PROVED. -/
theorem CentralComparisonPinned.toRep {pkg : RingInstancePackage W'} {r : RingInstance W'}
    (h : CentralComparisonPinned pkg r) : CentralComparisonRep pkg r := by
  obtain ⟨E', hE', hD, S, hFull, hdiv, U, hU, T0, T1, T2, Z, hC0, hC1, hC2, Pt, m, hE, hcls⟩ := h
  refine ⟨E', hE', hD, S, hFull, hdiv, U, hU, T0, T1, T2, Z.toRepair hU (riFibre pkg r), hC0, hC1,
    hC2, Pt, m, hE, ?_⟩
  convert hcls using 0

end Eq35

/-! ### Clearing: the central field of (5.7c) at `t = 0` with pinned stage matrices -/

section Clearing

open ZInQ.Contrib.OneProof.MsRetarget (oldFibre)
open ZInQ.Contrib.CloudB3RC53.ClearingComplex (FullCore)
open ZInQ.Contrib.OneProof.GenuineSelmerB (kummerK0)
open ZInQ.Manuscript.RC.BaseZeroLeaf (curveOver isElliptic_curveOver)
open ZInQ.Contrib.OneProof.MsLemma88 (CentralRealization)
open ZInQ.Contrib.OneProof.Ms2CentralFibre (clearingCentral_of_repair)

/-- **The clearing central field from pinned stage data** ((5.7c) at `t = 0`, tex 5251–5353):
the fields `T0, T1, T2, rep, hC0–hC2` of the clearing inputs are met by
`rep = Z.toRepair hU (oldFibre core)` with `T`'s pinned to the retained stage models. PROVED. -/
theorem clearingCentral_of_pinned {ℓ : ℕ} (hE : (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic)
    {Qn : Type} [Fintype Qn] [DecidableEq Qn] {b dK hK cE tK : ℕ}
    (core : FullCore Qn b dK hK cE tK) (K : Type) [Field K] [NumberField K]
    (Sk : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)))
    (hFull : ∀ n : ℕ, ZInQ.Manuscript.RC.CoefModules.FullTorsion K Sk (curveOver ℓ K) (2 ^ n))
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ Filter.cofinite)
    (T0 : ℕ → Matrix (Fin core.oldC.m0 ⊕ Unit ⊕ Fin core.oldC.m1) (Fin core.oldC.m0) ℤ_[2])
    (T1 : ℕ → Matrix (Fin core.oldC.m1 ⊕ Unit ⊕ Fin core.oldC.m2)
      (Fin core.oldC.m0 ⊕ Unit ⊕ Fin core.oldC.m1) ℤ_[2])
    (T2 : ℕ → Matrix (Fin core.oldC.m2) (Fin core.oldC.m1 ⊕ Unit ⊕ Fin core.oldC.m2) ℤ_[2])
    (Z : haveI := isElliptic_curveOver hE K
      StagePinnedRepair U T0 T1 T2 Sk (curveOver ℓ K) hFull)
    (hC0 : (oldFibre core).d0 = (ulimMat U T0).map ρQ)
    (hC1 : (oldFibre core).d1 = (ulimMat U T1).map ρQ)
    (hC2 : (oldFibre core).d2 = (ulimMat U T2).map ρQ) :
    Nonempty (CentralRealization (oldFibre core) (kummerK0 hE K Sk hFull)) :=
  haveI := isElliptic_curveOver hE K
  clearingCentral_of_repair hE core K Sk hFull U hU T0 T1 T2 (Z.toRepair hU (oldFibre core))
    hC0 hC1 hC2

end Clearing

end ZInQ.Contrib.OneProof.Ms3StageMaps
