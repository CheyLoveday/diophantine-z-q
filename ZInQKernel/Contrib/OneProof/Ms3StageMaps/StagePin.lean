import ZInQKernel.Contrib.OneProof.Ms3StageMaps.KummerModel
import ZInQKernel.Contrib.OneProof.Ms2CentralFibre.RepairConsumers

/-!
# S2 at base zero: the repaired data from the stage comparisons, with the pin built in

Manuscript `diophantine_zq.tex`, Lemma 8.8 (tex 3895–3986, the comparison `i : K₀ → R₀` at the
fibre `t = 0` of each stage), (5.7c) (tex 5315–5353: "This comparison is retained before the
inner limit. The field `K` and `C_K` are fixed, while the two moving Frobenius matrices and the
comparison maps may vary with `i` … Pass to their limit at every coefficient precision using the
same retained finite diagram"), and Lemma 9.1 (tex 4391–4451).

The repaired route of the central fibre (`Ms2CentralFibre.KummerRepair`) needs a finite free
model `M_K` of `C_K` with a quasi-isomorphism `j`, and stagewise comparison matrices `fₛ` with a
`λₛ`-homotopy inverse modulo `2^s`. Before this file the comparison matrices were data, tied to
the genuine stage composites only by a separate pin (`BaseZeroPin`). Here:

* `M_K` and `j` are those of S1 (`KummerModel.lean`);
* at each retained stage `s`, the comparison matrices `fₛ,ₙ` are **defined** as integral lifts of
  the matrices of the genuine composite
  `M ⊗ ℤ/2^s --j⊗1--> C_K ⊗ ℤ/2^s --ιₛ--> (fibre t = 0 of the stage Selmer cone) --p--> stage model`
  (`compMat`, `liftMat`), so the pin holds by construction (`baseZeroPin_of_stage`); the lift is
  unique modulo `2^s`, and the ultralimit of the comparisons does not depend on it
  (`ulimMat_liftMat_indep`);
* `v₂(λₛ) ≤ B` (`λₛ ∣ 2^B`) gives `lim λₛ ≠ 0` (`ulim_ne_zero_of_dvd`).

What remains is isolated in two structures:
* `StageMapsInput` — the stage comparison `ιₛ : C_K ⊗ ℤ/2^s → (fibre t = 0 of the stage cone)`
  of Lemma 8.8 at each retained stage, a chain map of the repo's Selmer complexes over `ℤ₂/2^s`
  (M: tex 3951–3968, 5315–5335; its construction needs inflation from `G_{K,S}` to the stage
  support, the change of local condition at the moving prime on the repo's continuous cochains,
  and the local `Φ − r` computation — none of which is in the tree on genuine cochains);
* `StageInverseInput` — a `λₛ`-homotopy inverse of the genuine composite modulo `2^s` with
  `λₛ ∣ 2^B` (M: tex 5315–5353; at `t = 0` the stage complex differs from `C_K` by the two singular
  disks at the moving prime, whose determinants `r(r + 1 − a_r)` have valuation at most `c_E`).

* **`baseZeroRepair_of_stage`** (definition): `BaseZeroRepair` from S1 and the two inputs;
* **`baseZeroPin_of_stage`** (definition, pins PROVED): `BaseZeroPin` for it.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3StageMaps

open CategoryTheory Matrix Filter NumberField IsDedekindDomain
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53.ClearingComplex (BlockComplex)
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (GHom.toCC)
open ZInQ.Manuscript.RC.Limits (ulim ulimMat ulimMat_mul ulimMat_const ulimMat_apply)
open ZInQ.Manuscript.RC.BaseZeroLimit (twoAdicStage)
open ZInQ.Manuscript.RC53Assist.CentralKummer (tateKummerSelData)
open ZInQ.Contrib.OneProof.MsHeegnerStages (bcCx bcHom bcBlock blockEquiv Rz stageFibreData
  stageD0)
open scoped PowerSeries.WithPiTopology
open ZInQ.Contrib.OneProof.Ms2CentralFibre (CmpMats KummerRepair BaseZeroRepair BaseZeroPin
  stageFibreSelRetract ulimMat_eq_of_matIn MatIn)

/-! ### Lifting matrices from `ℤ₂/2^s` -/

section Lift

variable {m n : Type}

/-- An integral lift of a matrix over `ℤ₂/2^s` (entrywise). Definition. -/
def liftMat (s : ℕ) (A : Matrix m n (Rz s)) : Matrix m n ℤ_[2] :=
  Matrix.of fun a b => (Ideal.Quotient.mk_surjective (A a b)).choose

/-- The lift reduces to the matrix. PROVED. -/
theorem liftMat_map (s : ℕ) (A : Matrix m n (Rz s)) :
    (liftMat s A).map (Ideal.Quotient.mk (twoAdicStage s)) = A := by
  ext a b
  exact (Ideal.Quotient.mk_surjective (A a b)).choose_spec

/-- **The ultralimit does not depend on the lift**: two sequences of integral matrices with the
same reductions modulo `2^s` at `U`-many stages have the same ultralimit. PROVED. -/
theorem ulimMat_liftMat_indep {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite)
    {M N : ℕ → Matrix m n ℤ_[2]}
    (h : ∀ᶠ s in (U : Filter ℕ), (M s).map (Ideal.Quotient.mk (twoAdicStage s)) =
      (N s).map (Ideal.Quotient.mk (twoAdicStage s))) :
    ulimMat U M = ulimMat U N := by
  refine ulimMat_eq_of_matIn hU (h.mono fun s hs a b => ?_)
  have e := congrFun (congrFun hs a) b
  simp only [Matrix.map_apply] at e
  rw [Matrix.sub_apply]
  exact Ideal.Quotient.eq.mp e

/-- The lift of the matrix of a linear map acts by the map modulo `2^s`. PROVED. -/
theorem liftMat_toMatrix'_mulVec (s : ℕ) [Fintype n] [DecidableEq n]
    (L : (n → Rz s) →ₗ[Rz s] (m → Rz s)) (y : n → Rz s) :
    ((liftMat s (LinearMap.toMatrix' L)).map (Ideal.Quotient.mk (twoAdicStage s))) *ᵥ y = L y := by
  rw [liftMat_map, LinearMap.toMatrix'_mulVec]

end Lift

/-! ### A nonzero ultralimit from a bounded valuation -/

/-- **`v₂(λₛ) ≤ B` at `U`-many stages gives `lim λₛ ≠ 0`** (tex 5340–5342: "A matrix whose
determinant has valuation at most `c_E` cannot acquire a zero determinant in this limit").
PROVED. -/
theorem ulim_ne_zero_of_dvd {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite)
    (lam : ℕ → ℤ_[2]) (B : ℕ) (h : ∀ᶠ s in (U : Filter ℕ), lam s ∣ 2 ^ B) :
    ulim U lam ≠ 0 := by
  classical
  let μ : ℕ → ℤ_[2] := fun s => if hs : lam s ∣ 2 ^ B then hs.choose else 0
  have hprod : ∀ᶠ s in (U : Filter ℕ), lam s * μ s = 2 ^ B := h.mono fun s hs => by
    simp only [μ, hs, dite_true]
    exact hs.choose_spec.symm
  let L : ℕ → Matrix (Fin 1) (Fin 1) ℤ_[2] := fun s => Matrix.of fun _ _ => lam s
  let Mu : ℕ → Matrix (Fin 1) (Fin 1) ℤ_[2] := fun s => Matrix.of fun _ _ => μ s
  have e1 : ulimMat U (fun s => L s * Mu s) =
      ulimMat U (fun _ => (Matrix.of fun _ _ => (2 : ℤ_[2]) ^ B : Matrix (Fin 1) (Fin 1) ℤ_[2])) :=
    ulimMat_eq_of_matIn hU (hprod.mono fun s hs a b => by
      simp [L, Mu, Matrix.mul_apply, hs])
  rw [ulimMat_mul, ulimMat_const] at e1
  have e2 := congrFun (congrFun e1 0) 0
  simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    ulimMat_apply, Matrix.of_apply, L, Mu] at e2
  intro h0
  rw [h0, zero_mul] at e2
  exact pow_ne_zero B two_ne_zero e2.symm

/-! ### Base zero -/

section BaseZero

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.SelmerComplex (Places)
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators GenuineCochainsInjective)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf (GenuineStageSTURS)
open ZInQ.Contrib.OneProof.GenuineSelmerB (centralFibreOf)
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

/-- **The stage comparisons of Lemma 8.8** (M: tex 3951–3968, 5315–5335): at each retained stage
`s ∈ G`, the comparison `ιₛ : C_K ⊗ ℤ₂/2^s → (fibre t = 0 of the stage Selmer cone)`, a chain map
of the repo's Selmer complexes over `ℤ₂/2^s`. Its construction is inflation from `G_{K,S}` to the
stage support, the change of the local condition at the places of the moving prime (Kummer to
full), and the unchanged old conditions (tex 3933–3938, 5315–5324). Definition (the input). -/
structure StageMapsInput (Q : GenuineStageSTURS P h28 hI hInj U hU G HC) (K : Type) [Field K]
    [NumberField K] [(curveOver ℓ K).IsElliptic] (S : Set (HeightOneSpectrum (𝓞 K)))
    (hFull : ∀ n : ℕ, ZInQ.Manuscript.RC.CoefModules.FullTorsion K S (curveOver ℓ K) (2 ^ n)) :
    Type 1 where
  /-- the stage comparison `C_K ⊗ ℤ/2^s → (fibre t = 0 of the stage Selmer cone)` -/
  ι : ∀ s, s ∈ G →
    GHom (bcCx (Rz s) (selCx (tateKummerSelData S (curveOver ℓ K) hFull)))
      (selCx (stageFibreData P s))

variable {Q : GenuineStageSTURS P h28 hI hInj U hU G HC}
  (hP : KummerPerfect S (curveOver ℓ K) hFull)
  (I : StageMapsInput Q K S hFull)

/-- The four index types of a block model. -/
abbrev MA0 (M : BlockComplex ℤ_[2]) := Fin M.m0
abbrev MA1 (M : BlockComplex ℤ_[2]) := Fin M.m0 ⊕ Unit ⊕ Fin M.m1
abbrev MA2 (M : BlockComplex ℤ_[2]) := Fin M.m1 ⊕ Unit ⊕ Fin M.m2
abbrev MA3 (M : BlockComplex ℤ_[2]) := Fin M.m2

/-- The four index types of the finite free model `M_K`. -/
abbrev A0 := MA0 (kummerModel hP)
abbrev A1 := MA1 (kummerModel hP)
abbrev A2 := MA2 (kummerModel hP)
abbrev A3 := MA3 (kummerModel hP)

/-- **The genuine composite** `p ∘ ιₛ ∘ (j ⊗ 1)` on the block model of `M ⊗ ℤ/2^s`, in degree
`n`: `j` of S1, the stage comparison `ιₛ`, and the projection `p` of the package's own stage
retract. Definition. -/
def compAt (M : BlockComplex ℤ_[2])
    (j : GHom M.toGCx (selCx (tateKummerSelData S (curveOver ℓ K) hFull))) (s : ℕ) (hs : s ∈ G)
    (n : ℤ) :
    (bcBlock (algebraMap ℤ_[2] (Rz s)) M).toGCx.X n →ₗ[Rz s]
      (ZInQ.Manuscript.RC.Wiring.shapeBlock Q.pre.m0 Q.pre.m1 Q.pre.m2 0
        (ZInQ.Contrib.OneProof.MsHeegnerStages.CMState.fibre0 (Q.pre.gs s hs).st0).d0
        (ZInQ.Contrib.OneProof.MsHeegnerStages.CMState.fibre0 (Q.pre.gs s hs).st0).d1
        (ZInQ.Contrib.OneProof.MsHeegnerStages.CMState.fibre0 (Q.pre.gs s hs).st0).d2
        (ZInQ.Contrib.OneProof.MsHeegnerStages.CMState.fibre0 (Q.pre.gs s hs).st0).h10
        (ZInQ.Contrib.OneProof.MsHeegnerStages.CMState.fibre0 (Q.pre.gs s hs).st0).h21).toGCx.X n :=
  ((stageFibreSelRetract Q.pre hs).p.f n n rfl).comp (((I.ι s hs).f n n rfl).comp
    (((bcHom (Rz s) j).f n n rfl).comp
      (blockEquiv (Rz s) M n).toLinearMap))

/-- The matrix of the genuine composite in degree `0`. Definition. -/
def compMat0 (M : BlockComplex ℤ_[2])
    (j : GHom M.toGCx (selCx (tateKummerSelData S (curveOver ℓ K) hFull))) (s : ℕ) (hs : s ∈ G) :
    Matrix (Fin Q.pre.m0) (MA0 M) (Rz s) :=
  LinearMap.toMatrix' (compAt I M j s hs 0 : (MA0 M → Rz s) →ₗ[Rz s] (Fin Q.pre.m0 → Rz s))

/-- The matrix of the genuine composite in degree `1`. Definition. -/
def compMat1 (M : BlockComplex ℤ_[2])
    (j : GHom M.toGCx (selCx (tateKummerSelData S (curveOver ℓ K) hFull))) (s : ℕ) (hs : s ∈ G) :
    Matrix (ZInQ.Manuscript.RC.Wiring.cD1 Q.pre.m0 Q.pre.m1 0) (MA1 M) (Rz s) :=
  LinearMap.toMatrix' (compAt I M j s hs 1 :
    (MA1 M → Rz s) →ₗ[Rz s] (ZInQ.Manuscript.RC.Wiring.cD1 Q.pre.m0 Q.pre.m1 0 → Rz s))

/-- The matrix of the genuine composite in degree `2`. Definition. -/
def compMat2 (M : BlockComplex ℤ_[2])
    (j : GHom M.toGCx (selCx (tateKummerSelData S (curveOver ℓ K) hFull))) (s : ℕ) (hs : s ∈ G) :
    Matrix (ZInQ.Manuscript.RC.Wiring.cD2 Q.pre.m1 Q.pre.m2 0) (MA2 M) (Rz s) :=
  LinearMap.toMatrix' (compAt I M j s hs 2 :
    (MA2 M → Rz s) →ₗ[Rz s] (ZInQ.Manuscript.RC.Wiring.cD2 Q.pre.m1 Q.pre.m2 0 → Rz s))

/-- The matrix of the genuine composite in degree `3`. Definition. -/
def compMat3 (M : BlockComplex ℤ_[2])
    (j : GHom M.toGCx (selCx (tateKummerSelData S (curveOver ℓ K) hFull))) (s : ℕ) (hs : s ∈ G) :
    Matrix (Fin Q.pre.m2) (MA3 M) (Rz s) :=
  LinearMap.toMatrix' (compAt I M j s hs 3 : (MA3 M → Rz s) →ₗ[Rz s] (Fin Q.pre.m2 → Rz s))

/-- The comparison at a retained stage: `fₛ` the integral lifts of the matrices of the genuine
composite, and given `g`, `h`, `k`, `λ`. Definition. -/
def cmpWith (s : ℕ) (hs : s ∈ G)
    (g0 : Matrix (A0 hP) (Fin Q.pre.m0) ℤ_[2])
    (g1 : Matrix (A1 hP) (ZInQ.Manuscript.RC.Wiring.cD1 Q.pre.m0 Q.pre.m1 0) ℤ_[2])
    (g2 : Matrix (A2 hP) (ZInQ.Manuscript.RC.Wiring.cD2 Q.pre.m1 Q.pre.m2 0) ℤ_[2])
    (g3 : Matrix (A3 hP) (Fin Q.pre.m2) ℤ_[2])
    (h1 : Matrix (A0 hP) (A1 hP) ℤ_[2]) (h2 : Matrix (A1 hP) (A2 hP) ℤ_[2])
    (h3 : Matrix (A2 hP) (A3 hP) ℤ_[2])
    (k1 : Matrix (Fin Q.pre.m0) (ZInQ.Manuscript.RC.Wiring.cD1 Q.pre.m0 Q.pre.m1 0) ℤ_[2])
    (k2 : Matrix (ZInQ.Manuscript.RC.Wiring.cD1 Q.pre.m0 Q.pre.m1 0)
      (ZInQ.Manuscript.RC.Wiring.cD2 Q.pre.m1 Q.pre.m2 0) ℤ_[2])
    (k3 : Matrix (ZInQ.Manuscript.RC.Wiring.cD2 Q.pre.m1 Q.pre.m2 0) (Fin Q.pre.m2) ℤ_[2])
    (lam : ℤ_[2]) :
    CmpMats (A0 hP) (A1 hP) (A2 hP) (A3 hP) (Fin Q.pre.m0)
      (ZInQ.Manuscript.RC.Wiring.cD1 Q.pre.m0 Q.pre.m1 0)
      (ZInQ.Manuscript.RC.Wiring.cD2 Q.pre.m1 Q.pre.m2 0) (Fin Q.pre.m2) where
  f0 := liftMat s (compMat0 I (kummerModel hP) (kummerModelHom hP) s hs)
  f1 := liftMat s (compMat1 I (kummerModel hP) (kummerModelHom hP) s hs)
  f2 := liftMat s (compMat2 I (kummerModel hP) (kummerModelHom hP) s hs)
  f3 := liftMat s (compMat3 I (kummerModel hP) (kummerModelHom hP) s hs)
  g0 := g0
  g1 := g1
  g2 := g2
  g3 := g3
  h1 := h1
  h2 := h2
  h3 := h3
  k1 := k1
  k2 := k2
  k3 := k3
  lam := lam

/-- **The `λₛ`-homotopy inverse of the genuine composite modulo `2^s`** (M: tex 5315–5353): at
`U`-many retained stages, matrices `g, h, k` and a scalar `λₛ` with `λₛ ∣ 2^B` such that, with
`fₛ` the matrices of the genuine composite, the identities of a comparison hold modulo `2^s`
against the `t = 0` stage matrices of the package. At `t = 0` the stage complex differs from
`C_K` by the singular disks `[ℤ₂² --Φ − r--> ℤ₂²]` at the two places over the moving prime, so
the inverse exists only up to `λₛ` (tex 5318–5334). Definition (the input). -/
structure StageInverseInput where
  g0 : ∀ s, s ∈ G → Matrix (A0 hP) (Fin Q.pre.m0) ℤ_[2]
  g1 : ∀ s, s ∈ G → Matrix (A1 hP) (ZInQ.Manuscript.RC.Wiring.cD1 Q.pre.m0 Q.pre.m1 0) ℤ_[2]
  g2 : ∀ s, s ∈ G → Matrix (A2 hP) (ZInQ.Manuscript.RC.Wiring.cD2 Q.pre.m1 Q.pre.m2 0) ℤ_[2]
  g3 : ∀ s, s ∈ G → Matrix (A3 hP) (Fin Q.pre.m2) ℤ_[2]
  h1 : ∀ s, s ∈ G → Matrix (A0 hP) (A1 hP) ℤ_[2]
  h2 : ∀ s, s ∈ G → Matrix (A1 hP) (A2 hP) ℤ_[2]
  h3 : ∀ s, s ∈ G → Matrix (A2 hP) (A3 hP) ℤ_[2]
  k1 : ∀ s, s ∈ G → Matrix (Fin Q.pre.m0) (ZInQ.Manuscript.RC.Wiring.cD1 Q.pre.m0 Q.pre.m1 0) ℤ_[2]
  k2 : ∀ s, s ∈ G → Matrix (ZInQ.Manuscript.RC.Wiring.cD1 Q.pre.m0 Q.pre.m1 0)
    (ZInQ.Manuscript.RC.Wiring.cD2 Q.pre.m1 Q.pre.m2 0) ℤ_[2]
  k3 : ∀ s, s ∈ G → Matrix (ZInQ.Manuscript.RC.Wiring.cD2 Q.pre.m1 Q.pre.m2 0) (Fin Q.pre.m2) ℤ_[2]
  lam : ∀ s, s ∈ G → ℤ_[2]
  /-- the bound `v₂(λₛ) ≤ B` -/
  B : ℕ
  hlam : ∀ᶠ s in (U : Filter ℕ), ∀ hs : s ∈ G, lam s hs ∣ 2 ^ B
  /-- the identities modulo `2^s` -/
  holds : ∀ᶠ s in (U : Filter ℕ), ∀ hs : s ∈ G,
    (cmpWith hP I s hs (g0 s hs) (g1 s hs) (g2 s hs) (g3 s hs) (h1 s hs) (h2 s hs) (h3 s hs)
      (k1 s hs) (k2 s hs) (k3 s hs) (lam s hs)).Holds
      (kummerModel hP).d0 (kummerModel hP).d1 (kummerModel hP).d2 (stageD0 Q.pre.mats s)
      ((Q.pre.mats s).d1.map PowerSeries.constantCoeff)
      ((Q.pre.mats s).d2.map PowerSeries.constantCoeff) (twoAdicStage s)

variable {hP I} (J : StageInverseInput hP I)

open Classical in
/-- The comparison at every stage: at a retained stage `cmpWith`; outside the retained set `G`
(a `U`-null set, `Q.hG`) no comparison is formed and the entries are zero, which no ultralimit
sees. Definition. -/
def cmpSeq (s : ℕ) : CmpMats (A0 hP) (A1 hP) (A2 hP) (A3 hP) (Fin Q.pre.m0)
    (ZInQ.Manuscript.RC.Wiring.cD1 Q.pre.m0 Q.pre.m1 0)
    (ZInQ.Manuscript.RC.Wiring.cD2 Q.pre.m1 Q.pre.m2 0) (Fin Q.pre.m2) :=
  if hs : s ∈ G then
    cmpWith hP I s hs (J.g0 s hs) (J.g1 s hs) (J.g2 s hs) (J.g3 s hs) (J.h1 s hs) (J.h2 s hs)
      (J.h3 s hs) (J.k1 s hs) (J.k2 s hs) (J.k3 s hs) (J.lam s hs)
  else ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

theorem cmpSeq_of_mem {s : ℕ} (hs : s ∈ G) :
    cmpSeq J s = cmpWith hP I s hs (J.g0 s hs) (J.g1 s hs) (J.g2 s hs) (J.g3 s hs) (J.h1 s hs)
      (J.h2 s hs) (J.h3 s hs) (J.k1 s hs) (J.k2 s hs) (J.k3 s hs) (J.lam s hs) := by
  simp only [cmpSeq, hs, dite_true]

/-- **The repaired data at base zero from S1 and the stage inputs** (tex 3951–3968, 5315–5353):
`M = M_K`, `j` of S1, the quasi-isomorphism of S1, the comparisons whose maps are the genuine
stage composites, their identities modulo `2^s`, and `lim λₛ ≠ 0` from `λₛ ∣ 2^B`.
Definition. -/
def baseZeroRepair_of_stage (hE : (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic) [CharZero K] :
    BaseZeroRepair Q hE K S hFull where
  M := kummerModel hP
  j := kummerModelHom hP
  qis := kummerModelHom_quasiIso hP
  cmp := cmpSeq J
  holds := (J.holds.and Q.hG).mono fun s ⟨h, hs⟩ => by
    rw [cmpSeq_of_mem J hs]
    exact h hs
  lam_ne := by
    refine ulim_ne_zero_of_dvd hU (fun s => (cmpSeq J s).lam) J.B ((J.hlam.and Q.hG).mono ?_)
    rintro s ⟨h, hs⟩
    rw [cmpSeq_of_mem J hs]
    exact h hs

/-- The pin in degree `0` for any repaired data whose comparison maps are the lifts of the
genuine composites. PROVED. -/
theorem pin0_of (hE : (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic) [CharZero K]
    (Z : BaseZeroRepair Q hE K S hFull)
    (hf : ∀ s (hs : s ∈ G), (Z.cmp s).f0 = liftMat s (compMat0 I Z.M Z.j s hs)) :
    ∀ᶠ s in (U : Filter ℕ), ∀ hs : s ∈ G,
      ∀ y : (bcBlock (algebraMap ℤ_[2] (Rz s)) Z.M).toGCx.X 0,
        (stageFibreSelRetract Q.pre hs).p.f 0 0 rfl ((I.ι s hs).f 0 0 rfl
          ((bcHom (Rz s) Z.j).f 0 0 rfl (blockEquiv (Rz s) Z.M 0 y))) =
          ((Z.cmp s).f0.map (Ideal.Quotient.mk (twoAdicStage s))) *ᵥ y :=
  Filter.Eventually.of_forall fun s hs y => by
    rw [hf s hs]
    exact (liftMat_toMatrix'_mulVec (n := MA0 Z.M) (m := Fin Q.pre.m0) s
      (compAt I Z.M Z.j s hs 0) y).symm

/-- The pin in degree `1` for any repaired data whose comparison maps are the lifts of the
genuine composites. PROVED. -/
theorem pin1_of (hE : (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic) [CharZero K]
    (Z : BaseZeroRepair Q hE K S hFull)
    (hf : ∀ s (hs : s ∈ G), (Z.cmp s).f1 = liftMat s (compMat1 I Z.M Z.j s hs)) :
    ∀ᶠ s in (U : Filter ℕ), ∀ hs : s ∈ G,
      ∀ y : (bcBlock (algebraMap ℤ_[2] (Rz s)) Z.M).toGCx.X 1,
        (stageFibreSelRetract Q.pre hs).p.f 1 1 rfl ((I.ι s hs).f 1 1 rfl
          ((bcHom (Rz s) Z.j).f 1 1 rfl (blockEquiv (Rz s) Z.M 1 y))) =
          ((Z.cmp s).f1.map (Ideal.Quotient.mk (twoAdicStage s))) *ᵥ y :=
  Filter.Eventually.of_forall fun s hs y => by
    rw [hf s hs]
    exact (liftMat_toMatrix'_mulVec (n := MA1 Z.M)
      (m := ZInQ.Manuscript.RC.Wiring.cD1 Q.pre.m0 Q.pre.m1 0) s
      (compAt I Z.M Z.j s hs 1) y).symm

/-- The pin in degree `2` for any repaired data whose comparison maps are the lifts of the
genuine composites. PROVED. -/
theorem pin2_of (hE : (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic) [CharZero K]
    (Z : BaseZeroRepair Q hE K S hFull)
    (hf : ∀ s (hs : s ∈ G), (Z.cmp s).f2 = liftMat s (compMat2 I Z.M Z.j s hs)) :
    ∀ᶠ s in (U : Filter ℕ), ∀ hs : s ∈ G,
      ∀ y : (bcBlock (algebraMap ℤ_[2] (Rz s)) Z.M).toGCx.X 2,
        (stageFibreSelRetract Q.pre hs).p.f 2 2 rfl ((I.ι s hs).f 2 2 rfl
          ((bcHom (Rz s) Z.j).f 2 2 rfl (blockEquiv (Rz s) Z.M 2 y))) =
          ((Z.cmp s).f2.map (Ideal.Quotient.mk (twoAdicStage s))) *ᵥ y :=
  Filter.Eventually.of_forall fun s hs y => by
    rw [hf s hs]
    exact (liftMat_toMatrix'_mulVec (n := MA2 Z.M)
      (m := ZInQ.Manuscript.RC.Wiring.cD2 Q.pre.m1 Q.pre.m2 0) s
      (compAt I Z.M Z.j s hs 2) y).symm

/-- The pin in degree `3` for any repaired data whose comparison maps are the lifts of the
genuine composites. PROVED. -/
theorem pin3_of (hE : (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic) [CharZero K]
    (Z : BaseZeroRepair Q hE K S hFull)
    (hf : ∀ s (hs : s ∈ G), (Z.cmp s).f3 = liftMat s (compMat3 I Z.M Z.j s hs)) :
    ∀ᶠ s in (U : Filter ℕ), ∀ hs : s ∈ G,
      ∀ y : (bcBlock (algebraMap ℤ_[2] (Rz s)) Z.M).toGCx.X 3,
        (stageFibreSelRetract Q.pre hs).p.f 3 3 rfl ((I.ι s hs).f 3 3 rfl
          ((bcHom (Rz s) Z.j).f 3 3 rfl (blockEquiv (Rz s) Z.M 3 y))) =
          ((Z.cmp s).f3.map (Ideal.Quotient.mk (twoAdicStage s))) *ᵥ y :=
  Filter.Eventually.of_forall fun s hs y => by
    rw [hf s hs]
    exact (liftMat_toMatrix'_mulVec (n := MA3 Z.M) (m := Fin Q.pre.m2) s
      (compAt I Z.M Z.j s hs 3) y).symm

/-- **The pin holds by construction** (tex 3951–3968, 5315–5335): the comparison maps of
`baseZeroRepair_of_stage` are the genuine stage composites `p ∘ ιₛ ∘ (j ⊗ 1)` in each degree.
Definition (the four pins PROVED). -/
def baseZeroPin_of_stage (hE : (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic) [CharZero K] :
    BaseZeroPin Q hE K S hFull (baseZeroRepair_of_stage J hE) where
  ι := I.ι
  pin0 := pin0_of (I := I) (hE := hE) (hf := fun s hs => by
    rw [show (baseZeroRepair_of_stage J hE).cmp s = cmpSeq J s from rfl, cmpSeq_of_mem J hs]
    rfl)
  pin1 := pin1_of (I := I) (hE := hE) (hf := fun s hs => by
    rw [show (baseZeroRepair_of_stage J hE).cmp s = cmpSeq J s from rfl, cmpSeq_of_mem J hs]
    rfl)
  pin2 := pin2_of (I := I) (hE := hE) (hf := fun s hs => by
    rw [show (baseZeroRepair_of_stage J hE).cmp s = cmpSeq J s from rfl, cmpSeq_of_mem J hs]
    rfl)
  pin3 := pin3_of (I := I) (hE := hE) (hf := fun s hs => by
    rw [show (baseZeroRepair_of_stage J hE).cmp s = cmpSeq J s from rfl, cmpSeq_of_mem J hs]
    rfl)

end BaseZero

end ZInQ.Contrib.OneProof.Ms3StageMaps
