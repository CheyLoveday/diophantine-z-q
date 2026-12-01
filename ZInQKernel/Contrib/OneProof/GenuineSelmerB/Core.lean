import ZInQKernel.Contrib.OneProof.GenuineSelmerB.Integral
import ZInQKernel.Contrib.OneProof.RC.Wiring.CommonCoordinate14Leaf
import ZInQKernel.Contrib.OneProof.RC.Wiring.CalPointKummerClass
import ZInQKernel.Contrib.OneProof.BaseZeroLeaf.FaithfulCore

/-!
# The base-zero core on the address-0 limit chain

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-base-zero` (tex 4330–4376). The base-zero core
is restated on the genuine inner-limit data of the address `x = 0`: the matrix chain `c` of the
staged presentation at the coefficient stages, its ultralimit `limitChain c U` over `Λ`
(tex 4444–4448), and the primitive coordinate of the limit (`chainV … 0`, the coordinate
`u_{prim,0}` of tex 4153, 4185–4193). Compared with the earlier editions of the core:

* **`uprim` is the limit coordinate at `x = 0`**: there is no free `uprim`; `hprim` says that
  `u_{prim,0}` is the `t`-expansion of the coordinate of `limitChain c U` at step `0`.
* **`Dm`, `zm` are the step-0 data `d⁰, d¹, d², zP0` of the limit chain**, a four-term complex
  over `A = Λ_(t)` (`baseCx`). No square two-term model is assumed.
* **The pairing block is gone**: the functional is the row `w := lP0` of the same limit chain.
* **`central` is Lemma 8.8 restated on the genuine rational Kummer complex**
  `K₀ = C_K ⊗ ℚ₂` (`compactKummerComplex`): `H^i(K₀) ≃ H^i(R₀)` for the central fibre `R₀` of the
  step-0 model, with the dimensions `(0,1,1,0)` of `H^i(K₀)` (tex 3952–3974, 4350–4352); it gives
  the central rank equations `CentralRanks` (`centralRanks_of_kummer`).
* **`κ := ι ∘ kummerClass`**: the Kummer comparison of the retained boundary (4.5) is the genuine
  rational Kummer class of `E(K)` followed by an injective `ℚ₂`-linear map `ι` out of `H¹(K₀)`
  (`hkappa`, `hiota`), so `κ = 0` is no longer admissible unless every rational Kummer class
  vanishes.

Results:

* `BaseZeroCoreChain` (the restated core), `baseCx`, `centralCycle`;
* `BaseZeroCoreChain.chainV_zero_eq` (PROVED): the limit coordinate is the Knudsen–Mumford
  coordinate of `[zP0] ⊗ [lP0]` on the four-term model over `Λ_(t)`, read in `Frac Λ`;
* **`BaseZeroCoreChain.exists_regular`** (PROVED, tex 4353–4369): `u_{prim,0}` is the
  `t`-expansion of some `a ∈ Λ_(t)` whose central value is a multiple `L μ(P)` of a Kummer image;
* **`BaseZeroCoreChain.uPrim_zero_of_torsion`** (PROVED, tex 4345–4369): at a torsion point
  `u_{prim,0}(0) = 0`;
* **`BaseZeroCoreChain.nonempty_text`**, `baseZeroLeafInputsText_of_chain` (PROVED): the restated
  core implies the current core `BaseZeroCoreText`, and the restated leaf implies
  `BaseZeroLeafInputsText`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.GenuineSelmerB

open Matrix Filter NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Uniform
  ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.BaseZeroLimit ZInQ.Manuscript.RC.BaseZeroAssembly
  ZInQ.Manuscript.RC.BaseZeroLeaf ZInQ.Manuscript.RC.CalPoint ZInQ.Contrib.CloudB3RC53.Torsion
  ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Limits (stageIdeal)
open ZInQ.Manuscript.RC.CoefModules (FullTorsion)
open ZInQ.Manuscript.RC53Assist.CentralKummer (rationalKummerComplex)

/-! ### The step-0 model over `Λ_(t)` -/

section Model

variable {m0 m1 m2 : ℕ}

/-- `Λ → Λ_(t)`. -/
abbrev toT : Lambda →+* LambdaT := algebraMap Lambda LambdaT

/-- The step-0 identities of the limit chain, exactly over `Λ` (tex 4444–4448). PROVED. -/
theorem limit_step0 (c : ℕ → ChainMat LamI m0 m1 m2) {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ cofinite) (f : FrobSeq LamI) (n : ℕ)
    (hs : ∀ᶠ s in (U : Filter ℕ), (c s).Holds (stageIdeal s) f n) :
    (limitChain c U).d1 * (limitChain c U).d0 = 0 ∧ (limitChain c U).d2 * (limitChain c U).d1 = 0 ∧
      (limitChain c U).d1 *ᵥ (limitChain c U).zP0 = 0 ∧
        (limitChain c U).lP0 ᵥ* (limitChain c U).d1 = 0 := by
  have H := limit_holds c hU f n hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Matrix.ext fun a b => Ideal.mem_bot.mp (H.h10 a b)
  · exact Matrix.ext fun a b => Ideal.mem_bot.mp (H.h21 a b)
  · funext a; exact Ideal.mem_bot.mp (H.hzP0 a)
  · funext a; exact Ideal.mem_bot.mp (H.hlP0 a)

/-- **The four-term model of `C_∅` at the base over `A = Λ_(t)`** (tex 4341–4344): the step-0
matrices `d⁰, d¹, d²` of the limit chain. Definition. -/
def baseCx (c : ℕ → ChainMat LamI m0 m1 m2) {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ cofinite) (f : FrobSeq LamI) (n : ℕ)
    (hs : ∀ᶠ s in (U : Filter ℕ), (c s).Holds (stageIdeal s) f n) :
    FourCx LambdaT (Fin m0) (cD1 m0 m1 0) (cD2 m1 m2 0) (Fin m2) where
  d0 := (limitChain c U).d0.map toT
  d1 := (limitChain c U).d1.map toT
  d2 := (limitChain c U).d2.map toT
  d10 := by rw [← Matrix.map_mul, (limit_step0 c hU f n hs).1, Matrix.map_zero _ (map_zero _)]
  d21 := by rw [← Matrix.map_mul, (limit_step0 c hU f n hs).2.1, Matrix.map_zero _ (map_zero _)]

/-- The retained primitive class over `Λ_(t)` (tex 4153). Definition. -/
def baseZ (c : ℕ → ChainMat LamI m0 m1 m2) (U : Ultrafilter ℕ) : cD1 m0 m1 0 → LambdaT :=
  fun a => toT ((limitChain c U).zP0 a)

/-- The retained primitive functional over `Λ_(t)`: the row `w := lP0` (tex 4153, 4171–4172).
Definition. -/
def baseW (c : ℕ → ChainMat LamI m0 m1 m2) (U : Ultrafilter ℕ) : cD2 m1 m2 0 → LambdaT :=
  fun a => toT ((limitChain c U).lP0 a)

theorem baseZ_cycle (c : ℕ → ChainMat LamI m0 m1 m2) {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ cofinite) (f : FrobSeq LamI) (n : ℕ)
    (hs : ∀ᶠ s in (U : Filter ℕ), (c s).Holds (stageIdeal s) f n) :
    (baseCx c hU f n hs).d1 *ᵥ baseZ c U = 0 := by
  funext a
  change ((limitChain c U).d1.map toT *ᵥ (toT ∘ (limitChain c U).zP0)) a = 0
  rw [← RingHom.map_mulVec, (limit_step0 c hU f n hs).2.2.1, Pi.zero_apply, map_zero]

theorem baseW_closed (c : ℕ → ChainMat LamI m0 m1 m2) {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ cofinite) (f : FrobSeq LamI) (n : ℕ)
    (hs : ∀ᶠ s in (U : Filter ℕ), (c s).Holds (stageIdeal s) f n) :
    baseW c U ᵥ* (baseCx c hU f n hs).d1 = 0 := by
  funext a
  change ((toT ∘ (limitChain c U).lP0) ᵥ* (limitChain c U).d1.map toT) a = 0
  rw [← RingHom.map_vecMul, (limit_step0 c hU f n hs).2.2.2, Pi.zero_apply, map_zero]

/-- The rank of the degree-one term of the base model. -/
abbrev baseRank (m0 m1 : ℕ) : ℕ := Fintype.card (cD1 m0 m1 0)

/-- **The central cycle `z̄ = ρ(zP0)`** in `ℚ₂^N` (tex 4345–4348). Definition. -/
def centralCycle (c : ℕ → ChainMat LamI m0 m1 m2) (U : Ultrafilter ℕ) :
    Fin (baseRank m0 m1) → ℚ_[2] :=
  fun a => rhoT (baseZ c U ((Fintype.equivFin (cD1 m0 m1 0)).symm a))

end Model

/-! ### The restated core -/

/-- The ordinary rational Kummer complex `K₀ = C_K ⊗ ℚ₂` of `E_ℓ` over `K`
(`rationalKummerComplex`, built on `compactKummerComplex`; tex 3952–3962, 4007–4018). -/
abbrev kummerK0 {ℓ : ℕ} (hE : (Ecurve ℓ).IsElliptic) (K : Type) [Field K] [NumberField K]
    (S : Set (HeightOneSpectrum (𝓞 K)))
    (hFull : ∀ n : ℕ, FullTorsion K S (curveOver ℓ K) (2 ^ n)) :
    CochainComplex (ModuleCat.{0} ℚ_[2]) ℤ :=
  haveI := isElliptic_curveOver hE K
  rationalKummerComplex S (curveOver ℓ K) hFull

/-- The rational Kummer cohomology `H¹(K₀)` of `E_ℓ` over `K` (tex 3952–3962). -/
abbrev kummerH1Q {ℓ : ℕ} (hE : (Ecurve ℓ).IsElliptic) (K : Type) [Field K] [NumberField K]
    (S : Set (HeightOneSpectrum (𝓞 K)))
    (hFull : ∀ n : ℕ, FullTorsion K S (curveOver ℓ K) (2 ^ n)) : Type :=
  ↑((kummerK0 hE K S hFull).homology 1)

/-- `H¹(K₀)` is a `ℚ₂`-vector space. -/
instance {ℓ : ℕ} (hE : (Ecurve ℓ).IsElliptic) (K : Type) [Field K] [NumberField K]
    (S : Set (HeightOneSpectrum (𝓞 K)))
    (hFull : ∀ n : ℕ, FullTorsion K S (curveOver ℓ K) (2 ^ n)) :
    AddCommGroup (kummerH1Q hE K S hFull) := by
  unfold kummerH1Q; infer_instance

instance {ℓ : ℕ} (hE : (Ecurve ℓ).IsElliptic) (K : Type) [Field K] [NumberField K]
    (S : Set (HeightOneSpectrum (𝓞 K)))
    (hFull : ∀ n : ℕ, FullTorsion K S (curveOver ℓ K) (2 ^ n)) :
    Module ℚ_[2] (kummerH1Q hE K S hFull) := by
  unfold kummerH1Q; infer_instance

/-- **The genuine rational Kummer class** `E(K) → H¹(K₀)` (`rationalKummerClass`; tex 3952–3962,
3895–3986). Definition. -/
def ratKummer {ℓ : ℕ} (hE : (Ecurve ℓ).IsElliptic) (K : Type) [Field K] [NumberField K]
    [DecidableEq K] (S : Set (HeightOneSpectrum (𝓞 K)))
    (hFull : ∀ n : ℕ, FullTorsion K S (curveOver ℓ K) (2 ^ n))
    (hdiv : GlobalDivisionTowers S (curveOver ℓ K)) :
    (curveOver ℓ K).toAffine.Point →+ kummerH1Q hE K S hFull :=
  haveI := isElliptic_curveOver hE K
  rationalKummerClass S (curveOver ℓ K) hFull hdiv

/-- **The base-zero core on the address-0 limit chain** (tex 4330–4376), at the actual point
`P ∈ E(K)`. Fields:

* `m0`, `m1`, `m2`, `c`, `U`, `hU`, `f`, `n`, `hs`: the matrix chain of the address `x = 0` at the
  coefficient stages, with its identities at `U`-many stages (tex 4142–4194, 4385–4451); for the
  genuine staged chains these are `StageChainsS.mats`, the family's ultrafilter, the leaf's
  Frobenius data and `StageChainsS.mats_hs`;
* `hprim`: `u_{prim,0}` is the `t`-expansion of the limit coordinate at step `0`
  (`GenuineStageSTUS.hprim` at `x = 0`; tex 4153, 4185–4193);
* `S`, `hFull`, `hdiv`: the support of the ordinary compact Kummer complex `C_K` and its
  hypotheses (tex 4005–4018);
* `central`: the comparison of the central fibre of the step-0 model with `K₀ = C_K ⊗ ℚ₂`
  (manuscript leaf: Lemma 8.8, map `i`, with full Selmer corank one; tex 3952–3974, 4350–4352);
* `iota`, `hiota`: the degree-one map `ι : H¹(K₀) → ℚ₂^N` of the central comparison, injective
  (tex 3952–3966);
* `limit`, `hkappa`: the retained boundary (4.5) at the base for the central cycle `z̄ = ρ(zP0)`,
  with Kummer comparison `κ = ι ∘ kummerClass` (tex 3912–3921, 3952–3968). -/
structure BaseZeroCoreChain {ℓ : ℕ} (D : RCData ℓ) (Fam : Family)
    (hE : (Ecurve ℓ).IsElliptic) (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (P : (curveOver ℓ K).toAffine.Point) : Type 1 where
  /-- the degree-zero rank of the model of `C_∅` -/
  m0 : ℕ
  /-- the degree-one rank besides the class -/
  m1 : ℕ
  /-- the degree-three rank -/
  m2 : ℕ
  /-- the matrix chain of the address `x = 0` at the coefficient stages -/
  c : ℕ → ChainMat LamI m0 m1 m2
  /-- the fixed ultrafilter -/
  U : Ultrafilter ℕ
  /-- it is nonprincipal -/
  hU : (U : Filter ℕ) ≤ cofinite
  /-- the Frobenius data of the chain -/
  f : FrobSeq LamI
  /-- the length of the chain -/
  n : ℕ
  /-- the identities at `U`-many stages -/
  hs : ∀ᶠ s in (U : Filter ℕ), (c s).Holds (stageIdeal s) f n
  /-- `u_{prim,0}` is the `t`-expansion of the limit coordinate at step `0` -/
  hprim : IsTExpansion ((fracChain c U).chainV (fracChain_holds c hU f n hs) 0) (D.uPrim Fam 0)
  /-- the support of the Kummer complex -/
  S : Set (HeightOneSpectrum (𝓞 K))
  /-- full `2`-power torsion over `K_S` -/
  hFull : ∀ n : ℕ, FullTorsion K S (curveOver ℓ K) (2 ^ n)
  /-- global division towers in `E(K_S)` -/
  hdiv : GlobalDivisionTowers S (curveOver ℓ K)
  /-- the central comparison with `K₀ = C_K ⊗ ℚ₂` (Lemma 8.8, map `i`, and full Selmer corank
  one): central dimensions `(0,1,1,0)` of the central fibre of the step-0 model -/
  central : CentralKummerDims (fourMap rhoT (baseCx c hU f n hs)) (kummerK0 hE K S hFull)
  /-- the degree-one central comparison `ι : H¹(K₀) → ℚ₂^N` -/
  iota : kummerH1Q hE K S hFull →ₗ[ℚ_[2]] (Fin (baseRank m0 m1) → ℚ_[2])
  /-- it is injective -/
  hiota : Function.Injective iota
  /-- the retained boundary (4.5) at the base for `z̄ = ρ(zP0)` -/
  limit : InnerLimit45Base P (baseRank m0 m1) (centralCycle c U)
  /-- its Kummer comparison is `ι ∘ kummerClass` -/
  hkappa : ∀ Q, limit.kappa Q = iota (ratKummer hE K S hFull hdiv Q)


/-! ### The limit coordinate is the four-term coordinate -/

section Coordinate

variable {m0 m1 m2 : ℕ}

/-- `Λ_(t) → Frac Λ`. -/
abbrev ιF : LambdaT →+* FractionRing Lambda := algebraMap LambdaT (FractionRing Lambda)

/-- **The limit coordinate at step `0` is the Knudsen–Mumford coordinate of `[zP0] ⊗ [lP0]` on
the four-term model over `Λ_(t)`**, read in `Frac Λ` (tex 3877–3892, 4153, 4185–4193). PROVED. -/
theorem chainV_zero_eq (c : ℕ → ChainMat LamI m0 m1 m2) {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ cofinite) (f : FrobSeq LamI) (n : ℕ)
    (hs : ∀ᶠ s in (U : Filter ℕ), (c s).Holds (stageIdeal s) f n) :
    (fracChain c U).chainV (fracChain_holds c hU f n hs) 0 =
      kmCoord (fourMap ιF (baseCx c hU f n hs)) (fun a => ιF (baseZ c U a))
        (fun a => ιF (baseW c U a)) (fourMap_cycle ιF (baseCx c hU f n hs) (baseZ_cycle c hU f n hs))
        (fourMap_closed ιF (baseCx c hU f n hs) (baseW_closed c hU f n hs))
        (ClearingComplex.σBlock m0 (m1 + 4 * 0) m2) := by
  set H := fracChain_holds c hU f n hs
  have hcx : ((fracChain c U).blockAt H 0 (Nat.zero_le n)).toFour =
      fourMap ιF (baseCx c hU f n hs) := by
    refine fourCx_eq_of ?_ ?_ ?_ <;>
      exact Matrix.ext fun a b => (algebraMap_lambdaT_lambda _).symm
  have hz : (fracChain c U).zP 0 = fun a : cD1 m0 m1 0 => ιF (baseZ c U a) :=
    funext fun a => (algebraMap_lambdaT_lambda _).symm
  have hl : (fracChain c U).lP 0 = fun a : cD2 m1 m2 0 => ιF (baseW c U a) :=
    funext fun a => (algebraMap_lambdaT_lambda _).symm
  have key := kmCoord_congr ((fracChain c U).blockAt H 0 (Nat.zero_le n)).toFour
    ((fracChain c U).blockAt_cycle H 0 (Nat.zero_le n))
    (hz ▸ (fracChain c U).blockAt_cycle H 0 (Nat.zero_le n))
    ((fracChain c U).blockAt_closed H 0 (Nat.zero_le n))
    (hl ▸ (fracChain c U).blockAt_closed H 0 (Nat.zero_le n)) hz hl
    (ClearingComplex.σBlock m0 (m1 + 4 * 0) m2)
  exact key.trans (kmCoord_cx_congr hcx _ _ _ _ _)

end Coordinate

/-! ### Consequences of the restated core -/

namespace BaseZeroCoreChain

variable {ℓ : ℕ} {D : RCData ℓ} {Fam : Family} {hE : (Ecurve ℓ).IsElliptic} {K : Type} [Field K]
  [NumberField K] [DecidableEq K] {P : (curveOver ℓ K).toAffine.Point}
  (M : BaseZeroCoreChain D Fam hE K P)

include M

/-- **The Kummer comparison vanishes exactly on the points with zero rational Kummer class**
(PROVED; `ι` is injective). In particular `κ = 0` is not admissible unless every rational Kummer
class of `E(K)` vanishes. -/
theorem kappa_eq_zero_iff (Q : (curveOver ℓ K).toAffine.Point) :
    M.limit.kappa Q = 0 ↔ ratKummer hE K M.S M.hFull M.hdiv Q = 0 := by
  rw [M.hkappa Q]
  constructor
  · intro h
    exact M.hiota (h.trans (map_zero M.iota).symm)
  · intro h
    rw [h, map_zero]

/-- **Regularity at `(t)`** (tex 4353–4369): `u_{prim,0}` is the `t`-expansion of some
`a ∈ Λ_(t)`, and the central value `ρ(a)` is `L · μ(P)` for a nonzero integer `L` and an additive
map `μ : E(K) → ℚ₂` (a functional of the Kummer comparison of the retained boundary). PROVED. -/
theorem exists_regular :
    ∃ a : LambdaT, IsTExpansion (ιF a) (D.uPrim Fam 0) ∧
      ∃ (μ : (curveOver ℓ K).toAffine.Point →+ ℚ_[2]) (L : ℤ), L ≠ 0 ∧
        rhoT a = (L : ℚ_[2]) * μ P := by
  classical
  obtain ⟨a, ha, φ, -, hφ⟩ := fourTerm_baseZero_core (F := FractionRing Lambda) rhoT
    rhoT_maximalIdeal rhoT_surjective (baseCx M.c M.hU M.f M.n M.hs) (centralRanks_of_kummer M.central)
    (baseZ_cycle M.c M.hU M.f M.n M.hs) (baseW_closed M.c M.hU M.f M.n M.hs)
    (ClearingComplex.σBlock M.m0 (M.m1 + 4 * 0) M.m2)
  refine ⟨a, ?_, ?_⟩
  · have h := M.hprim
    rw [chainV_zero_eq M.c M.hU M.f M.n M.hs, ha] at h
    exact h
  · obtain ⟨κ, L, hL, hz⟩ := nonempty_innerLimit45Base_iff.mp ⟨M.limit⟩
    set e := Fintype.equivFin (cD1 M.m0 M.m1 0)
    set ψ : (Fin (baseRank M.m0 M.m1) → ℚ_[2]) →ₗ[ℚ_[2]] ℚ_[2] :=
      φ.comp (LinearMap.funLeft ℚ_[2] ℚ_[2] e)
    have hcc : (fun i => rhoT (baseZ M.c M.U i)) = (centralCycle M.c M.U) ∘ e := by
      funext i
      simp [centralCycle, e]
    refine ⟨ψ.toAddMonoidHom.comp κ, L, hL, ?_⟩
    rw [hφ, hcc]
    change ψ (centralCycle M.c M.U) = _
    rw [hz, map_smul]
    simp [smul_eq_mul]

/-- **Lemma `ex:arith-base-zero` from the restated core** (tex 4345–4369): at a torsion point,
`u_{prim,0}` is the `t`-expansion of some `a ∈ Λ_(t)` with `ρ(a) = 0`. PROVED. -/
theorem uPrim_zero_of_torsion (hP : IsOfFinAddOrder P) :
    ∃ a : LambdaT, IsTExpansion (ιF a) (D.uPrim Fam 0) ∧ rhoT a = 0 := by
  obtain ⟨a, ha, μ, L, -, hρ⟩ := M.exists_regular
  refine ⟨a, ha, ?_⟩
  rw [hρ, ZInQ.Manuscript.RC.Central.kummer_eq_zero_of_isOfFinAddOrder μ hP, mul_zero]

/-- **The current core from the restated one** (PROVED), under the lemma's hypothesis
`SelmerCorankOneOverK ℓ D.kfin`: a `BaseZeroCoreText` at `P` with the one-dimensional model
`[A --0--> A]`, retained cycle `a`, functional `1` and generic coordinate `a`, where `a ∈ Λ_(t)`
is the regular limit coordinate of `exists_regular`. -/
theorem nonempty_text (hSel : SelmerCorankOneOverK ℓ D.kfin) :
    Nonempty (BaseZeroCoreText D Fam P) := by
  classical
  obtain ⟨a, ha, μ, L, hL, hρ⟩ := M.exists_regular
  let κ1 : (curveOver ℓ K).toAffine.Point →+ (Fin (0 + 1) → ℚ_[2]) :=
    AddMonoidHom.mk' (fun Q _ => μ Q) fun Q Q' => by funext i; simp
  have hlim : Nonempty (InnerLimit45Base P (0 + 1) (fun _ => rhoT a)) :=
    nonempty_innerLimit45Base_iff.mpr ⟨κ1, L, hL, by
      funext i
      simp [κ1, hρ]⟩
  exact ⟨{
    m := 0
    Dm := 0
    central := (centralSelmerComparison_of_selmer hSel).some
    z := fun _ => a
    hz := by simp
    CU := BaseZeroLam.exCU
    C' := BaseZeroLam.exCU
    C := BaseZeroLam.exCU
    e1 := BaseZeroLam.exE 1
    e2 := BaseZeroLam.exE 2
    hd := BaseZeroLam.exHd
    pd1 := BaseZeroLam.exPd 1 2
    pd2 := BaseZeroLam.exPd 2 1
    ε := 1
    hL1 := BaseZeroLam.exHL1
    ψ := CategoryTheory.CategoryStruct.id BaseZeroLam.exCU
    cz := (1 : LambdaT)
    hcz := BaseZeroLam.exCz
    uprim := ιF a
    hu := by
      rw [BaseZeroLam.exRow]
      unfold Central.IsClassFunctionalCoord
      ext i k
      obtain rfl : i = k := Subsingleton.elim i k
      simp [vecMulVec_apply, adjugate_fin_one]
    limit := hlim.some
    hprimId := ha }⟩

end BaseZeroCoreChain

/-! ### The restated leaf -/

/-- **The base-zero leaf model on the address-0 limit chain** (tex 4330–4376): the conductor-one
Heegner data in the form `HeegnerDataSqrt` and a restated core at the Heegner point. -/
structure BaseZeroLeafModelChain {ℓ : ℕ} (D : RCData ℓ) (Fam : Family) : Type 1 where
  /-- `E_ℓ` is elliptic -/
  hE : (Ecurve ℓ).IsElliptic
  /-- the field `K = ℚ(√k)` -/
  K : Type
  [fieldK : Field K]
  [nfK : NumberField K]
  [decK : DecidableEq K]
  /-- the conductor-one Heegner point -/
  P : (curveOver ℓ K).toAffine.Point
  /-- its Heegner data -/
  heegner : HeegnerDataSqrt (Ecurve ℓ) hE (D.kfin : ℚ) K P
  /-- the restated core at `P` -/
  core : BaseZeroCoreChain D Fam hE K P

attribute [instance] BaseZeroLeafModelChain.fieldK BaseZeroLeafModelChain.nfK
  BaseZeroLeafModelChain.decK

/-- **The base-zero leaf inputs on the address-0 limit chain**, quantified as
`BaseZeroLeafInputsText`. -/
def BaseZeroLeafInputsChain {ℓ : ℕ} (D : RCData ℓ) : Prop :=
  SelmerCorankOneOverK ℓ D.kfin → AnalyticRank (Etw ℓ D.kfin) 0 →
    ∀ Co Ce : ℤ, ∀ F : Family, D.FinalFamilyAt Co Ce F → Nonempty (BaseZeroLeafModelChain D F)

/-- **The restated leaf implies the current leaf** `BaseZeroLeafInputsText` (PROVED). -/
theorem baseZeroLeafInputsText_of_chain {ℓ : ℕ} {D : RCData ℓ} (h : BaseZeroLeafInputsChain D) :
    BaseZeroLeafInputsText D := fun hSel hk Co Ce F hF => by
  obtain ⟨M⟩ := h hSel hk Co Ce F hF
  obtain ⟨T⟩ := M.core.nonempty_text hSel
  exact ⟨⟨M.hE, M.K, M.P, M.heegner, T⟩⟩

/-- **`BaseZeroLeafInputsSqrt` from the restated leaf** (PROVED). -/
theorem baseZeroLeafInputsSqrt_of_chain {ℓ : ℕ} {D : RCData ℓ} (h : BaseZeroLeafInputsChain D) :
    BaseZeroLeafInputsSqrt D :=
  baseZeroLeafInputsSqrt_of_text (baseZeroLeafInputsText_of_chain h)

end ZInQ.Contrib.OneProof.GenuineSelmerB
