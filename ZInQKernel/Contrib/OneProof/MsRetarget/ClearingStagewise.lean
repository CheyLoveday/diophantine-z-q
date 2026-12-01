import ZInQKernel.Contrib.OneProof.MsFamilySelmer.ClearingRetained
import ZInQKernel.Contrib.OneProof.GenuineSelmerW.Clearing
import ZInQKernel.Contrib.OneProof.MsLemma88.Realization

/-!
# The clearing leaf in its stagewise form

Manuscript `diophantine_zq.tex`, Lemma 9.7 and Proposition 9.8 (tex 5208–5645), Lemma 9.1
(tex 4391–4451), Lemma 8.10 (tex 4142–4328), and the reading of §§8–9 in which every Galois
fact is used at finite stages, on a fixed genuine object (the central fibre with `C_K` over
`ℤ₂`, the old places), or as algebra on the limit data.

The current clearing leaf asks, at every final family, for one Galois module over `𝒪[G]` on one
support whose Selmer complex is quasi-isomorphic to the family model (the family clause of
`Identification3`), and its Frobenius datum asks for a `Λ`-adic Galois character. The manuscript
builds neither: its family model is the inner limit of retained stage models whose moving
characters are ramified at moving primes. Here the leaf is restated in that form.

* `FinComparisons core` (definition): the comparisons of `Identification3` at one finite
  coefficient ring `R₀`, a quotient of `Λ`, read on a `FullCore` (the one-stage finite-ring
  comparisons of Lemma 9.7, tex 5394–5463); no family clause.
* `oldFibre core` (definition): the central fibre over `ℚ₂` of the augmented old complex.
* `specLimit`, `specCycle`, `specRow` (definitions): the inner limit of the `x`-specialised stage
  family models, its class and functional, over `Frac 𝒪`.
* **`hrel_of_spec`** (PROVED): the Knudsen–Mumford coordinate of `C ⊗_x Frac 𝒪` at the transported
  limit class and functional, for `C` pinned to the inner limit, is that of the inner limit of the
  `x`-specialised stage models (`cev3_limit`, `signEval_limitCycle`, `signEval_limitRow`). This is
  the stagewise resolution of the "same class" pin (tex 5603–5611, 4148–4152, 4278–4280).
* `ClearingModelS pkg hF dK hK cE tK` (definition): the stagewise clearing data at one family over
  the pinned package: the cancellation core; the new places with two conjugate places above each
  prime of the family, the graph places of the family's moving character; the one-stage
  comparisons; the stage family models with the core's model their inner limit; the local blocks
  the ultralimits of the stage Frobenius blocks; the central comparison with the genuine `C_K`;
  the genuine `v_q`; Lemma 8.10's `ũ_x = ε_x u_{prim,x}` with `ε_x ∈ Λˣ`; and `ũ_x = η_x u_{rel,x}`
  with `u_{rel,x}` the coordinate of the inner limit of the `x`-specialised stage family models.
  The class and functional are the limit ones (definitions, not fields).
* `ClearingLeafS pkg cE` (definition): the leaf.
* **`clearingModel_of_core`** (PROVED): RC0's `ClearingModel` from a cancellation core, a cycle, a
  functional, `η` and the coordinate identification, with no Selmer clause.
* **`ClearingLeafS.toTarget`** (PROVED): the leaf and height-one regularity give `ClearingTarget`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.MsRetarget

open CategoryTheory Matrix NumberField IsDedekindDomain Filter
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.ClearingComplex
open ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (selCx)
open ZInQ.Manuscript.RC.SelmerComplex (GKS Gloc locMap NewPlaces GaloisLocalConditions urRes
  inflMap NekovarFiniteSetting urCond contCochains ResMod natCx natHom locMap_compat)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Manuscript.RC.Limits (StageA)
open ZInQ.Manuscript.RC.Determinant (Lam OO SignGroup evK sgnChar uK signEval)
open ZInQ.Manuscript.MsFamilySelmer.GroupRingLimit (ulimGA ulimA)
open ZInQ.Contrib.OneProof.ClearingLeaf ZInQ.Contrib.OneProof.GenuineSelmer
  ZInQ.Contrib.OneProof.GenuineSelmerB ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.MsFamilySelmer
open ZInQ.Manuscript.RC.CoefModules (FullTorsion)
open ZInQ.Manuscript.RC.BaseZeroLeaf (curveOver)
open scoped PowerSeries.WithPiTopology

/-! ### The one-stage finite-ring comparisons on a cancellation core -/

section Fin

variable {b : ℕ} (K : Type) [Field K] [NumberField K] {S S' : Set (HeightOneSpectrum (𝓞 K))}
  (hS : S ⊆ S') [Fintype (NewPlaces K S S')] [DecidableEq (NewPlaces K S S')] {dK hK cE tK : ℕ}

/-- **The comparisons at one finite coefficient ring** (tex 5394–5463; GLUE for the Galois
comparisons, as in `Identification3`): the fields of `Identification3` after its family clause,
read on the cancellation core `core`. `R₀` is a quotient of `Λ`; the comparisons can be met at one
stage of the ultrafilter's large set, with the support containing that stage's moving prime.
Kind: definition (data). -/
structure FinComparisons (core : FullCore (NewPlaces K S S') b dK hK cE tK) : Type 1 where
  /-- the finite coefficient ring of the comparison, a quotient of `Λ` -/
  R₀ : Type
  [R₀_ring : CommRing R₀]
  [R₀_local : IsLocalRing R₀]
  ρ : Lam →+* R₀
  p : ℕ
  hset : NekovarFiniteSetting K S p R₀
  hS' : S'.Finite
  /-- the coefficient module at augmentation (finite discrete `R₀[G_{K,S}]`-module) -/
  M₀ : Type
  [M₀_acg : AddCommGroup M₀]
  [M₀_mod : Module R₀ M₀]
  [M₀_act : DistribMulAction (GKS K S) M₀]
  [M₀_comm : SMulCommClass (GKS K S) R₀ M₀]
  [M₀_top : TopologicalSpace M₀]
  [M₀_disc : DiscreteTopology M₀]
  [M₀_cact : ContinuousSMul (GKS K S) M₀]
  [M₀_fin : Finite M₀]
  /-- the unramified factorizations at the new places -/
  ψur : ∀ q : NewPlaces K S S', ZInQ.Contrib.CloudB3RC53.RankCounts.GUr K q.1 →ₜ* GKS K S
  hψur : ∀ (q : NewPlaces K S S') g, locMap K S q.1 g = ψur q (urRes K q.1 g)
  /-- the old local conditions -/
  Δ₀ : GaloisLocalConditions K S R₀ M₀
  /-- the augmented family model modulo `ρ` models the genuine full-condition Selmer complex -/
  ψ0 : ((core.C.map (augR b)).map ρ).toGCx.toCC ⟶ (selCx (galoisFullData K hS R₀ M₀ Δ₀)).toCC
  qis0 : QuasiIso ψ0
  /-- the augmented old part modulo `ρ` models the genuine unramified support complex -/
  ψold : (((core.C.map (augR b)).map ρ).old (FullPreComplex.map_Y_zero _ ρ core.hY0)
      (FullPreComplex.map_T_zero _ ρ core.hT0)).toGCx.toCC ⟶
    (galoisFullSES K hS R₀ M₀ ψur hψur Δ₀).X₁
  qisOld : QuasiIso ψold
  /-- compatibility with the inclusion `C(ur) → C(full)` -/
  square : ψold ≫ (galoisFullSES K hS R₀ M₀ ψur hψur Δ₀).f =
    SelmerDuality.GHom.toCC (FullPreComplex.oldIncl (FullPreComplex.map_Y_zero _ ρ core.hY0)
      (FullPreComplex.map_T_zero _ ρ core.hT0)) ≫ ψ0
  /-- the Frobenius of the new place `q` on `M₀`, and its residue cardinality -/
  Φq : NewPlaces K S S' → (M₀ →ₗ[R₀] M₀)
  qq : NewPlaces K S S' → ℕ
  qq_odd : ∀ q, Odd (qq q)
  /-- bases of `M₀` indexed by the local block index -/
  bas : NewPlaces K S S' → Module.Basis core.ιn R₀ M₀
  /-- the local block reduces to the actual tame differential `Φ_q − q` (tex 5455–5463) -/
  hA : ∀ q, (core.A q).map ρ =
    LinearMap.toMatrix (bas q) (bas q) (Φq q - ((qq q : ℕ) : R₀) • LinearMap.id)
  /-- the tame model is a quasi-isomorphic model of the genuine local complex and the genuine
  unramified condition at `q` (named input) -/
  tame : ∀ q : NewPlaces K S S', TameModelQIso M₀ (Φq q) (qq q)
    (natCx (contCochains R₀ (Gloc K q.1) (ResMod (locMap K S' q.1) (ResMod (inflMap K hS) M₀))))
    (natCx (contCochains R₀ (ZInQ.Contrib.CloudB3RC53.RankCounts.GUr K q.1)
      (ResMod (ψur q) M₀)))
    (natHom (urCond (k := R₀) (GS := GKS K S) (GS' := GKS K S') (M := M₀) (infl := inflMap K hS)
      (Gq := fun q : NewPlaces K S S' => Gloc K q.1) (locq := fun q => locMap K S' q.1)
      (Gur := fun q : NewPlaces K S S' => ZInQ.Contrib.CloudB3RC53.RankCounts.GUr K q.1)
      (π := fun q => urRes K q.1) (ψ := ψur)
      (fun q g => (locMap_compat K hS q.1 g).trans (hψur q g)) q))

/-- The comparisons of an `Identification3`, on its core. Kind: definition. -/
def FinComparisons.ofIdentification3 (M : Identification3 K S S' hS b dK hK cE tK) :
    FinComparisons K hS M.toFullCore where
  R₀ := M.R₀
  ρ := M.ρ
  p := M.p
  hset := M.hset
  hS' := M.hS'
  M₀ := M.M₀
  ψur := M.ψur
  hψur := M.hψur
  Δ₀ := M.Δ₀
  ψ0 := M.ψ0
  qis0 := M.qis0
  ψold := M.ψold
  qisOld := M.qisOld
  square := M.square
  Φq := M.Φq
  qq := M.qq
  qq_odd := M.qq_odd
  bas := M.bas
  hA := M.hA
  tame := M.tame

end Fin

/-! ### The central fibre of the augmented old complex -/

/-- `Λ → ℚ₂`, `t ↦ 0`. Kind: definition. -/
abbrev centralQ : Lam →+* ℚ_[2] := (algebraMap ℤ_[2] ℚ_[2]).comp PowerSeries.constantCoeff

/-- **The central fibre over `ℚ₂` of a block complex over `Λ`** (tex 5251–5313). Kind:
definition. -/
def blockFibre (D : BlockComplex Lam) :
    FourCx ℚ_[2] (Fin D.m0) (Fin D.m0 ⊕ Unit ⊕ Fin D.m1) (Fin D.m1 ⊕ Unit ⊕ Fin D.m2)
      (Fin D.m2) where
  d0 := D.d0.map centralQ
  d1 := D.d1.map centralQ
  d2 := D.d2.map centralQ
  d10 := by rw [← Matrix.map_mul, D.d1_d0, Matrix.map_zero _ (map_zero _)]
  d21 := by rw [← Matrix.map_mul, D.d2_d1, Matrix.map_zero _ (map_zero _)]

/-- **The central fibre of the augmented old complex of a cancellation core.** Kind: definition. -/
abbrev oldFibre {Qn : Type} [Fintype Qn] [DecidableEq Qn] {b dK hK cE tK : ℕ}
    (core : FullCore Qn b dK hK cE tK) :=
  blockFibre core.oldC

/-! ### The inner limit of the specialised stage family models -/

section Spec

variable {b : ℕ} (Mst : FamModels b) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)
  (x : Addr b)

/-- The `x`-specialised stage family models. Kind: definition. -/
abbrev specModels : StageModels StageA :=
  Mst.map fun i => (signEval (O := StageA i) (sgnChar x)).toRingHom

/-- **The inner limit of the `x`-specialised stage family models over `Frac 𝒪`** (tex 4401–4451,
5394–5398, 4148–4152). Kind: definition. -/
def specLimit : FullPreComplex (FractionRing OO) :=
  ((specModels Mst x).limit (ulimA U hU)).map (algebraMap Lam (FractionRing OO))

/-- Its class: the limit of the specialised stage classes. Kind: definition. -/
def specCycle : (specLimit Mst U hU x).D1 ⊕ (specLimit Mst U hU x).N → FractionRing OO :=
  algebraMap Lam (FractionRing OO) ∘ (specModels Mst x).limitCycle (ulimA U hU)

/-- Its functional: the limit of the specialised stage functionals. Kind: definition. -/
def specRow : (specLimit Mst U hU x).D2 ⊕ (specLimit Mst U hU x).N → FractionRing OO :=
  algebraMap Lam (FractionRing OO) ∘ (specModels Mst x).limitRow (ulimA U hU)

theorem specCycle_hz : (specLimit Mst U hU x).toFour.d1 *ᵥ specCycle Mst U hU x = 0 :=
  FullPreComplex.map_hz _ (algebraMap Lam (FractionRing OO))
    ((specModels Mst x).limit_hz (ulimA U hU))

theorem specRow_hlam : specRow Mst U hU x ᵥ* (specLimit Mst U hU x).toFour.d1 = 0 :=
  FullPreComplex.map_hlam _ (algebraMap Lam (FractionRing OO))
    ((specModels Mst x).limit_hlam (ulimA U hU))

/-- **The coordinate of the specialised inner limit** (`u_{rel,x}` read from the stage family
models; tex 4148–4152, 5603–5611). Kind: definition. -/
def specCoord : FractionRing OO :=
  kmCoord (specLimit Mst U hU x).toFour (specCycle Mst U hU x) (specRow Mst U hU x)
    (specCycle_hz Mst U hU x) (specRow_hlam Mst U hU x)
    (σFull Mst.m0 Mst.m1 Mst.m2 Mst.N)

/-- **The stagewise resolution of the "same class" pin** (tex 5603–5611, 4148–4152, 4278–4280):
for a model `C` pinned to the inner limit of the stage family models, the Knudsen–Mumford
coordinate of `C ⊗_x Frac 𝒪` at the transported limit class and functional is the coordinate of
the inner limit of the `x`-specialised stage family models. Kind: PROVED. -/
theorem hrel_of_spec (C : FullPreComplex (MonoidAlgebra Lam (SignGroup b)))
    (hC : C = Mst.limit (ulimGA U hU)) :
    kmCoord (Cev3 (C.map (φO b)) x).toFour (evK (sgnChar x) ∘ cycleOf Mst U hU C hC)
      (evK (sgnChar x) ∘ rowOf' Mst U hU C hC) (hzev3 (cycleOf_hz Mst U hU C hC) x)
      (hlamev3 (rowOf'_hlam Mst U hU C hC) x) (σFull C.m0 C.m1 C.m2 C.N) =
    specCoord Mst U hU x := by
  subst hC
  have hcomp : ∀ y, evK (sgnChar x) (φO b y) =
      algebraMap Lam (FractionRing OO) ((signEval (O := Lam) (sgnChar x)).toRingHom y) :=
    fun y => congrArg (fun f => f y) (evK_comp_φO x)
  unfold specCoord
  refine ZInQ.Contrib.CloudB3RC53.CoordLink.kmCoord_congr (C' := (specLimit Mst U hU x).toFour)
    (z' := specCycle Mst U hU x)
    (lam' := specRow Mst U hU x) ?_ ?_ ?_ _ _ _ _ _
  · exact eq_of_heq (congr_arg_heq FullPreComplex.toFour (cev3_limit Mst U hU _ rfl x))
  · funext a
    change evK (sgnChar x) (φO b (Mst.limitCycle (ulimGA U hU) a)) = _
    rw [hcomp]
    exact congrArg (algebraMap Lam (FractionRing OO))
      (congrFun (signEval_limitCycle Mst U hU (sgnChar x)) a)
  · funext a
    change evK (sgnChar x) (φO b (Mst.limitRow (ulimGA U hU) a)) = _
    rw [hcomp]
    exact congrArg (algebraMap Lam (FractionRing OO))
      (congrFun (signEval_limitRow Mst U hU (sgnChar x)) a)

end Spec

/-! ### `ClearingModel` from a cancellation core, with no Selmer clause -/

/-- **RC0's `ClearingModel` from cancellation cores** (tex 5509–5617): at every final family a
cancellation core `M`, a cycle and a closed functional of `C ⊗ 𝒪[G]`, `η` and `u_rel` with
`ũ = η u_rel` and `u_{rel,x}` the Knudsen–Mumford coordinate of `C_x` where `Δ_x ≠ 0`. The
identification is `M.toIdentification`; no Selmer clause is asked. Kind: PROVED. -/
theorem clearingModel_of_core {ℓ : ℕ} (D : RCData ℓ)
    (h : ∃ dK hK cE tK : ℕ, ∀ Co Ce : ℤ, ∀ F : Family, D.FinalFamilyAt Co Ce F →
      ∃ (Qn : Type) (_ : Fintype Qn) (_ : DecidableEq Qn) (M : FullCore Qn F.b dK hK cE tK)
        (z : (M.C.map (φO F.b)).D1 ⊕ (M.C.map (φO F.b)).N → MonoidAlgebra OO (SignGroup F.b))
        (lam : (M.C.map (φO F.b)).D2 ⊕ (M.C.map (φO F.b)).N → MonoidAlgebra OO (SignGroup F.b))
        (hz : (M.C.map (φO F.b)).toFour.d1 *ᵥ z = 0)
        (hlam : lam ᵥ* (M.C.map (φO F.b)).toFour.d1 = 0)
        (η : MonoidAlgebra OO (SignGroup F.b)) (urel : Addr F.b → FractionRing OO),
        (∀ (e : Addr F.b → ℕ) (g : Addr F.b → Lam), UTildeRep D F e g →
          ∀ x, uK (e x) (g x) = evK (sgnChar x) η * urel x) ∧
        ∀ x : Addr F.b, evK (sgnChar x) M.toIdentification.B.Δ ≠ 0 →
          urel x = kmCoord (Cev3 (M.C.map (φO F.b)) x).toFour (evK (sgnChar x) ∘ z)
            (evK (sgnChar x) ∘ lam) (hzev3 hz x) (hlamev3 hlam x)
            (σFull M.C.m0 M.C.m1 M.C.m2 M.C.N)) :
    ClearingModel D := by
  obtain ⟨dK, hK, cE, tK, hF⟩ := h
  refine clearingModel_of_E1 D ⟨dK, hK, cE, tK, fun Co Ce F hFam => ?_⟩
  obtain ⟨Qn, _, _, M, z, lam, hz, hlam, η, urel, hη, hrel⟩ := hF Co Ce F hFam
  refine ⟨M.toIdentification, sdOf M.D (z ∘ Sum.inl) (lam ∘ Sum.inl) M.oldC.Ai M.s M.s_ne
      (central_of_full _ M.s M.central_full), kappa3 M.isUnit_B, -1, η, fun e g hrep => ?_⟩
  exact coordIdentity_of_coord _ _ _ _ _ 0 e g _ _ _
    (coordLink_core3 D F (M.C.map (φO F.b)) M.isUnit_B M.toIdentification.B z lam hz hlam η urel
      hη hrel e g hrep)
    (coordComputation_km M.D (z ∘ Sum.inl) (lam ∘ Sum.inl) (FullPreComplex.hz_full M.isUnit_B hz)
      (FullPreComplex.hlam_full M.isUnit_B hlam) M.oldC.Ai M.s M.s_ne
      (central_of_full _ M.s M.central_full))

/-! ### The stagewise clearing data -/

section Model

variable {ℓ : ℕ} [hE : (Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **The stagewise clearing data at one final family over the pinned package** (Lemma 9.7,
Proposition 9.8, tex 5208–5645; Lemma 9.1, tex 4391–4451; Lemma 8.10, tex 4142–4328). Fields
and kinds:

* `S`, `S'`, `core` (manuscript, tex 5394–5430, 5522–5543): the cancellation core (lifted family
  model over `Λ[G]`, `B₀ = diag A_q`, `T₀ = Y₀ = 0`, central Smith form, budget (5.7));
* `hS'`, `below`, `lies`, `two` (definition, tex 5239–5247, 5456–5457): the new places are the
  graph places of the family's moving character, two above each prime of the family;
* `fin` (GLUE, tex 5394–5463): the comparisons at one finite coefficient ring; `hqq`: the residue
  cardinality at a new place is the prime below it;
* `Mst`, `hU`, `hC` (manuscript, Lemma 9.1 at the family level, tex 4444–4448, 5394–5395): stage
  family models over `A_i[G]` with their retained classes and functionals, and the core's model
  their inner limit; the class and functional of the clearing are the limit ones
  (`cycleOf`, `rowOf'`; definitions);
* `pos` … `hconj` (manuscript, tex 5239–5247, 5455–5463): the local block at each new place is
  the ultralimit of the stage blocks `(1 + t)^{±1}(I₂ + 2E_{v,i}) − q_v`, whose Frobenius parts are
  the actual stage Frobenius matrices; no `Λ`-adic character;
* `Sk`, `hFull`, `central` (manuscript, (5.7a)–(5.7c), tex 5251–5353): the central fibre of the
  augmented old complex is realized by the genuine compact Kummer complex `C_K ⊗ ℚ₂` of `E` over
  `K` (Lemma 8.8's comparison at `t = 0`);
* `hvq` (definition, tex 4214–4220): the scalars of the correction are the genuine `v_q`;
* `hcc` (manuscript, Lemma 8.10, (4.7), tex 4224–4231): `ũ_x = ε_x u_{prim,x}` with `ε_x ∈ Λˣ`;
* `urel`, `hη`, `hspec` (manuscript, tex 4148–4152, 5603–5611): `ũ = η u_rel`, with `u_{rel,x}`
  the coordinate of the inner limit of the `x`-specialised stage family models where
  `Δ_x ≠ 0`. With `hrel_of_spec` this is the "same class" statement, resolved stagewise.

Kind: definition (data). -/
structure ClearingModelS (pkg : GenuineSelmerPackageK W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (dK hK cE tK : ℕ) : Type 1 where
  S : Set (HeightOneSpectrum (𝓞 pkg.C.K))
  S' : Set (HeightOneSpectrum (𝓞 pkg.C.K))
  hS : S ⊆ S'
  [fN : Fintype (NewPlaces pkg.C.K S S')]
  [dN : DecidableEq (NewPlaces pkg.C.K S S')]
  /-- the cancellation core -/
  core : FullCore (NewPlaces pkg.C.K S S') F.b dK hK cE tK
  /-- the enlarged support is the old support with the graph places -/
  hS' : S' = S ∪ graphPlaces (pkg.fam Co Ce F hF).Ψ
  /-- the prime of the family below a new place -/
  below : NewPlaces pkg.C.K S S' → F.Q
  /-- the new place lies over that prime -/
  lies : ∀ v : NewPlaces pkg.C.K S S', (((below v : ℕ) : ℤ) : 𝓞 pkg.C.K) ∈ v.1.asIdeal
  /-- two new places over each prime of the family -/
  two : ∀ q : F.Q, Fintype.card {v : NewPlaces pkg.C.K S S' // below v = q} = 2
  /-- the comparisons at one finite coefficient ring -/
  fin : FinComparisons pkg.C.K hS core
  /-- the residue cardinality at a new place is the prime below it -/
  hqq : ∀ v, fin.qq v = (below v : ℕ)
  /-- the stage family models over `A_i[G]` -/
  Mst : FamModels F.b
  /-- the family's ultrafilter is nonprincipal -/
  hU : ((pkg.fam Co Ce F hF).U : Filter ℕ) ≤ cofinite
  /-- the core's model is the inner limit of the stage family models -/
  hC : core.C = Mst.limit (ulimGA (pkg.fam Co Ce F hF).U hU)
  /-- orientation (`true`) or conjugate (`false`) -/
  pos : NewPlaces pkg.C.K S S' → Bool
  /-- each new place is the orientation or its conjugate above its prime -/
  hpos : ∀ v : NewPlaces pkg.C.K S S',
    v.1 = if pos v then (pkg.fam Co Ce F hF).Ψ.C.𝔭 ((pkg.fam Co Ce F hF).Ψ.o (below v))
      else (pkg.fam Co Ce F hF).Ψ.C.𝔭bar ((pkg.fam Co Ce F hF).Ψ.o (below v))
  /-- an arithmetic Frobenius lift at each new place -/
  φ : ∀ v : NewPlaces pkg.C.K S S', Gloc pkg.C.K v.1
  /-- it is a Frobenius lift -/
  hφ : ∀ v : NewPlaces pkg.C.K S S',
    TauCeti.IsArithFrobeniusLift (v.1.adicCompletion pkg.C.K) (φ v)
  /-- `E[2^∞]` is rational over the stage supports -/
  full : ∀ i, HasFullTwoTorsion pkg.C.K ((pkg.fam Co Ce F hF).Ψ.C.Sr ((pkg.fam Co Ce F hF).Ψ.r i))
    ((Ecurve ℓ).baseChange pkg.C.K)
  /-- the block index is the rank-two index -/
  eι : core.ιn ≃ Fin 2
  /-- the local block of the model is the ultralimit of the stage blocks -/
  hmodel : ∀ v : NewPlaces pkg.C.K S S', (core.A v).submatrix eι.symm eι.symm =
    ulimMat (pkg.fam Co Ce F hF).U (fun i =>
      ((uLam ^ (if pos v then (1 : ℤ) else -1) : Lamˣ) : Lam) •
      ((1 : Matrix (Fin 2) (Fin 2) Lam) +
      (2 : Lam) • @stageErr pkg.C.K _ _ ((Ecurve ℓ).baseChange pkg.C.K) _ _ (full i)
        (locMap pkg.C.K ((pkg.fam Co Ce F hF).Ψ.C.Sr ((pkg.fam Co Ce F hF).Ψ.r i)) v.1 (φ v))
        (@fix2_ecurve ℓ _ pkg.C.K _ _ _ (full i) _)) -
      ((fin.qq v : ℕ) : Lam) • 1)
  /-- the model's local exponent -/
  hdq : ∀ v : NewPlaces pkg.C.K S S', core.dq v = 2
  /-- the model's local unit -/
  hv : ∀ v : NewPlaces pkg.C.K S S', core.v v = uLam ^ ((if pos v then (1 : ℤ) else -1) - 1)
  /-- the two new places above one prime are `w` and `w̄` -/
  hconj : ∀ v w : NewPlaces pkg.C.K S S', below v = below w → v ≠ w → pos w = !pos v
  /-- the support of the compact Kummer complex `C_K` -/
  Sk : Set (HeightOneSpectrum (𝓞 pkg.C.K))
  /-- full `2`-power torsion over `K_{S_K}` -/
  hFull : ∀ n : ℕ, FullTorsion pkg.C.K Sk (curveOver ℓ pkg.C.K) (2 ^ n)
  /-- (5.7a)–(5.7c) at `t = 0`: the central fibre of the augmented old complex is realized by the
  genuine `C_K ⊗ ℚ₂` -/
  central : Nonempty (ZInQ.Contrib.OneProof.MsLemma88.CentralRealization (oldFibre core)
    (kummerK0 hE pkg.C.K Sk hFull))
  /-- the scalars `v_q` of the correction -/
  vq : ℕ → MonoidAlgebra OO (SignGroup F.b)
  /-- they are the genuine `v_q` -/
  hvq : vq = vqG ℓ F
  /-- Lemma 8.10, (4.7): `ũ_x = ε_x u_{prim,x}` with `ε_x ∈ Λˣ` -/
  hcc : ∀ x : Addr F.b, ∃ ε : PowerSeries ℚ_[2], LamUnit ε ∧
    W.toRCData.uTilde F x = ε * W.toRCData.uPrim F x
  /-- the relative coordinate `u_rel` -/
  urel : Addr F.b → FractionRing OO
  /-- `ũ = η u_rel` with the universal correction `η` -/
  hη : ∀ (e : Addr F.b → ℕ) (g : Addr F.b → Lam), UTildeRep W.toRCData F e g →
    ∀ x, uK (e x) (g x) = evK (sgnChar x) (etaOf F vq) * urel x
  /-- `u_{rel,x}` is the coordinate of the inner limit of the `x`-specialised stage family models
  where `Δ_x ≠ 0` -/
  hspec : ∀ x : Addr F.b, evK (sgnChar x) core.toIdentification.B.Δ ≠ 0 →
    urel x = specCoord Mst (pkg.fam Co Ce F hF).U hU x

attribute [instance] ClearingModelS.fN ClearingModelS.dN

/-- **The stagewise clearing leaf over the pinned package** (tex 5208–5645): with `c_E` given,
constants `d_K, h_K, t_K` and, at every final family, the stagewise clearing data.
Kind: definition. -/
def ClearingLeafS (pkg : GenuineSelmerPackageK W) (cE : ℕ) : Prop :=
  ∃ dK hK tK : ℕ, ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
    Nonempty (ClearingModelS pkg hF dK hK cE tK)

/-- **The stagewise leaf gives `ClearingModel`** (tex 5509–5617): the core, the limit class and
functional, `η = etaOf F v_q`, and the coordinate identification from `hspec` and
`hrel_of_spec`. Kind: PROVED. -/
theorem ClearingLeafS.toModel {pkg : GenuineSelmerPackageK W} {cE : ℕ}
    (h : ClearingLeafS pkg cE) : ClearingModel W.toRCData := by
  obtain ⟨dK, hK, tK, hF⟩ := h
  refine clearingModel_of_core W.toRCData ⟨dK, hK, cE, tK, fun Co Ce F hFam => ?_⟩
  obtain ⟨X⟩ := hF Co Ce F hFam
  refine ⟨_, inferInstance, inferInstance, X.core,
    cycleOf X.Mst _ X.hU X.core.C X.hC, rowOf' X.Mst _ X.hU X.core.C X.hC,
    cycleOf_hz X.Mst _ X.hU X.core.C X.hC, rowOf'_hlam X.Mst _ X.hU X.core.C X.hC,
    etaOf F X.vq, X.urel, X.hη, fun x hΔ => ?_⟩
  rw [X.hspec x hΔ]
  exact (hrel_of_spec X.Mst _ X.hU x X.core.C X.hC).symm

/-- **The stagewise leaf and height-one regularity give the clearing target** (tex 5487–5645).
Kind: PROVED. -/
theorem ClearingLeafS.toTarget {pkg : GenuineSelmerPackageK W} {cE : ℕ}
    (h : ClearingLeafS pkg cE) (h1 : HeightOneTarget W.toRCData) : ClearingTarget W.toRCData :=
  clearingTarget_of_model W.toRCData h1 h.toModel

end Model

end ZInQ.Contrib.OneProof.MsRetarget
