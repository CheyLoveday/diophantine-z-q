import ZInQKernel.Contrib.OneProof.Ms2Switches.Tie
import ZInQKernel.Contrib.OneProof.Ms2Switches.Built

/-!
# Tied switch data at given new places, and the switched configuration as a limit model

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-inner-limit` (tex 4391–4399, 4444–4450),
Lemma `ex:limits-derivative-switch` (tex 4834–4933) and Proposition
`ex:limits-uniform-lower-bound` (tex 4994–5158).

A switch of `Ms2Switches` (`BuiltNqSwitch`, `BuiltQData`) is a limit diagram of stage diagrams
`Dst s`, and two retained homotopy equivalences: `HF` from the old configuration's model to the
finite-plane complex `C_F` of the limit diagram, `HS` from the new configuration's model to the
singular-plane complex `C_S`. Following the manuscript ("the new class is the actual derivative
`P_{I ∪ {ℓ}}` … this class span[s] the new generic kernel", tex 5137–5146), the new configuration's
limit model IS the limit of the retained models of the actual singular-plane derivative Selmer
complexes `C_S` of the stages. So here:

* `htpyRefl` (definition): the identity homotopy equivalence;
* **`stageSupport_finite`** (PROVED): the support of every stage of the package is finite;
* `TiedAt A T V v` (data): at the sequence of new places `v s` (earlier derivative places
  `V s`), the
  stage diagrams `Dst s` over `Λ` with the identities modulo the stage ideals along the package's
  ultrafilter, the split-model comparisons `iL s` with the local quasi-isomorphism property, and the
  tie of `Dst s` to the actual strict, finite and singular derivative Selmer complexes of the stage
  (`StageTie`, chain support `T`); `TiedAt.cxF`, `TiedAt.cxS`: the finite-plane and
  singular-plane complexes of the limit diagram; `TiedAt.stageDataAt` (definition): the switch's
  stage data, given new places outside
  the support and the earlier derivative places, above inert primes;
* `NewCfg X zF` (data): the new configuration's cycle `z'` (the limit of the derivative classes),
  its closed functional, an orientation, the ranks, the generic nonvanishing of its coordinate, and
  the derivative relation (4.2) against the finite coordinate `zF` of the old class;
  `NewCfg.toLim` (definition): the configuration whose model is `X.cxS`, by definition;
  `NewCfg.hS` (definition): the comparison `HS` is the identity.

Kinds: definitions and PROVED.
-/

noncomputable section

open NumberField IsDedekindDomain Matrix

namespace ZInQ.Contrib.OneProof.Ms3Switches

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.Ms2Switches
open ZInQ.Manuscript.RC.SelmerComplex
open CategoryTheory ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Contrib.OneProof.MsProp96 (actualStartStage fcMap fcMap_hz fcMap_hlam)
open scoped PowerSeries.WithPiTopology

/-! ### The identity homotopy equivalence -/

section Refl

variable {R : Type*} [CommRing R] {ι0 ι1 ι2 ι3 : Type*} [Fintype ι0] [Fintype ι1] [Fintype ι2]
  [Fintype ι3] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]

/-- **The identity homotopy equivalence** of a four-term complex. Kind: definition. -/
def htpyRefl (C : FourCx R ι0 ι1 ι2 ι3) : FourCxHtpyEquiv C C where
  f0 := 1
  f1 := 1
  f2 := 1
  f3 := 1
  g0 := 1
  g1 := 1
  g2 := 1
  g3 := 1
  hf0 := by rw [Matrix.mul_one, Matrix.one_mul]
  hf1 := by rw [Matrix.mul_one, Matrix.one_mul]
  hf2 := by rw [Matrix.mul_one, Matrix.one_mul]
  hg0 := by rw [Matrix.mul_one, Matrix.one_mul]
  hg1 := by rw [Matrix.mul_one, Matrix.one_mul]
  hg2 := by rw [Matrix.mul_one, Matrix.one_mul]
  h1 := 0
  h2 := 0
  h3 := 0
  k1 := 0
  k2 := 0
  k3 := 0
  hh0 := by simp
  hh1 := by simp
  hh2 := by simp
  hh3 := by simp
  hk0 := by simp
  hk1 := by simp
  hk2 := by simp
  hk3 := by simp

end Refl

/-! ### Tied switch data at given places -/

section Tied

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ Filter.cofinite} {h28 : ZInQ.Manuscript.RC.Limits.MilneADT_I_2_8}
  {hI : ZInQ.Manuscript.RC.Local.IwasawaGenerators}
  (A : AddressPackage C D F x Ψ U hU h28 hI)

/-- **Stage data at a chain support `T`**: the fields of `StageData` with the tie at the chain
support `T` (`StageData` fixes the full chain support). Kind: definition (data). -/
structure StageDataAt (T : Finset A.P.ι) {ι0 ι1 ι2 ι3 : Type} [Fintype ι0] [Fintype ι1]
    [Fintype ι2] [Fintype ι3] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
    (U' : Ultrafilter ℕ) (Dst : ℕ → SwData Lambda ι0 ι1 ι2 ι3) : Type 1 where
  hUeq : U' = U
  V : ℕ → Finset (HeightOneSpectrum (𝓞 C.K))
  v : ℕ → HeightOneSpectrum (𝓞 C.K)
  hv : ∀ s, v s ∉ A.P.S s ∪ (V s : Set (HeightOneSpectrum (𝓞 C.K)))
  hinert : ∀ s, IsInertPlace (v s)
  iLV : ∀ s, EarlierComparisons A.P s (V s) (v s)
  iL : ∀ s, GHom (splitAt A.P s (V s) (v s))
    (localCx (StageRing s) (GKS C.K (supp' A.P s (V s) (v s))) (Gv' A.P s (V s) (v s))
      (loc' A.P s (V s) (v s)) (famM' A.P s (V s) (v s) s) none)
  hloc : ∀ᶠ s in (U : Filter ℕ), SplitLocalModelAt A.P s (V s) (v s) (iL s)
  tie : ∀ᶠ s in (U : Filter ℕ), StageTie A.P s (V s) (v s) (iLV s) (iL s) T (Dst s)

/-- At the full chain support, stage data at `T` are the `StageData` of `Ms2Switches`.
Kind: definition. -/
def StageDataAt.toStageData {ι0 ι1 ι2 ι3 : Type} [Fintype ι0] [Fintype ι1]
    [Fintype ι2] [Fintype ι3] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
    {U' : Ultrafilter ℕ} {Dst : ℕ → SwData Lambda ι0 ι1 ι2 ι3}
    (S : StageDataAt A (chainT A.P.pidx A.P.ps.length) U' Dst) : StageData A U' Dst where
  hUeq := S.hUeq
  V := S.V
  v := S.v
  hv := S.hv
  hinert := S.hinert
  iLV := S.iLV
  iL := S.iL
  hloc := S.hloc
  tie := S.tie

/-- **Switch data tied to the package at given new places** (tex 4391–4399, 4808–4830,
4834–4882): at every stage `s` the earlier derivative places `V s` and the new place `v s`, the
split-model comparisons with the local quasi-isomorphism property (at the new place and at the
earlier derivative places), and stage diagrams `Dst s` over
`Λ` (index types fixed along the ultrafilter) satisfying the identities modulo the stage ideal and
tied to the actual strict, finite and singular derivative Selmer complexes of the stage with chain
support `T`, for `U`-many stages. Kind: definition (data). -/
structure TiedAt (T : Finset A.P.ι) (V : ℕ → Finset (HeightOneSpectrum (𝓞 C.K)))
    (v : ℕ → HeightOneSpectrum (𝓞 C.K)) : Type 1 where
  ι0 : Type
  ι1 : Type
  ι2 : Type
  ι3 : Type
  [f0 : Fintype ι0]
  [f1 : Fintype ι1]
  [f2 : Fintype ι2]
  [f3 : Fintype ι3]
  [d0 : DecidableEq ι0]
  [d1 : DecidableEq ι1]
  [d2 : DecidableEq ι2]
  [d3 : DecidableEq ι3]
  Dst : ℕ → SwData Lambda ι0 ι1 ι2 ι3
  hst : ∀ᶠ i in (U : Filter ℕ), (Dst i).HoldsMod (ZInQ.Manuscript.RC.Limits.stageIdeal i)
  iLV : ∀ s, EarlierComparisons A.P s (V s) (v s)
  iL : ∀ s, GHom (splitAt A.P s (V s) (v s))
    (localCx (StageRing s) (GKS C.K (supp' A.P s (V s) (v s))) (Gv' A.P s (V s) (v s))
      (loc' A.P s (V s) (v s)) (famM' A.P s (V s) (v s) s) none)
  hloc : ∀ s, SplitLocalModelAt A.P s (V s) (v s) (iL s)
  hlocV : ∀ s (w : ↥(V s)), QuasiIso (GHom.toCC (iLV s w))
  tie : ∀ᶠ s in (U : Filter ℕ),
    StageTie A.P s (V s) (v s) (iLV s) (iL s) T (Dst s)

/-- **The support of every stage of the package is finite** (tex 2729–2731, 4142–4146,
4470–4472): `S s = S₀ s ∪ {chain places}`, with `S₀ s` inside the fixed finite set `S₁` and the
finite moving support of the stage, and finitely many chain places. Kind: PROVED. -/
theorem stageSupport_finite (s : ℕ) : (A.P.S s).Finite := by
  have := A.finite_ι
  exact (((A.hS₁.union (Ψ.toFamily.Sr_finite s)).subset (A.hsub s))).union (Set.finite_range _)

attribute [instance] TiedAt.f0 TiedAt.f1 TiedAt.f2 TiedAt.f3 TiedAt.d0 TiedAt.d1 TiedAt.d2
  TiedAt.d3

variable {A} {T : Finset A.P.ι} {V : ℕ → Finset (HeightOneSpectrum (𝓞 C.K))}
  {v : ℕ → HeightOneSpectrum (𝓞 C.K)}

namespace TiedAt

/-- The limit diagram. Kind: definition. -/
abbrev lim (X : TiedAt A T V v) : SwData Lambda X.ι0 X.ι1 X.ι2 X.ι3 := SwData.ulimD U X.Dst

/-- The limit diagram satisfies the identities. Kind: PROVED. -/
theorem lim_holds (X : TiedAt A T V v) : X.lim.Holds :=
  SwData.holds_ulimD ZInQ.Manuscript.RC.Limits.stageIdeal_tendsToZero hU X.Dst X.hst

/-- The finite-plane complex `C_F` of the limit diagram. Kind: definition. -/
abbrev cxF (X : TiedAt A T V v) := X.lim.cxF X.lim_holds

/-- The singular-plane complex `C_S` of the limit diagram. Kind: definition. -/
abbrev cxS (X : TiedAt A T V v) := X.lim.cxS X.lim_holds

/-- The stage data of the tied switch, at new places outside the support and the earlier
derivative places and above inert primes. Kind: definition. -/
def stageDataAt (X : TiedAt A T V v)
    (hv : ∀ s, v s ∉ A.P.S s ∪ (V s : Set (HeightOneSpectrum (𝓞 C.K))))
    (hinert : ∀ s, IsInertPlace (v s)) : StageDataAt A T U X.Dst where
  hUeq := rfl
  V := V
  v := v
  hv := hv
  hinert := hinert
  iLV := X.iLV
  iL := X.iL
  hloc := Filter.Eventually.of_forall X.hloc
  tie := X.tie

end TiedAt

/-- **The new configuration of a switch** (tex 5137–5153): the limit `z'` of the derivative
classes `P_{I ∪ {ℓ}}` as a cycle of the singular-plane complex `C_S` of the limit diagram, the
closed functional transported from the same actual class, an orientation, ranks with Euler
characteristic zero, and the nonvanishing of the generic coordinate (generic exactness: the
derivative class spans the new generic `H¹`, Lemma `ex:limits-derivative-switch`). The derivative
relation (4.2) (tex 3277) is recorded: the singular coordinate of `z'` is `J` applied to the finite
coordinate of the old class, `J` an involution. Kind: definition (data). -/
structure NewCfg (X : TiedAt A T V v) (zF : Fin 2 → Lambda) where
  z : X.ι1 ⊕ Fin 2 → Lambda
  lam : X.ι2 → Lambda
  hz : X.cxS.d1 *ᵥ z = 0
  hlam : lam ᵥ* X.cxS.d1 = 0
  σ : (X.ι0 ⊕ Unit) ⊕ X.ι2 ≃ (X.ι1 ⊕ Fin 2) ⊕ (X.ι3 ⊕ Unit)
  n : ℕ
  hn1 : Fintype.card (X.ι1 ⊕ Fin 2) = Fintype.card X.ι0 + (n + 1)
  hn2 : Fintype.card X.ι2 = Fintype.card X.ι3 + (n + 1)
  hne : kmCoord (fcMap X.cxS lamToF) (lamToF ∘ z) (lamToF ∘ lam) (fcMap_hz _ _ hz)
    (fcMap_hlam _ _ hlam) σ ≠ 0
  J : Matrix (Fin 2) (Fin 2) Lambda
  hJ : J * J = 1
  h42 : z ∘ Sum.inr = J *ᵥ zF

namespace NewCfg

variable {X : TiedAt A T V v} {zF : Fin 2 → Lambda}

/-- **The new configuration** as a limit model: its complex is `C_S` of the limit diagram.
Kind: definition. -/
def toLim (N : NewCfg X zF) : LimCfg where
  ι0 := X.ι0
  ι1 := X.ι1 ⊕ Fin 2
  ι2 := X.ι2
  ι3 := X.ι3
  C := X.cxS
  z := N.z
  lam := N.lam
  hz := N.hz
  hlam := N.hlam
  σ := N.σ
  n := N.n
  hn1 := N.hn1
  hn2 := N.hn2
  hne := N.hne

/-- **The comparison `HS` of the switch is the identity.** Kind: definition. -/
def hS (N : NewCfg X zF) : FourCxHtpyEquiv N.toLim.C X.cxS := htpyRefl _

end NewCfg

end Tied

end ZInQ.Contrib.OneProof.Ms3Switches
