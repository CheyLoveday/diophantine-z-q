import ZInQKernel.Contrib.OneProof.MsFamilySelmer.FamilyLimit

/-!
# The clearing data with the family model the inner limit of the stage family models

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-fixed-field-budget` (tex 5394–5426: "The lift is
made over `R = Λ[G]` before passing to `𝒪[G]`. Let `C` be the retained finite free family model")
and Proposition `ex:limits-fixed-field-clearing` (tex 5509–5516: "Transport the actual cycle `z`
and the closed functional `μ = 2^a λ_z` to the remaining complex `D`"; tex 5603–5607: "This is
the same `z`, functional, basis and multiplier `η` as in the statement").

`ActualAt` (and `ActualAtG`, `ActualAtL`) take the cycle `z` and the functional `λ` of the
pre-cancellation model as free fields. Here the model `C` of the identification is pinned to the
inner limit `lim_U C_i` of stage family models over `A_i[G]` (`hC`), and `z`, `λ` are DEFINED as
the limits of the stage classes and functionals of those models (the names `Actual…` are
inherited; the stage data themselves are fields):

* `FullPreComplex.map_hz`, `FullPreComplex.map_hlam` (PROVED): cycles and closed rows are carried
  by a change of coefficients;
* `cycleOf`, `rowOf'` (definitions) with `cycleOf_hz`, `rowOf'_hlam` (PROVED): the transported
  limit class and functional over `𝒪[G]` are a cycle and a closed row of `C ⊗ 𝒪[G]`;
* **`cev3_limit`** (PROVED): at every address `x`, the sign evaluation `C_x` of the clearing model
  (the complex `Cev3` of `hrel`) is the scalar inner limit of the `x`-specialisations of the stage
  family models, extended to `Frac 𝒪`;
* `ActualAtR` (definition): the clearing data with the Frobenius blocks read in the limit
  (`FrobDatumL`) and with `z`, `λ` the limit class and functional; its remaining fields are
  `vq`, `urel`, `hη` (`ũ = η u_rel`) and `hrel` (`u_rel,x` is the coordinate of the limit
  model at `x`);
* **`ActualAtR.toActualAtL`**, **`ActualAtR.toActualAt`** (PROVED).

What remains as hypotheses is `hη ∧ hrel`, i.e. `ũ_x = η_x · kmCoord(C_x, [z_x] ⊗ [λ_x])`
where `Δ_x ≠ 0`: by `cev3_limit` the right side is computed from the inner limit of the
specialised stage family models, while `ũ_x` is computed by the common-coordinate leaf from the
address inner limit; the identification of the two is the manuscript's "same class" statement
(tex 5603–5607; Lemma `ex:arith-common-coordinate`, tex 4221–4231).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.MsFamilySelmer

open Matrix NumberField IsDedekindDomain Filter
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53.ClearingComplex ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Manuscript.RC.SelmerComplex (NewPlaces)
open ZInQ.Manuscript.RC.Limits (StageA Lambda)
open ZInQ.Manuscript.RC.Determinant (Lam OO SignGroup evK sgnChar uK signEval)
open ZInQ.Manuscript.MsFamilySelmer.GroupRingLimit (ulimGA ulimA signEval_ulimGA)
open ZInQ.Contrib.OneProof.ClearingLeaf
open scoped PowerSeries.WithPiTopology

/-! ### Cycles and rows under a change of coefficients -/

theorem FullPreComplex.map_d1_apply {R R' : Type} [CommRing R] [CommRing R']
    (C : FullPreComplex R) (f : R →+* R') (a : (C.map f).D2 ⊕ (C.map f).N)
    (b : (C.map f).D1 ⊕ (C.map f).N) : (C.map f).toFour.d1 a b = f (C.toFour.d1 a b) := by
  rcases a with a | a <;> rcases b with b | b <;> rfl

/-- A cycle is carried by a change of coefficients. PROVED. -/
theorem FullPreComplex.map_hz {R R' : Type} [CommRing R] [CommRing R'] (C : FullPreComplex R)
    (f : R →+* R') {z : C.D1 ⊕ C.N → R} (hz : C.toFour.d1 *ᵥ z = 0) :
    (C.map f).toFour.d1 *ᵥ (f ∘ z : (C.map f).D1 ⊕ (C.map f).N → R') = 0 := by
  funext a
  have h : ∀ x : (C.map f).D1 ⊕ (C.map f).N,
      (C.map f).toFour.d1 a x * f (z x) = f (C.toFour.d1 a x * z x) := fun x =>
    (congrArg (· * f (z x)) (FullPreComplex.map_d1_apply C f a x)).trans (map_mul f _ _).symm
  change ∑ x, (C.map f).toFour.d1 a x * f (z x) = 0
  rw [Finset.sum_congr rfl fun x _ => h x, ← map_sum]
  exact (congrArg f (congrFun hz a)).trans (map_zero f)

/-- A closed row is carried by a change of coefficients. PROVED. -/
theorem FullPreComplex.map_hlam {R R' : Type} [CommRing R] [CommRing R'] (C : FullPreComplex R)
    (f : R →+* R') {lam : C.D2 ⊕ C.N → R} (hlam : lam ᵥ* C.toFour.d1 = 0) :
    (f ∘ lam : (C.map f).D2 ⊕ (C.map f).N → R') ᵥ* (C.map f).toFour.d1 = 0 := by
  funext b
  have h : ∀ x : (C.map f).D2 ⊕ (C.map f).N,
      f (lam x) * (C.map f).toFour.d1 x b = f (lam x * C.toFour.d1 x b) := fun x =>
    (congrArg (f (lam x) * ·) (FullPreComplex.map_d1_apply C f x b)).trans (map_mul f _ _).symm
  change ∑ x : (C.map f).D2 ⊕ (C.map f).N, f (lam x) * (C.map f).toFour.d1 x b = 0
  refine (Finset.sum_congr rfl fun x _ => h x).trans ?_
  rw [← map_sum]
  exact (congrArg f (congrFun hlam b)).trans (map_zero f)

/-! ### The class and functional of a model pinned to the limit -/

variable {b : ℕ}

/-- The stage family models of a binary family: over `A_i[G]`, `G = SignGroup b`. -/
abbrev FamModels (b : ℕ) := StageModels fun i => MonoidAlgebra (StageA i) (SignGroup b)

/-- **The limit class over `𝒪[G]`, transported to a model `C` pinned to the limit** (tex
5514–5516). Kind: definition. -/
def cycleOf (Mst : FamModels b) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)
    (C : FullPreComplex (MonoidAlgebra Lam (SignGroup b))) (hC : C = Mst.limit (ulimGA U hU)) :
    (C.map (φO b)).D1 ⊕ (C.map (φO b)).N → MonoidAlgebra OO (SignGroup b) := by
  subst hC
  exact (φO b) ∘ Mst.limitCycle (ulimGA U hU)

/-- **The limit functional over `𝒪[G]`, transported to a model `C` pinned to the limit** (tex
5514–5516). Kind: definition. -/
def rowOf' (Mst : FamModels b) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)
    (C : FullPreComplex (MonoidAlgebra Lam (SignGroup b))) (hC : C = Mst.limit (ulimGA U hU)) :
    (C.map (φO b)).D2 ⊕ (C.map (φO b)).N → MonoidAlgebra OO (SignGroup b) := by
  subst hC
  exact (φO b) ∘ Mst.limitRow (ulimGA U hU)

/-- The transported limit class is a cycle. PROVED. -/
theorem cycleOf_hz (Mst : FamModels b) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)
    (C : FullPreComplex (MonoidAlgebra Lam (SignGroup b))) (hC : C = Mst.limit (ulimGA U hU)) :
    (C.map (φO b)).toFour.d1 *ᵥ cycleOf Mst U hU C hC = 0 := by
  subst hC
  exact FullPreComplex.map_hz _ (φO b) (Mst.limit_hz (ulimGA U hU))

/-- The transported limit functional is closed. PROVED. -/
theorem rowOf'_hlam (Mst : FamModels b) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)
    (C : FullPreComplex (MonoidAlgebra Lam (SignGroup b))) (hC : C = Mst.limit (ulimGA U hU)) :
    rowOf' Mst U hU C hC ᵥ* (C.map (φO b)).toFour.d1 = 0 := by
  subst hC
  exact FullPreComplex.map_hlam _ (φO b) (Mst.limit_hlam (ulimGA U hU))

/-- `evK x ∘ (Λ[G] → 𝒪[G]) = (Λ → Frac 𝒪) ∘ (sign evaluation on Λ[G])`. PROVED. -/
theorem evK_comp_φO (x : Addr b) :
    (evK (sgnChar x)).comp (φO b) =
      (algebraMap Lam (FractionRing OO)).comp (signEval (O := Lam) (sgnChar x)).toRingHom := by
  refine MonoidAlgebra.ringHom_ext (fun a => ?_) (fun g => ?_)
  · simp [evK, φO, signEval, IsScalarTower.algebraMap_apply Lam OO (FractionRing OO)]
  · simp [evK, φO, signEval, IsScalarTower.algebraMap_apply Lam OO (FractionRing OO)]

/-- **The sign evaluation of the clearing model at `x` is the scalar inner limit of the
`x`-specialised stage family models** (tex 4401–4451, 5394–5398), extended to `Frac 𝒪`. PROVED
(`signEval_limit`). -/
theorem cev3_limit (Mst : FamModels b) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)
    (C : FullPreComplex (MonoidAlgebra Lam (SignGroup b))) (hC : C = Mst.limit (ulimGA U hU))
    (x : Addr b) :
    Cev3 (C.map (φO b)) x =
      ((Mst.map fun i => (signEval (O := StageA i) (sgnChar x)).toRingHom).limit
        (ulimA U hU)).map (algebraMap Lam (FractionRing OO)) := by
  subst hC
  have h1 : Cev3 ((Mst.limit (ulimGA U hU)).map (φO b)) x =
      ((Mst.limit (ulimGA U hU)).map (signEval (O := Lam) (sgnChar x)).toRingHom).map
        (algebraMap Lam (FractionRing OO)) := by
    change ((Mst.limit (ulimGA U hU)).map (φO b)).map (evK (sgnChar x)) = _
    have e : ∀ {R₁ R₂ R₃ : Type} [CommRing R₁] [CommRing R₂] [CommRing R₃]
        (D : FullPreComplex R₁) (f : R₁ →+* R₂) (g : R₂ →+* R₃), (D.map f).map g = D.map (g.comp f) :=
      fun _ _ _ => rfl
    rw [e, e, evK_comp_φO]
  rw [h1, signEval_limit Mst U hU (sgnChar x)]

/-! ### The clearing data with the family model the inner limit -/

section Datum

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]

/-- **The actual clearing data at one final family, with the family model the inner limit of the
stage family models** (tex 5394–5426, 5509–5516): as `ActualAtL`, but the model `C` of the
identification is pinned to `lim_U C_i` (`Mst`, `hU`, `hC`) and `z`, `λ` are the limit class and
functional (not fields). Kind: definition. -/
structure ActualAtR (D : RCData ℓ) (C : TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ))
    (dK hK cE tK : ℕ) (F : Family)
    (Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q) (U : Ultrafilter ℕ) : Type 1 where
  S : Set (HeightOneSpectrum (𝓞 C.K))
  S' : Set (HeightOneSpectrum (𝓞 C.K))
  hS : S ⊆ S'
  [fN : Fintype (NewPlaces C.K S S')]
  [dN : DecidableEq (NewPlaces C.K S S')]
  /-- the full-condition identification with two conjugate new places over each prime -/
  M : Identification3Q2 C.K S S' hS F dK hK cE tK
  /-- the Frobenius data, read in the limit model -/
  fr : FrobDatumL C Ψ U M
  /-- the stage family models over `A_i[G]` with their classes and functionals -/
  Mst : FamModels F.b
  /-- `U` is nonprincipal -/
  hU : (U : Filter ℕ) ≤ cofinite
  /-- the model of the identification is the inner limit of the stage family models -/
  hC : M.C = Mst.limit (ulimGA U hU)
  /-- the scalars `v_q` of the correction -/
  vq : ℕ → MonoidAlgebra OO (SignGroup F.b)
  /-- the relative coordinate `u_rel` -/
  urel : Addr F.b → FractionRing OO
  /-- `ũ = η u_rel` with the universal correction `η` -/
  hη : ∀ (e : Addr F.b → ℕ) (g : Addr F.b → Lam), UTildeRep D F e g →
    ∀ x, uK (e x) (g x) = evK (sgnChar x) (etaOf F vq) * urel x
  /-- `u_rel` is the Knudsen–Mumford coordinate of the limit class and functional where
  `Δ_x ≠ 0` -/
  hrel : ∀ x : Addr F.b, evK (sgnChar x) M.toIdentification3.toIdentification.B.Δ ≠ 0 →
    urel x = kmCoord (Cev3 (M.C.map (φO F.b)) x).toFour
      (evK (sgnChar x) ∘ cycleOf Mst U hU M.C hC) (evK (sgnChar x) ∘ rowOf' Mst U hU M.C hC)
      (hzev3 (cycleOf_hz Mst U hU M.C hC) x) (hlamev3 (rowOf'_hlam Mst U hU M.C hC) x)
      (σFull M.C.m0 M.C.m1 M.C.m2 M.C.N)

attribute [instance] ActualAtR.fN ActualAtR.dN

/-- **`ActualAtL` from the clearing data with the inner-limit model** (PROVED): `z`, `λ` are the
limit class and functional. -/
def ActualAtR.toActualAtL {D : RCData ℓ} {C : TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)}
    {dK hK cE tK : ℕ}
    {F : Family} {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
    (X : ActualAtR D C dK hK cE tK F Ψ U) : ActualAtL D C dK hK cE tK F Ψ U where
  S := X.S
  S' := X.S'
  hS := X.hS
  M := X.M
  fr := X.fr
  z := cycleOf X.Mst U X.hU X.M.C X.hC
  lam := rowOf' X.Mst U X.hU X.M.C X.hC
  hz := cycleOf_hz X.Mst U X.hU X.M.C X.hC
  hlam := rowOf'_hlam X.Mst U X.hU X.M.C X.hC
  vq := X.vq
  urel := X.urel
  hη := X.hη
  hrel := X.hrel

/-- **`ActualAt` from the clearing data with the inner-limit model** (PROVED). -/
def ActualAtR.toActualAt {D : RCData ℓ} {C : TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)}
    {dK hK cE tK : ℕ}
    {F : Family} {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
    (X : ActualAtR D C dK hK cE tK F Ψ U) : ActualAt D C.K dK hK cE tK F :=
  X.toActualAtL.toActualAt

end Datum

end ZInQ.Contrib.OneProof.MsFamilySelmer
