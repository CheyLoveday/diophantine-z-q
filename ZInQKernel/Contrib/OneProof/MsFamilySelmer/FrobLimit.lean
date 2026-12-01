import ZInQKernel.Contrib.OneProof.GenuineSelmerB.FrobDischarge

/-!
# The local blocks of the limit family model, without a `Λ`-adic Galois character

Manuscript `diophantine_zq.tex`: Lemma `ex:limits-inner-limit` (tex 4441–4451: one fixed
nonprincipal ultrafilter gives a diagram over `Λ`; "every polynomial identity between the
matrices survives"), Lemma `ex:limits-fixed-field-budget` (tex 5394–5426: the retained family
model and its block `B₀ = A = diag(A_q)`; tex 5455–5463: `A_q` is the direct sum of the two
rank-two singular differentials at the conjugate graph places, with Frobenius scalars `1 + t` and
`(1 + t)⁻¹`, `E[2]` trivial), and tex 2740–2742 (the moving prime varies with the precision).

`FrobDatum` (`GenuineSelmerB/FrobDischarge.lean`) reads the local block of the model as the matrix of a Frobenius on
`𝕋 = Λ ⊗ T₂E(α)` for a `Λ`-adic Galois character `α` on one fixed support, with the hypothesis
that `α` at the Frobenius elements is the ultralimit of the stage characters. The manuscript's
family model is an ultralimit of stage models whose moving characters are ramified at moving
primes; it has no `Λ`-adic Galois character (`NoLambdaLift.lean`). Here the local block is read
as the manuscript does: the ultralimit of the stage blocks, each of which is the matrix of the
actual stage Frobenius.

* `ulimMat U A` (definition): the entrywise ultralimit of a sequence of `Λ`-matrices;
  `ulimMat_affine` (PROVED): `lim (c • 1 + 2 • E_i) = c • 1 + 2 • lim E_i`; `ulimHom_congr`,
  `ulimMat_congr` (PROVED): the limit depends only on `U`-many stages; `block_of_eventually`
  (PROVED): the model's local block from the stage blocks at `U`-many stages;
* `frobeniusBlocksOfLimit` (definition) with `frobeniusBlocksOfLimit_Φ`,
  `frobeniusBlocksOfLimit_A` (PROVED): the Frobenius blocks whose `Φ_v` is the ultralimit of
  stage matrices `c_v • 1 + 2 • E_{v,i}`; the congruence `Φ_v = (1 + t)^{ε_v} I₂ + 2E_v` is a
  theorem;
* `stageErr` (definition), `stage_reduction` and **`stage_frob_of_place`** (PROVED, from the stage
  congruences of the genuine moving character): at every positive stage `i`, a Frobenius lift at
  the orientation (resp. its conjugate) acts on the stage module by the reduction of
  `(1 + t)^{±1} • (1 + 2 • stageErr)`, i.e. the stage matrices entering the limit are the matrices
  of the actual stage Frobenius;
* `FrobDatumL` (definition): the Frobenius data of the clearing model with the local block the
  ultralimit of the stage blocks (`hmodel`), with no `Λ`-adic character and no `hlim`;
  **`FrobDatumL.hA`**, **`FrobDatumL.hΦ`**, **`FrobDatumL.hconjε`** (PROVED);
* `ActualAtL`, **`ActualAtL.toActualAt`** (PROVED): the actual clearing data with these Frobenius
  fields project to `ActualAt`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.MsFamilySelmer

open Matrix NumberField IsDedekindDomain Filter
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.ClearingComplex ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Manuscript.RC.SelmerComplex (GKS Gloc locMap NewPlaces)
open ZInQ.Manuscript.RC.CoefModules (CoefMod)
open ZInQ.Manuscript.RC.LambdaCoef (Lev HasFullTwoTorsion)
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Manuscript.RC.Limits (ulimHom ulim ulim_const ulimHom_apply)
open ZInQ.Manuscript.RC.Determinant (Lam OO SignGroup evK sgnChar uK)
open ZInQ.Contrib.OneProof.ClearingLeaf
open ZInQ.Contrib.OneProof.GenuineSelmerB
open scoped PowerSeries.WithPiTopology

/-! ### Entrywise ultralimits of `Λ`-matrices -/

/-- **The entrywise ultralimit of a sequence of `Λ`-matrices** (tex 4441–4451).
Kind: definition. -/
def ulimMat (U : Ultrafilter ℕ) {m n : Type} (A : ℕ → Matrix m n Lam) : Matrix m n Lam :=
  Matrix.of fun i j => ulimHom U (fun k => A k i j)

theorem ulimMat_apply (U : Ultrafilter ℕ) {m n : Type} (A : ℕ → Matrix m n Lam) (i : m) (j : n) :
    ulimMat U A i j = ulimHom U (fun k => A k i j) := rfl

/-- The ultralimit of a constant sequence. PROVED (`ulim_const`). -/
theorem ulimHom_const (U : Ultrafilter ℕ) (c : Lam) : ulimHom U (fun _ => c) = c := by
  rw [ulimHom_apply]; exact ulim_const U c

/-- **`lim (c • 1 + 2 • E_k) = c • 1 + 2 • lim E_k`** (PROVED: the ultralimit is a ring hom and
fixes constants). -/
theorem ulimMat_affine (U : Ultrafilter ℕ) {m : Type} [DecidableEq m] (c : Lam)
    (E : ℕ → Matrix m m Lam) :
    ulimMat U (fun k => c • (1 : Matrix m m Lam) + (2 : Lam) • E k) =
      c • (1 : Matrix m m Lam) + (2 : Lam) • ulimMat U E := by
  ext i j
  have h1 : (fun k => (c • (1 : Matrix m m Lam) + (2 : Lam) • E k) i j) =
      (fun _ => c * (1 : Matrix m m Lam) i j) + (fun _ => (2 : Lam)) * (fun k => E k i j) := by
    funext k; simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [ulimMat_apply, h1, map_add, map_mul, ulimHom_const, ulimHom_const]
  simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ulimMat_apply]

/-- **The ultralimit only depends on the values at `U`-many indices** (PROVED). -/
theorem ulimHom_congr (U : Ultrafilter ℕ) {x y : ℕ → Lam} (h : ∀ᶠ k in (U : Filter ℕ), x k = y k) :
    ulimHom U x = ulimHom U y := by
  rw [ulimHom_apply, ulimHom_apply, ulim, ulim]
  congr 1
  exact Ultrafilter.eq_of_le (Filter.map_congr h).le

/-- **The entrywise ultralimit only depends on the matrices at `U`-many indices** (PROVED). -/
theorem ulimMat_congr (U : Ultrafilter ℕ) {m n : Type} {A B : ℕ → Matrix m n Lam}
    (h : ∀ᶠ k in (U : Filter ℕ), A k = B k) : ulimMat U A = ulimMat U B := by
  refine Matrix.ext fun i j => ?_
  rw [ulimMat_apply, ulimMat_apply]
  exact ulimHom_congr U (h.mono fun k hk => by rw [hk])

/-- `lim (A_k − c • 1) = lim A_k − c • 1`. PROVED. -/
theorem ulimMat_sub_scalar (U : Ultrafilter ℕ) {m : Type} [DecidableEq m] (c : Lam)
    (A : ℕ → Matrix m m Lam) :
    ulimMat U (fun k => A k - c • (1 : Matrix m m Lam)) = ulimMat U A - c • 1 := by
  ext i j
  have h1 : (fun k => (A k - c • (1 : Matrix m m Lam)) i j) =
      (fun k => A k i j) - (fun _ => c * (1 : Matrix m m Lam) i j) := by
    funext k; simp [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [ulimMat_apply, h1, map_sub, ulimHom_const]
  simp [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, ulimMat_apply]

/-! ### Frobenius blocks from the limit of the stage Frobenius matrices -/

/-- **The Frobenius blocks of the limit model** (tex 5394–5426, 5455–5463): `Φ_v` is the
ultralimit of the stage Frobenius matrices `(1 + t)^{ε_v} • 1 + 2 • E_{v,k}`. Kind: definition. -/
def frobeniusBlocksOfLimit (U : Ultrafilter ℕ) {Qn : Type} (ε : Qn → ℤ)
    (hε : ∀ v, ε v = 1 ∨ ε v = -1) (E : ℕ → Qn → Matrix (Fin 2) (Fin 2) Lam) (qq : Qn → ℕ)
    (qq_odd : ∀ v, Odd (qq v)) : FrobeniusBlocks Qn where
  ε := ε
  hε := hε
  Φ v := ulimMat U (fun k => ((uLam ^ ε v : Lamˣ) : Lam) • (1 : Matrix (Fin 2) (Fin 2) Lam) +
    (2 : Lam) • E k v)
  E v := ulimMat U (fun k => E k v)
  hΦ v := ulimMat_affine U _ (fun k => E k v)
  qq := qq
  qq_odd := qq_odd

/-- `Φ_v` of the limit blocks is the ultralimit of the stage Frobenius matrices (PROVED, `rfl`). -/
theorem frobeniusBlocksOfLimit_Φ (U : Ultrafilter ℕ) {Qn : Type} (ε : Qn → ℤ)
    (hε : ∀ v, ε v = 1 ∨ ε v = -1) (E : ℕ → Qn → Matrix (Fin 2) (Fin 2) Lam) (qq : Qn → ℕ)
    (qq_odd : ∀ v, Odd (qq v)) (v : Qn) :
    (frobeniusBlocksOfLimit U ε hε E qq qq_odd).Φ v =
      ulimMat U (fun k => ((uLam ^ ε v : Lamˣ) : Lam) • (1 : Matrix (Fin 2) (Fin 2) Lam) +
        (2 : Lam) • E k v) := rfl

/-- **The local block of the limit blocks is the ultralimit of the stage local blocks**
`Φ_{v,k} − q_v` (PROVED). -/
theorem frobeniusBlocksOfLimit_A (U : Ultrafilter ℕ) {Qn : Type} (ε : Qn → ℤ)
    (hε : ∀ v, ε v = 1 ∨ ε v = -1) (E : ℕ → Qn → Matrix (Fin 2) (Fin 2) Lam) (qq : Qn → ℕ)
    (qq_odd : ∀ v, Odd (qq v)) (v : Qn) :
    (frobeniusBlocksOfLimit U ε hε E qq qq_odd).A v =
      ulimMat U (fun k => ((uLam ^ ε v : Lamˣ) : Lam) • (1 : Matrix (Fin 2) (Fin 2) Lam) +
        (2 : Lam) • E k v - ((qq v : ℕ) : Lam) • 1) := by
  rw [ulimMat_sub_scalar]
  rfl

/-- **The local block of the limit model from the stage blocks** (tex 5394–5426, 5455–5463): if
the local block `A_v` of the model is the ultralimit of stage blocks `A_{v,k}`, and at `U`-many
stages `A_{v,k} = c_v (I₂ + 2E_{v,k}) − q_v`, then `A_v` is the ultralimit of the latter.
PROVED (`ulimMat_congr`). -/
theorem block_of_eventually (U : Ultrafilter ℕ) (A : Matrix (Fin 2) (Fin 2) Lam)
    (Ast : ℕ → Matrix (Fin 2) (Fin 2) Lam) (hA : A = ulimMat U Ast) (c : Lam)
    (E : ℕ → Matrix (Fin 2) (Fin 2) Lam) (q : ℕ)
    (hst : ∀ᶠ k in (U : Filter ℕ),
      Ast k = c • ((1 : Matrix (Fin 2) (Fin 2) Lam) + (2 : Lam) • E k) - ((q : ℕ) : Lam) • 1) :
    A = ulimMat U (fun k => c • ((1 : Matrix (Fin 2) (Fin 2) Lam) + (2 : Lam) • E k) -
      ((q : ℕ) : Lam) • 1) := by
  rw [hA]
  exact ulimMat_congr U hst

/-! ### The stage Frobenius matrices -/

section Stage

variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} {Q : Finset ℕ}
  {W : WeierstrassCurve K} [W.IsElliptic]

/-- **The stage error matrix of a Frobenius element, over `Λ`**: the `ℤ₂`-matrix `E` with
`σ = I₂ + 2E` on `T₂E` (`tateErr`), embedded in `Λ`. Kind: definition. -/
def stageErr {S : Set (HeightOneSpectrum (𝓞 K))} [HasFullTwoTorsion K S W] (σ : GKS K S)
    (hσ : ∀ P : Lev K S W 1, σ • P = P) : Matrix (Fin 2) (Fin 2) Lam :=
  (tateErr σ hσ).map PowerSeries.C

/-- **The reduction of `c • (1 + 2 • stageErr)` to the stage `i` is `c̄ • (I₂ + 2E)`**
(PROVED). -/
theorem stage_reduction {S : Set (HeightOneSpectrum (𝓞 K))} [HasFullTwoTorsion K S W]
    (σ : GKS K S) (hσ : ∀ P : Lev K S W 1, σ • P = P) (i : ℕ) (c : Lam) :
    (c • ((1 : Matrix (Fin 2) (Fin 2) Lam) + (2 : Lam) • stageErr σ hσ)).map (stageMk i) =
      stageMk i c • (1 + (2 : ℤ_[2]) • tateErr σ hσ).map (stageC i) := by
  ext a b
  simp only [stageErr, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, stageC, RingHom.coe_comp, Function.comp_apply, map_add, map_mul]
  split_ifs <;> simp [map_ofNat]

/-- **The stage congruence at a new place** (tex 5239–5246, 5456–5458): at every positive stage
`i`, an arithmetic Frobenius lift at the orientation `𝔭_{o(q)}` (`pos = true`) or its conjugate
(`pos = false`) acts on the stage module of the genuine moving character by the reduction of
`(1 + t)^{±1} • (1 + 2 • stageErr)`. PROVED from `stage_frob_orient_ecurve`,
`stage_frob_orientBar_ecurve`. -/
theorem stage_frob_of_place [(Ecurve ℓ).IsElliptic] (Ψ : GenuineFamilyMovingCharacter K ℓ Q)
    {i : ℕ} (hi : 0 < i)
    [HasFullTwoTorsion K (Ψ.C.Sr (Ψ.r i)) ((Ecurve ℓ).baseChange K)] {q : ℕ} (hq : q ∈ Q)
    (pos : Bool) {p : HeightOneSpectrum (𝓞 K)}
    (hp : p = if pos then Ψ.C.𝔭 (Ψ.o q) else Ψ.C.𝔭bar (Ψ.o q)) (φ : Gloc K p)
    (hφ : TauCeti.IsArithFrobeniusLift (p.adicCompletion K) φ)
    (x : CoefMod (Acoef i) (stageChar Ψ i)
      (Lev K (Ψ.C.Sr (Ψ.r i)) ((Ecurve ℓ).baseChange K) i)) :
    stageCoords i (stageChar Ψ i) (locMap K (Ψ.C.Sr (Ψ.r i)) p φ • x) =
      Matrix.toLin' ((((uLam ^ (if pos then (1 : ℤ) else -1) : Lamˣ) : Lam) •
          ((1 : Matrix (Fin 2) (Fin 2) Lam) + (2 : Lam) •
          stageErr (locMap K (Ψ.C.Sr (Ψ.r i)) p φ) (fix2_ecurve (ℓ := ℓ) _))).map (stageMk i))
        (stageCoords i (stageChar Ψ i) x) := by
  rw [stage_reduction]
  cases pos with
  | true =>
    simp only [↓reduceIte] at hp ⊢
    subst hp
    rw [zpow_one]
    exact stage_frob_orient_ecurve Ψ hi hq φ hφ x
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hp ⊢
    subst hp
    rw [_root_.zpow_neg_one]
    exact stage_frob_orientBar_ecurve Ψ hi hq φ hφ x

end Stage

/-! ### The Frobenius data of the clearing model, read in the limit -/

section Datum

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic]

/-- **The Frobenius data at the new places of one family, read in the limit model**
(tex 5239–5247, 5394–5426, 5455–5463), over the fixed coefficient datum `C`, ultrafilter `U` and
genuine moving character `Ψ`, for a full-condition identification `M` over `K = C.K`. Fields:
* `pos`, `hpos`: each new place is the orientation `𝔭_{o(q)}` (`true`) or its conjugate
  `𝔭̄_{o(q)}` (`false`) above its prime `q`;
* `φ`, `hφ`: an arithmetic Frobenius lift at each new place;
* `hU`: `U` is nonprincipal;
* `full`: `E[2^∞]` is rational over `K_{S_{r_i}}` at every stage (as `StagedPresentation.full`);
* `eι`, `hmodel`: the local block of the model at `v` is the ultralimit of the stage blocks
  `(1 + t)^{ε_v} (I₂ + 2E_{v,i}) − q_v`, whose Frobenius parts are the matrices of the actual stage
  Frobenius (`stage_frob_of_place`);
* `hdq`, `hv`, `qq_odd`, `hconj`: as in `FrobDatum`.
There is no `Λ`-adic Galois character and no `hlim`. Kind: definition (named inputs). -/
structure FrobDatumL (C : TateCoef (Ecurve ℓ)) {F : Family}
    (Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q) (U : Ultrafilter ℕ)
    {S S' : Set (HeightOneSpectrum (𝓞 C.K))} {hS : S ⊆ S'} [Fintype (NewPlaces C.K S S')]
    [DecidableEq (NewPlaces C.K S S')] {dK hK cE tK : ℕ}
    (M : Identification3Q2 C.K S S' hS F dK hK cE tK) : Type 1 where
  /-- orientation (`true`) or conjugate (`false`) -/
  pos : NewPlaces C.K S S' → Bool
  /-- each new place is the orientation or its conjugate above its prime -/
  hpos : ∀ v : NewPlaces C.K S S',
    v.1 = if pos v then Ψ.C.𝔭 (Ψ.o (M.below v)) else Ψ.C.𝔭bar (Ψ.o (M.below v))
  /-- an arithmetic Frobenius lift at each new place -/
  φ : ∀ v : NewPlaces C.K S S', Gloc C.K v.1
  /-- it is a Frobenius lift -/
  hφ : ∀ v : NewPlaces C.K S S', TauCeti.IsArithFrobeniusLift (v.1.adicCompletion C.K) (φ v)
  /-- `U` is nonprincipal -/
  hU : (U : Filter ℕ) ≤ cofinite
  /-- `E[2^∞]` is rational over the stage supports -/
  full : ∀ i, HasFullTwoTorsion C.K (Ψ.C.Sr (Ψ.r i)) ((Ecurve ℓ).baseChange C.K)
  /-- the block index is the rank-two index -/
  eι : M.ιn ≃ Fin 2
  /-- the local block of the model is the ultralimit of the stage blocks -/
  hmodel : ∀ v : NewPlaces C.K S S', (M.A v).submatrix eι.symm eι.symm =
    ulimMat U (fun i => ((uLam ^ (if pos v then (1 : ℤ) else -1) : Lamˣ) : Lam) •
      ((1 : Matrix (Fin 2) (Fin 2) Lam) +
      (2 : Lam) • @stageErr C.K _ _ ((Ecurve ℓ).baseChange C.K) _ _ (full i)
        (locMap C.K (Ψ.C.Sr (Ψ.r i)) v.1 (φ v)) (@fix2_ecurve ℓ _ C.K _ _ _ (full i) _)) -
      ((M.qq v : ℕ) : Lam) • 1)
  /-- the model's local exponent -/
  hdq : ∀ v : NewPlaces C.K S S', M.dq v = 2
  /-- the model's local unit -/
  hv : ∀ v : NewPlaces C.K S S', M.v v = uLam ^ ((if pos v then (1 : ℤ) else -1) - 1)
  /-- odd residue cardinalities -/
  qq_odd : ∀ v : NewPlaces C.K S S', Odd (M.qq v)
  /-- the two new places above one prime are `w` and `w̄` -/
  hconj : ∀ v w : NewPlaces C.K S S', M.below v = M.below w → v ≠ w → pos w = !pos v

namespace FrobDatumL

variable {C : TateCoef (Ecurve ℓ)} {F : Family} {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q}
  {U : Ultrafilter ℕ} {S S' : Set (HeightOneSpectrum (𝓞 C.K))} {hS : S ⊆ S'}
  [Fintype (NewPlaces C.K S S')] [DecidableEq (NewPlaces C.K S S')] {dK hK cE tK : ℕ}
  {M : Identification3Q2 C.K S S' hS F dK hK cE tK} (X : FrobDatumL C Ψ U M)

/-- The exponent `ε_v = ±1` (tex 5239–5247). Kind: definition. -/
def ε (v : NewPlaces C.K S S') : ℤ := if X.pos v then 1 else -1

theorem hε (v : NewPlaces C.K S S') : X.ε v = 1 ∨ X.ε v = -1 := by
  unfold ε
  cases X.pos v <;> simp

/-- The stage error matrices `(1 + t)^{ε_v} E_{v,i}` of the Frobenius elements.
Kind: definition. -/
def E (i : ℕ) (v : NewPlaces C.K S S') : Matrix (Fin 2) (Fin 2) Lam :=
  ((uLam ^ X.ε v : Lamˣ) : Lam) • @stageErr C.K _ _ ((Ecurve ℓ).baseChange C.K) _ _ (X.full i)
    (locMap C.K (Ψ.C.Sr (Ψ.r i)) v.1 (X.φ v)) (@fix2_ecurve ℓ _ C.K _ _ _ (X.full i) _)

/-- **The Frobenius blocks of the model: the limit of the stage Frobenius matrices.**
Kind: definition. -/
def blocks : FrobeniusBlocks (NewPlaces C.K S S') :=
  frobeniusBlocksOfLimit U X.ε X.hε X.E (fun v => M.qq v) X.qq_odd

/-- **The model's local block is `Φ_v − q_v` for the limit Frobenius blocks** (PROVED from
`hmodel`). -/
theorem hA (v : NewPlaces C.K S S') :
    (M.A v).submatrix X.eι.symm X.eι.symm = X.blocks.A v := by
  rw [X.hmodel v, blocks, frobeniusBlocksOfLimit_A]
  congr 1
  funext i
  simp only [E, ε, smul_add, smul_comm (2 : Lam)]

/-- **The Frobenius congruence of the limit blocks** `Φ_v = (1 + t)^{ε_v} I₂ + 2E_v`
(tex 5239–5246). PROVED. -/
theorem hΦ (v : NewPlaces C.K S S') :
    X.blocks.Φ v = ((uLam ^ X.ε v : Lamˣ) : Lam) • (1 : Matrix (Fin 2) (Fin 2) Lam) +
      (2 : Lam) • X.blocks.E v :=
  X.blocks.hΦ v

/-- **The two new places above one prime carry opposite exponents** (tex 5456–5458). PROVED. -/
theorem hconjε (v w : NewPlaces C.K S S') (hb : M.below v = M.below w) (hvw : v ≠ w) :
    X.blocks.ε w = -X.blocks.ε v := by
  change X.ε w = -X.ε v
  unfold ε
  rw [X.hconj v w hb hvw]
  cases X.pos v <;> simp

end FrobDatumL

/-- **The actual clearing data at one final family with the Frobenius blocks read in the limit
model**: as `ActualAtG` with `FrobDatumL` in place of `FrobDatum`. Kind: definition. -/
structure ActualAtL (D : RCData ℓ) (C : TateCoef (Ecurve ℓ)) (dK hK cE tK : ℕ) (F : Family)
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
  /-- the cycle and the functional of the pre-cancellation complex -/
  z : (M.C.map (φO F.b)).D1 ⊕ (M.C.map (φO F.b)).N → MonoidAlgebra OO (SignGroup F.b)
  lam : (M.C.map (φO F.b)).D2 ⊕ (M.C.map (φO F.b)).N → MonoidAlgebra OO (SignGroup F.b)
  hz : (M.C.map (φO F.b)).toFour.d1 *ᵥ z = 0
  hlam : lam ᵥ* (M.C.map (φO F.b)).toFour.d1 = 0
  /-- the scalars `v_q` of the correction -/
  vq : ℕ → MonoidAlgebra OO (SignGroup F.b)
  /-- the relative coordinate `u_rel` -/
  urel : Addr F.b → FractionRing OO
  /-- `ũ = η u_rel` with the universal correction `η` -/
  hη : ∀ (e : Addr F.b → ℕ) (g : Addr F.b → Lam), UTildeRep D F e g →
    ∀ x, uK (e x) (g x) = evK (sgnChar x) (etaOf F vq) * urel x
  /-- `u_rel` is the Knudsen–Mumford coordinate of `[z] ⊗ [λ]` where `Δ_x ≠ 0` -/
  hrel : ∀ x : Addr F.b, evK (sgnChar x) M.toIdentification3.toIdentification.B.Δ ≠ 0 →
    urel x = kmCoord (Cev3 (M.C.map (φO F.b)) x).toFour (evK (sgnChar x) ∘ z)
      (evK (sgnChar x) ∘ lam) (hzev3 hz x) (hlamev3 hlam x)
      (σFull M.C.m0 M.C.m1 M.C.m2 M.C.N)

attribute [instance] ActualAtL.fN ActualAtL.dN

/-- **`ActualAt` from the Frobenius data read in the limit** (PROVED). -/
def ActualAtL.toActualAt {D : RCData ℓ} {C : TateCoef (Ecurve ℓ)} {dK hK cE tK : ℕ}
    {F : Family} {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
    (X : ActualAtL D C dK hK cE tK F Ψ U) : ActualAt D C.K dK hK cE tK F where
  S := X.S
  S' := X.S'
  hS := X.hS
  M := X.M
  L := X.fr.blocks
  eι := X.fr.eι
  hA := X.fr.hA
  hdq := X.fr.hdq
  hv := X.fr.hv
  hqq _ := rfl
  hconj := X.fr.hconjε
  z := X.z
  lam := X.lam
  hz := X.hz
  hlam := X.hlam
  vq := X.vq
  urel := X.urel
  hη := X.hη
  hrel := X.hrel

end Datum

end ZInQ.Contrib.OneProof.MsFamilySelmer
