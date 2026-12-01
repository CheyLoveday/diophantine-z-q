import ZInQKernel.Contrib.OneProof.Ms3Switches.NqChain
import ZInQKernel.Contrib.OneProof.Ms3Switches.Signs

/-!
# The quadratic switching configurations of Proposition 9.6, built from the actual objects

Manuscript `diophantine_zq.tex`, Proposition `ex:limits-uniform-lower-bound`, the quadratic case
(tex 5004–5136), with the switch of Lemma `ex:limits-derivative-switch` (tex 4834–4933).

At `𝔭 = (t)` or `(t + 2)` the actual conjugation `τ` acts on the configurations: "The action
`c^τ(g) = J c(τ⁻¹ g τ)` on cocycles gives a `k`-linear involution on cohomology" (tex 5016–5018),
by `J` on the finite plane and by `−J` on the singular plane of a new inert derivative prime
(tex 5034–5040). Here a configuration carries the action of `τ` on its limit model in degrees zero
to two (`QCfg`), and its sign dimensions are DEFINED from it: `QCfg.sp`, `QCfg.sm` are the `±`-parts
of `H¹` of the fibre (`h1Sign`). Then:

* **`QCfg.sign_sum`** (PROVED): `sp + sm` is the fibre dimension of the stage, from the vanishing
  of the fibre `H⁰` (`h1Sign_add`, `LimCfg.fiberDim_add`);
* the switched configuration carries the limit action `τ¹ ⊕ (−J)` of the retained transport data
  on `C_S` (`switchedConj`, PROVED identities), so the sign links of the new configuration are
  PROVED (`h1Sign_cxS`): `sp c' = h1SSign`, `sm c' = h1SSign`;
* the sign links of the old configuration are PROVED from the equivariance of the retained
  comparison `HF` in degree one (`htpy_h1Sign_eq`, `h1Sign_cxF`);
* the start's action, its vanishing fibre `H⁰` (`StartConj`), the transport data, detection of
  the prescribed signs, `QData.h0` and the derivative class are the remaining inputs `QLeaves`
  (see the docstrings of the fields for tags and tex lines);
* **`qStep`** (PROVED): one switch of the process, with the sign links and the detection of the
  mixed and single cases; the chain itself is `QLeaves.chain` (`Configs`).

Kinds: definitions and PROVED.
-/

noncomputable section

open NumberField IsDedekindDomain Matrix Module

namespace ZInQ.Contrib.OneProof.Ms3Switches

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Contrib.CloudB3RC53.UniformSwitch (TwoTermStage CoordStep toFracAt)
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.Ms2Switches
open ZInQ.Manuscript.RC.SelmerComplex
open CategoryTheory ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Contrib.OneProof.MsProp96 (actualStartStage fcMap fcMap_hz fcMap_hlam)
open scoped PowerSeries.WithPiTopology

attribute [local instance] Classical.propDecidable

/-! ### Signs under the opposite orientation -/

section Orient

variable {k : Type*} [Field k] {ι0 ι1 ι2 ι3 : Type*} [Fintype ι0] [Fintype ι1] [Fintype ι2]
  [Fintype ι3] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]

theorem signPart_neg {V : Type*} [AddCommGroup V] [Module k V] (σ : V →ₗ[k] V) (δ : k)
    (W : Submodule k V) : signPart (-σ) δ W = signPart σ (-δ) W := by
  ext x
  rw [mem_signPart, mem_signPart, LinearMap.neg_apply, neg_smul, neg_eq_iff_eq_neg]

omit [Fintype ι3] [DecidableEq ι0] [DecidableEq ι2] [DecidableEq ι3] in
/-- Reversing the orientation of the involution exchanges the signs. Kind: PROVED. -/
theorem h1Sign_neg (C : FourCx k ι0 ι1 ι2 ι3) (τ1 : Matrix ι1 ι1 k) (δ : k) :
    h1Sign C (-τ1) δ = h1Sign C τ1 (-δ) := by
  unfold h1Sign
  rw [show (-τ1).mulVecLin = -τ1.mulVecLin from by ext; simp, signPart_neg,
    signPart_neg]

/-- The orientation `b` of an involution. Kind: definition. -/
def orient {n : Type*} (b : Bool) (τ : Matrix n n Lambda) : Matrix n n Lambda :=
  if b then τ else -τ

end Orient

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ Filter.cofinite} {h28 : ZInQ.Manuscript.RC.Limits.MilneADT_I_2_8}
  {hI : ZInQ.Manuscript.RC.Local.IwasawaGenerators}
  (A : AddressPackage C D F x Ψ U hU h28 hI)
  (P : Ideal Lambda) [P.IsPrime] (hP : P.height = 1) (Tc : Finset A.P.ι)

/-- **A quadratic configuration**: a limit model, the earlier derivative places, the action of the
conjugation on the model in degrees zero to two (an involution compatible with the differentials),
and the vanishing of the fibre `H⁰` (tex 4766–4776, 5016–5022). Kind: definition (data). -/
structure QCfg where
  L : LimCfg
  V : ℕ → Finset (HeightOneSpectrum (𝓞 C.K))
  τ0 : Matrix L.ι0 L.ι0 Lambda
  τ1 : Matrix L.ι1 L.ι1 Lambda
  τ2 : Matrix L.ι2 L.ι2 Lambda
  h11 : τ1 * τ1 = 1
  h0 : τ1 * L.C.d0 = L.C.d0 * τ0
  h1 : τ2 * L.C.d1 = L.C.d1 * τ1
  hH0 : LinearMap.ker (L.C.d0.map (toRes P)).mulVecLin = ⊥

namespace QCfg

variable {A P}

/-- **The `+`-dimension of the fibre `H¹`** of a configuration. Kind: definition. -/
def sp (c : QCfg (C := C) P) : ℕ := h1Sign (fcMap c.L.C (toRes P)) (c.τ1.map (toRes P)) 1

/-- **The `−`-dimension of the fibre `H¹`** of a configuration. Kind: definition. -/
def sm (c : QCfg (C := C) P) : ℕ := h1Sign (fcMap c.L.C (toRes P)) (c.τ1.map (toRes P)) (-1)

omit [(Ecurve ℓ).IsElliptic] in
/-- **The sign dimensions add up to the fibre dimension** (tex 5022–5026, `2 ≠ 0` at
`𝔭 ≠ (2)`). Kind: PROVED. -/
theorem sign_sum (h2 : P ≠ Ideal.span {2}) (c : QCfg (C := C) P) :
    c.sp + c.sm = (c.L.stage P hP).fiberDim (resAt P) := by
  have h2k : (2 : ResAt P) ≠ 0 := two_ne_zero_residue P hP h2
  have e := h1Sign_add h2k (fcMap c.L.C (toRes P)) (c.τ0.map (toRes P)) (c.τ1.map (toRes P))
    (c.τ2.map (toRes P))
    (by rw [← Matrix.map_mul, c.h11, Matrix.map_one _ (map_zero _) (map_one _)])
    (by simp only [fcMap]; rw [← Matrix.map_mul, ← Matrix.map_mul, c.h0])
    (by simp only [fcMap]; rw [← Matrix.map_mul, ← Matrix.map_mul, c.h1])
  have hf := c.L.fiberDim_add P hP
  have hh : finrank (ResAt P) (LinearMap.ker (c.L.C.d0.map (toRes P)).mulVecLin) = 0 := by
    rw [c.hH0, finrank_bot]
  have e' : h1Sign (fcMap c.L.C (toRes P)) (c.τ1.map (toRes P)) 1 +
      h1Sign (fcMap c.L.C (toRes P)) (c.τ1.map (toRes P)) (-1) =
      finrank (ResAt P) (LinearMap.ker (c.L.C.d1.map (toRes P)).mulVecLin) -
        finrank (ResAt P) (LinearMap.range (c.L.C.d0.map (toRes P)).mulVecLin) := e
  unfold sp sm
  omega

end QCfg

/-! ### The switched configuration's action -/

section Switched

variable {A P}
variable {Tc} {V : ℕ → Finset (HeightOneSpectrum (𝓞 C.K))} {v : ℕ → HeightOneSpectrum (𝓞 C.K)}

/-- The limit transport data of a switch. Kind: definition. -/
abbrev limT {X : TiedAt A Tc V v} (T : ℕ → InvData Lambda X.ι0 X.ι1 X.ι2 X.ι3) :
    InvData Lambda X.ι0 X.ι1 X.ι2 X.ι3 :=
  InvData.ulim U T

theorem limT_holds {X : TiedAt A Tc V v} (T : ℕ → InvData Lambda X.ι0 X.ι1 X.ι2 X.ι3)
    (hT : ∀ᶠ i in (U : Filter ℕ),
      (T i).HoldsMod (ZInQ.Manuscript.RC.Limits.stageIdeal i) (X.Dst i)) :
    (limT T).Holds X.lim :=
  InvData.holds_ulim ZInQ.Manuscript.RC.Limits.stageIdeal_tendsToZero hU X.Dst T hT

/-- The action `τ¹ ⊕ (−J)` on the degree-one term `B¹ ⊕ S` of `C_S` (tex 5034–5040).
Kind: definition. -/
abbrev sigS {X : TiedAt A Tc V v} (T : InvData Lambda X.ι0 X.ι1 X.ι2 X.ι3) :
    Matrix (X.ι1 ⊕ Fin 2) (X.ι1 ⊕ Fin 2) Lambda :=
  fromBlocks T.τ1 0 0 (-T.J)

/-- The action `τ¹ ⊕ J` on the degree-one term `B¹ ⊕ F` of `C_F`. Kind: definition. -/
abbrev sigF {X : TiedAt A Tc V v} (T : InvData Lambda X.ι0 X.ι1 X.ι2 X.ι3) :
    Matrix (X.ι1 ⊕ Fin 2) (X.ι1 ⊕ Fin 2) Lambda :=
  fromBlocks T.τ1 0 0 T.J

theorem sigS_sq {X : TiedAt A Tc V v} {T : InvData Lambda X.ι0 X.ι1 X.ι2 X.ι3} (h : T.Holds X.lim) :
    sigS T * sigS T = 1 := by
  rw [sigS, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.neg_mul,
    Matrix.mul_neg, neg_neg, sub_eq_zero.1 h.sq1, sub_eq_zero.1 h.sqJ, neg_zero, fromBlocks_one]

theorem sigS_d0 {X : TiedAt A Tc V v} {T : InvData Lambda X.ι0 X.ι1 X.ι2 X.ι3} (h : T.Holds X.lim) :
    sigS T * X.cxS.d0 = X.cxS.d0 * T.τ0 := by
  simp only [sigS, SwData.cxS, fromBlocks_mul_fromRows, Matrix.zero_mul, add_zero,
    Matrix.mul_zero, fromRows_mul, sub_eq_zero.1 h.c0]

theorem sigS_d1 {X : TiedAt A Tc V v} {T : InvData Lambda X.ι0 X.ι1 X.ι2 X.ι3} (h : T.Holds X.lim) :
    T.τ2 * X.cxS.d1 = X.cxS.d1 * sigS T := by
  simp only [sigS, SwData.cxS, mul_fromCols, fromCols_mul_fromBlocks, Matrix.mul_zero, add_zero,
    zero_add, Matrix.mul_neg, sub_eq_zero.1 h.c1, eq_neg_of_add_eq_zero_left h.cS]

theorem ker_cxS_d0 {X : TiedAt A Tc V v}
    (h0 : LinearMap.ker ((X.lim.map (toRes P)).e0.mulVecLin) = ⊥) :
    LinearMap.ker (X.cxS.d0.map (toRes P)).mulVecLin = ⊥ := by
  have e : X.cxS.d0.map (toRes P) =
      fromRows ((X.lim.map (toRes P)).e0) (0 : Matrix (Fin 2) X.ι0 (ResAt P)) := by
    ext (i | i) j <;> simp [SwData.cxS, SwData.map]
  rw [e, ker_fromRows_zero]
  exact h0

/-- **The switched configuration**, with the limit action `τ¹ ⊕ (−J)` of the transport data on its
model `C_S`. Kind: definition. -/
def switchedConj {X : TiedAt A Tc V v} {zF : Fin 2 → Lambda} (N : NewCfg X zF)
    (T : ℕ → InvData Lambda X.ι0 X.ι1 X.ι2 X.ι3)
    (hT : ∀ᶠ i in (U : Filter ℕ),
      (T i).HoldsMod (ZInQ.Manuscript.RC.Limits.stageIdeal i) (X.Dst i))
    (h0 : LinearMap.ker ((X.lim.map (toRes P)).e0.mulVecLin) = ⊥)
    (V' : ℕ → Finset (HeightOneSpectrum (𝓞 C.K))) : QCfg (C := C) P where
  L := N.toLim
  V := V'
  τ0 := (limT T).τ0
  τ1 := sigS (limT T)
  τ2 := (limT T).τ2
  h11 := sigS_sq (limT_holds T hT)
  h0 := sigS_d0 (limT_holds T hT)
  h1 := sigS_d1 (limT_holds T hT)
  hH0 := ker_cxS_d0 h0

end Switched

/-! ### Comparing sign dimensions with the fibre of the limit diagram -/

section Compare

variable {k : Type*} [Field k] {ι0 ι1 ι2 ι3 : Type*} [Fintype ι0] [Fintype ι1] [Fintype ι2]
  [Fintype ι3] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]

omit [Fintype ι3] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3] in
theorem h1Sign_congr {C C' : FourCx k ι0 ι1 ι2 ι3} (h0 : C.d0 = C'.d0) (h1 : C.d1 = C'.d1)
    (τ1 : Matrix ι1 ι1 k) (δ : k) : h1Sign C τ1 δ = h1Sign C' τ1 δ := by
  unfold h1Sign; rw [h0, h1]

variable {R : Type*} [CommRing R] (f : R →+* k)

omit [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι3] in
theorem cxS_map (D : SwData R ι0 ι1 ι2 ι3) (h : D.Holds) :
    (fcMap (D.cxS h) f).d0 = ((D.map f).cxS (SwData.holds_map f h)).d0 ∧
      (fcMap (D.cxS h) f).d1 = ((D.map f).cxS (SwData.holds_map f h)).d1 := by
  refine ⟨?_, ?_⟩
  · ext (i | i) j <;> simp [fcMap, SwData.cxS, SwData.map]
  · ext i (j | j) <;> simp [fcMap, SwData.cxS, SwData.map]

omit [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι3] in
theorem cxF_map (D : SwData R ι0 ι1 ι2 ι3) (h : D.Holds) :
    (fcMap (D.cxF h) f).d0 = ((D.map f).cxF (SwData.holds_map f h)).d0 ∧
      (fcMap (D.cxF h) f).d1 = ((D.map f).cxF (SwData.holds_map f h)).d1 := by
  refine ⟨?_, ?_⟩
  · ext (i | i) j <;> simp [fcMap, SwData.cxF, SwData.map]
  · ext i (j | j) <;> simp [fcMap, SwData.cxF, SwData.map]

omit [Fintype ι1] [DecidableEq ι1] in
theorem fromBlocks_map' {n : Type*} (A : Matrix ι1 ι1 R) (B : Matrix n n R) :
    (fromBlocks A 0 0 B).map f = fromBlocks (A.map f) 0 0 (B.map f) := by
  ext (i | i) (j | j) <;> simp

end Compare

/-! ### The process -/

variable {A P}

/-- **The action of the conjugation on the start configuration** (tex 5010–5022): an involution
of the package's limit model of `C_∅` compatible with its differentials, and the vanishing of the
fibre `H⁰` (tex 4766–4776, scalar-inertia vanishing). Kind: definition (data). -/
structure StartConj (hne : A.uPrimG ≠ 0) where
  τ0 : Matrix (startCfg A hne).ι0 (startCfg A hne).ι0 Lambda
  τ1 : Matrix (startCfg A hne).ι1 (startCfg A hne).ι1 Lambda
  τ2 : Matrix (startCfg A hne).ι2 (startCfg A hne).ι2 Lambda
  h11 : τ1 * τ1 = 1
  h0 : τ1 * (startCfg A hne).C.d0 = (startCfg A hne).C.d0 * τ0
  h1 : τ2 * (startCfg A hne).C.d1 = (startCfg A hne).C.d1 * τ1
  hH0 : LinearMap.ker ((startCfg A hne).C.d0.map (toRes P)).mulVecLin = ⊥

/-- The start configuration with its conjugation. Kind: definition. -/
def StartConj.cfg {hne : A.uPrimG ≠ 0} (S : StartConj (P := P) hne) : QCfg (C := C) P where
  L := startCfg A hne
  V := fun _ => ∅
  τ0 := S.τ0
  τ1 := S.τ1
  τ2 := S.τ2
  h11 := S.h11
  h0 := S.h0
  h1 := S.h1
  hH0 := S.hH0

/-- **The configurations reached by the quadratic process** (tex 5004–5158): the start, or a
switch from a reached configuration at new inert places realizing the Chebotarev choice, with tied
data, transport data of the orientation `b`, the comparison `HF` equivariant in degree one, the
vanishing fibre `H⁰`, and the new configuration with the derivative class. Kind: definition. -/
inductive QReach {hne : A.uPrimG ≠ 0} (S : StartConj (P := P) hne) : QCfg (C := C) P → Prop
  | start : QReach S S.cfg
  | step {c : QCfg (C := C) P} (hc : QReach S c) (v : ℕ → HeightOneSpectrum (𝓞 C.K))
      (hv : ∀ s, v s ∉ A.P.S s ∪ (c.V s : Set (HeightOneSpectrum (𝓞 C.K))))
      (hin : ∀ s, IsInertPlace (v s)) (X : TiedAt A Tc c.V v) (b : Bool)
      (T : ℕ → InvData Lambda X.ι0 X.ι1 X.ι2 X.ι3)
      (hT : ∀ᶠ i in (U : Filter ℕ),
        (T i).HoldsMod (ZInQ.Manuscript.RC.Limits.stageIdeal i) (X.Dst i))
      (HF : FourCxHtpyEquiv c.L.C X.cxF)
      (hf : HF.f1 * orient b c.τ1 = sigF (limT T) * HF.f1)
      (hg : HF.g1 * sigF (limT T) = orient b c.τ1 * HF.g1)
      (h0 : LinearMap.ker ((X.lim.map (toRes P)).e0.mulVecLin) = ⊥)
      (N : NewCfg X (zFin A Tc HF))
      (hcoord : Nonempty (CoordStep (toFracAt P) (c.L.stage P hP).u (N.toLim.stage P hP).u)) :
      QReach S (switchedConj N T hT h0 (fun s => insert (v s) (c.V s)))

/-- **The remaining inputs of the quadratic switching configurations** at one address and one
height-one prime, for the conjugation `S` on the start (see the docstrings of the fields).
Kind: definition. -/
structure QLeaves {hne : A.uPrimG ≠ 0} (S : StartConj (P := P) hne) : Prop where
  /-- (M) tex 5087–5112 with Lemma 9.4: at a reached configuration of fibre dimension `> 1`, for
  either orientation, an element of a finite Galois compositum at every stage, moving `K`, whose
  realizing places satisfy the local hypothesis and detect: a class of sign `+` in its finite axis
  when the sign `+` occurs, and both signs when both occur -/
  cheb : ∀ c : QCfg (C := C) P, QReach (hP := hP) (Tc := Tc) S c →
    1 < (c.L.stage P hP).fiberDim (resAt P) → ∀ b : Bool,
    ∃ (Ms : ℕ → Type) (_ : ∀ s, Field (Ms s)) (_ : ∀ s, NumberField (Ms s))
      (_ : ∀ s, IsGalois ℚ (Ms s)) (ι : ∀ s, C.K →ₐ[ℚ] Ms s) (σ : ∀ s, Ms s ≃ₐ[ℚ] Ms s),
      (∀ s, ∃ y : C.K, σ s (ι s y) ≠ ι s y) ∧
      ∀ v : ℕ → HeightOneSpectrum (𝓞 C.K), (∀ s, Realizes (ι s) (σ s) (v s)) →
        (∀ s, v s ∉ A.P.S s ∪ (c.V s : Set (HeightOneSpectrum (𝓞 C.K)))) →
        (∀ s, LocTrivial A s (c.V s) (v s)) ∧
          ∀ (X : TiedAt A Tc c.V v) (T : ℕ → InvData Lambda X.ι0 X.ι1 X.ι2 X.ι3)
            (_ : ∀ᶠ i in (U : Filter ℕ),
              (T i).HoldsMod (ZInQ.Manuscript.RC.Limits.stageIdeal i) (X.Dst i))
            (HF : FourCxHtpyEquiv c.L.C X.cxF),
            HF.f1 * orient b c.τ1 = sigF (limT T) * HF.f1 →
            HF.g1 * sigF (limT T) = orient b c.τ1 * HF.g1 →
            ((if b then 0 < c.sp else 0 < c.sm) →
              ∃ f ∈ (X.lim.map (toRes P)).UF, ((limT T).map (toRes P)).J *ᵥ f = f ∧ f ≠ 0) ∧
            (0 < c.sp ∧ 0 < c.sm →
              ∃ f ∈ (X.lim.map (toRes P)).UF, ((limT T).map (toRes P)).J *ᵥ f = -f ∧ f ≠ 0)
  /-- (M) the local model at a new inert place (tex 3298–3347) -/
  localModel : ∀ s (V : Finset (HeightOneSpectrum (𝓞 C.K))) (v : HeightOneSpectrum (𝓞 C.K)),
    IsInertPlace v →
    v ∉ A.P.S s ∪ (V : Set (HeightOneSpectrum (𝓞 C.K))) → LocTrivial A s V v →
    ∃ iL, SplitLocalModelAt A.P s V v iL
  /-- (M) Lemma 9.3 (tex 4391–4406): tied retained diagrams exist at the chosen places -/
  retained : ∀ c : QCfg (C := C) P, QReach (hP := hP) (Tc := Tc) S c →
    ∀ v : ℕ → HeightOneSpectrum (𝓞 C.K),
    (∀ s, IsInertPlace (v s)) → (∀ s, v s ∉ A.P.S s ∪ (c.V s : Set (HeightOneSpectrum (𝓞 C.K)))) →
    ∀ (iL : ∀ s, GHom (splitAt A.P s (c.V s) (v s))
        (localCx (StageRing s) (GKS C.K (supp' A.P s (c.V s) (v s))) (Gv' A.P s (c.V s) (v s))
          (loc' A.P s (c.V s) (v s)) (famM' A.P s (c.V s) (v s) s) none)),
      (∀ s, SplitLocalModelAt A.P s (c.V s) (v s) (iL s)) →
        ∃ X : TiedAt A Tc c.V v, X.iL = iL
  /-- (M) tex 4877–4882, 4448–4450 and 5010–5058: the finite-plane complex is the old
  configuration up to retained homotopy, with retained conjugate-transport data of either
  orientation for which the comparison is equivariant in degree one -/
  transport : ∀ c : QCfg (C := C) P, QReach (hP := hP) (Tc := Tc) S c →
    ∀ v : ℕ → HeightOneSpectrum (𝓞 C.K), (∀ s, IsInertPlace (v s)) →
    (∀ s, v s ∉ A.P.S s ∪ (c.V s : Set (HeightOneSpectrum (𝓞 C.K)))) →
    ∀ (X : TiedAt A Tc c.V v) (b : Bool), ∃ (HF : FourCxHtpyEquiv c.L.C X.cxF)
      (T : ℕ → InvData Lambda X.ι0 X.ι1 X.ι2 X.ι3)
      (_ : ∀ᶠ i in (U : Filter ℕ),
        (T i).HoldsMod (ZInQ.Manuscript.RC.Limits.stageIdeal i) (X.Dst i)),
      HF.f1 * orient b c.τ1 = sigF (limT T) * HF.f1 ∧
        HF.g1 * sigF (limT T) = orient b c.τ1 * HF.g1
  /-- (M) tex 4766–4776 (scalar-inertia vanishing): the fibre `H⁰` of the limit diagram vanishes -/
  h0 : ∀ c : QCfg (C := C) P, QReach (hP := hP) (Tc := Tc) S c →
    ∀ v : ℕ → HeightOneSpectrum (𝓞 C.K),
    (∀ s, IsInertPlace (v s)) → (∀ s, v s ∉ A.P.S s ∪ (c.V s : Set (HeightOneSpectrum (𝓞 C.K)))) →
    ∀ X : TiedAt A Tc c.V v, LinearMap.ker ((X.lim.map (toRes P)).e0.mulVecLin) = ⊥
  /-- (M) Lemma 9.5 (tex 4900–4933, 5137–5153): after detection in a finite axis, the derivative
  class gives the new configuration, and the coordinate is transported -/
  newCfg : ∀ c : QCfg (C := C) P, QReach (hP := hP) (Tc := Tc) S c →
    ∀ v : ℕ → HeightOneSpectrum (𝓞 C.K), (∀ s, IsInertPlace (v s)) →
    (∀ s, v s ∉ A.P.S s ∪ (c.V s : Set (HeightOneSpectrum (𝓞 C.K)))) →
    ∀ (X : TiedAt A Tc c.V v) (HF : FourCxHtpyEquiv c.L.C X.cxF)
      (T : ℕ → InvData Lambda X.ι0 X.ι1 X.ι2 X.ι3),
      (∃ f ∈ (X.lim.map (toRes P)).UF, ((limT T).map (toRes P)).J *ᵥ f = f ∧ f ≠ 0) →
      ∃ N : NewCfg X (zFin A Tc HF),
        Nonempty (CoordStep (toFracAt P) (c.L.stage P hP).u (N.toLim.stage P hP).u)
  /-- (G) the coefficient field is quadratic (for the final package it is `ℚ(√k)`) -/
  hK : Module.finrank ℚ C.K = 2

/-- The reached quadratic configurations. Kind: definition. -/
abbrev RQ {hne : A.uPrimG ≠ 0} (S : StartConj (P := P) hne) : Type 1 :=
  {c : QCfg (C := C) P // QReach (hP := hP) (Tc := Tc) S c}

theorem h1Sign_orient {k : Type*} [Field k] {ι0 ι1 ι2 ι3 : Type*} [Fintype ι0] [Fintype ι1]
    [Fintype ι2] [Fintype ι3] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
    (f : Lambda →+* k) (C' : FourCx k ι0 ι1 ι2 ι3) (τ : Matrix ι1 ι1 Lambda) (b : Bool) (δ : k) :
    h1Sign C' ((orient b τ).map f) δ = if b then h1Sign C' (τ.map f) δ else
      h1Sign C' (τ.map f) (-δ) := by
  cases b
  · simp only [orient, Bool.false_eq_true, ↓reduceIte]
    rw [show (-τ).map f = -(τ.map f) from by ext; simp, h1Sign_neg]
  · simp [orient]

/-- **One step of the quadratic process** (tex 5087–5153): from a reached configuration of fibre
dimension `> 1`, a reached configuration and a built quadratic switch to it with its stage data,
the sign links and the detection required in the mixed and single cases. Kind: PROVED. -/
theorem qStep {hne : A.uPrimG ≠ 0} {S : StartConj (P := P) hne}
    (Lv : QLeaves (hP := hP) (Tc := Tc) S)
    (h2 : P ≠ Ideal.span {2}) (c : RQ (hP := hP) (Tc := Tc) S)
    (hs : 1 < (c.1.L.stage P hP).fiberDim (resAt P)) :
    ∃ c' : RQ (hP := hP) (Tc := Tc) S, ∃ B : BuiltQData P hP c.1.L c'.1.L,
      Nonempty (StageDataAt A Tc B.U B.Dst) ∧
      (0 < c.1.sp ∧ 0 < c.1.sm →
        (c.1.sp = B.toQData.fibre.h1FSign B.toQData.fibreT 1 ∧
          c.1.sm = B.toQData.fibre.h1FSign B.toQData.fibreT (-1)) ∧
        (c'.1.sp = B.toQData.fibre.h1SSign B.toQData.fibreT 1 ∧
          c'.1.sm = B.toQData.fibre.h1SSign B.toQData.fibreT (-1)) ∧
        (∃ f ∈ B.toQData.fibre.UF, B.toQData.fibreT.J *ᵥ f = f ∧ f ≠ 0) ∧
        (∃ f ∈ B.toQData.fibre.UF, B.toQData.fibreT.J *ᵥ f = -f ∧ f ≠ 0)) ∧
      (¬ (0 < c.1.sp ∧ 0 < c.1.sm) →
        B.toQData.fibre.h1FSign B.toQData.fibreT (-1) = 0 ∧
        1 < B.toQData.fibre.h1FSign B.toQData.fibreT 1 ∧
        (∃ f ∈ B.toQData.fibre.UF, B.toQData.fibreT.J *ᵥ f = f ∧ f ≠ 0) ∧
        ((c'.1.sp = B.toQData.fibre.h1SSign B.toQData.fibreT 1 ∧
            c'.1.sm = B.toQData.fibre.h1SSign B.toQData.fibreT (-1)) ∨
          (c'.1.sp = B.toQData.fibre.h1SSign B.toQData.fibreT (-1) ∧
            c'.1.sm = B.toQData.fibre.h1SSign B.toQData.fibreT 1))) := by
  -- the orientation: `+` unless only the sign `−` occurs
  set b : Bool := decide (0 < c.1.sp) with hb
  have hsum := c.1.sign_sum hP h2
  have hocc : if b then 0 < c.1.sp else 0 < c.1.sm := by
    by_cases h : 0 < c.1.sp
    · simp [hb, h]
    · simp only [hb, h, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
  obtain ⟨Ms, _, _, _, ι, σ, hσ, hgood⟩ := Lv.cheb c.1 c.2 hs b
  have hK : Module.finrank ℚ C.K = 2 := Lv.hK
  obtain ⟨v, hv⟩ := exists_inertPlaces_stagewise hK Ms ι σ hσ
    (fun s => A.P.S s ∪ (c.1.V s : Set (HeightOneSpectrum (𝓞 C.K))))
    (fun s => (stageSupport_finite A s).union (c.1.V s).finite_toSet)
  have hout : ∀ s, v s ∉ A.P.S s ∪ (c.1.V s : Set (HeightOneSpectrum (𝓞 C.K))) :=
    fun s => (hv s).1
  have hin : ∀ s, IsInertPlace (v s) := fun s => (hv s).2.1
  obtain ⟨hloc, hdet⟩ := hgood v (fun s => (hv s).2.2) hout
  choose iL hiL using fun s => Lv.localModel s (c.1.V s) (v s) (hin s) (hout s) (hloc s)
  obtain ⟨X, -⟩ := Lv.retained c.1 c.2 v hin hout iL hiL
  obtain ⟨HF, T, hT, hf, hg⟩ := Lv.transport c.1 c.2 v hin hout X b
  have h0 := Lv.h0 c.1 c.2 v hin hout X
  obtain ⟨dp, dm⟩ := hdet X T hT HF hf hg
  obtain ⟨N, hcoord⟩ := Lv.newCfg c.1 c.2 v hin hout X HF T (dp hocc)
  let c' : RQ (hP := hP) (Tc := Tc) S := ⟨switchedConj N T hT h0 (fun s => insert (v s) (c.1.V s)),
    QReach.step c.2 v hout hin X b T hT HF hf hg h0 N hcoord⟩
  let B : BuiltQData P hP c.1.L c'.1.L :=
    { ι0 := X.ι0
      ι1 := X.ι1
      ι2 := X.ι2
      ι3 := X.ι3
      U := U
      hU := hU
      Dst := X.Dst
      hst := X.hst
      Tst := T
      hTst := hT
      h0 := h0
      HF := HF
      HS := N.hS
      coord := hcoord }
  -- the sign links
  have hFsign : ∀ δ : ResAt P,
      h1Sign (fcMap c.1.L.C (toRes P)) ((orient b c.1.τ1).map (toRes P)) δ =
      B.toQData.fibre.h1FSign B.toQData.fibreT δ := by
    intro δ
    rw [htpy_h1Sign_eq (HF.map (toRes P)) _ ((sigF (limT T)).map (toRes P))
      (by simp only [FourCxHtpyEquiv.map]; rw [← Matrix.map_mul, ← Matrix.map_mul, hf])
      (by simp only [FourCxHtpyEquiv.map]; rw [← Matrix.map_mul, ← Matrix.map_mul, hg]) δ]
    rw [h1Sign_congr (cxF_map (toRes P) X.lim X.lim_holds).1 (cxF_map (toRes P) X.lim
      X.lim_holds).2, sigF, fromBlocks_map']
    rfl
  have hSsign : ∀ δ : ResAt P, h1Sign (fcMap c'.1.L.C (toRes P)) (c'.1.τ1.map (toRes P)) δ =
      B.toQData.fibre.h1SSign B.toQData.fibreT δ := by
    intro δ
    show h1Sign (fcMap X.cxS (toRes P)) ((sigS (limT T)).map (toRes P)) δ = _
    rw [h1Sign_congr (cxS_map (toRes P) X.lim X.lim_holds).1 (cxS_map (toRes P) X.lim
      X.lim_holds).2, sigS, fromBlocks_map']
    rw [show (-(limT T).J).map (toRes P) = -((limT T).J.map (toRes P)) from by ext; simp]
    rfl
  have hS' : (c'.1.sp = B.toQData.fibre.h1SSign B.toQData.fibreT 1 ∧
      c'.1.sm = B.toQData.fibre.h1SSign B.toQData.fibreT (-1)) := ⟨hSsign 1, hSsign (-1)⟩
  refine ⟨c', B, ⟨X.stageDataAt hout hin⟩, fun hmix => ?_, fun hnm => ?_⟩
  · have hbt : b = true := by simp [hb, hmix.1]
    have e1 := hFsign 1
    have e2 := hFsign (-1)
    rw [h1Sign_orient, hbt] at e1 e2
    simp only [↓reduceIte] at e1 e2
    exact ⟨⟨e1, e2⟩, hS', dp hocc, dm hmix⟩
  · have e1 := hFsign 1
    have e2 := hFsign (-1)
    rw [h1Sign_orient] at e1 e2
    refine ⟨?_, ?_, dp hocc, Or.inl hS'⟩
    · rw [← e2]
      by_cases h : 0 < c.1.sp
      · have hbt : b = true := by simp [hb, h]
        simp only [hbt, ↓reduceIte]
        show c.1.sm = 0
        omega
      · have hbf : b = false := by simp [hb, h]
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, neg_neg]
        show c.1.sp = 0
        omega
    · rw [← e1]
      by_cases h : 0 < c.1.sp
      · have hbt : b = true := by simp [hb, h]
        simp only [hbt, ↓reduceIte]
        show 1 < c.1.sp
        have : c.1.sm = 0 := by omega
        omega
      · have hbf : b = false := by simp [hb, h]
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        show 1 < c.1.sm
        omega

end ZInQ.Contrib.OneProof.Ms3Switches
