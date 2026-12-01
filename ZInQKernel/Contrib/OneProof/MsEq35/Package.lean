import ZInQKernel.Contrib.OneProof.MsEq35.Presentation
import ZInQKernel.Contrib.OneProof.MsEq35.TwoTermModel
import ZInQKernel.Contrib.OneProof.RC.Wiring.CommonCoordinate18RetainedChain

/-!
# The ring-instance package over `𝒪`

Manuscript `diophantine_zq.tex`, proof of Proposition `ex:limits-uniform-lower-bound`
(tex 4927–4940) at the ring instances `(h, k')` of Proposition `ex:sec7-genus-lower`
(tex 2403–2446), with Lemma `ex:limits-inner-limit` (tex 4385–4451) and Definition
`ex:arith-data` (tex 2744–2748).

At each ring instance `r = (h, k')` the package carries, as data:

* the per-instance presentation `P` over `K = ℚ(√k')` (`Presentation.lean`) and so the genuine
  primitive stage complexes `riCx P s` over `A_s` (continuous cochains of `G_{K, S₀ s}` with the old
  Kummer and full conditions, coefficients `(T₂E ⊗ A_s)(χ_h Ψ_s)`);
* one nonprincipal ultrafilter `U`, ranks `a` fixed on a `U`-large set `G` of stages, and at each
  stage of `G` a **retained finite free model** of `riCx P s` (a retract of the genuine complex
  onto a finite free complex in degrees `0, …, 3`; tex 4391–4406);
* at each stage of `G` a **genuine Selmer cycle** `x s` of `riCx P s` in degree one (a field
  standing for the stage class, tex 4928–4930) and a closed paired functional `lam s` on the model
  in degree two (tex 3864–3869).

From these the package **defines**:

* the stage four-term models over `A_s` (the matrices of the model in its bases, the class
  transported by the retraction) and their lifts to `Λ` (`stageModel`), whose identities hold
  modulo `(2^s, t^s)` (`stageModel_holdsMod`, PROVED);
* the inner limit over `Λ` (`limitΛ`), exact (`limitΛ_holds`, PROVED), and its image over
  `Λ_{(2)}` (`limit2`);
* under the reduction hypotheses of the text (residual `H⁰ = H³ = 0`, Euler characteristic zero,
  the class not a boundary: fields `resH0`, `resH3`, `euler`, `notBdry`) the square two-term model
  and its minimal model (`TwoTermModel.lean`), and at generic corank one (`corank`) the retained
  instance model over `Λ_{(2)}` and its transport to `𝒪`: **`X r`**, the minimal completed model
  of the instance, with its coordinate **`uprim r ∈ Frac Λ`** (`ι_𝒪 (uprim r) = (X r).coord`,
  `iotaO_uprim`, PROVED).

Kinds: definitions and PROVED; the fields of `InstanceData` carry their kinds.
-/

noncomputable section

namespace ZInQ.Manuscript.MsEq35

open Matrix Filter NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Wiring.Eq35Leaf (RingInstance RingInstanceDatum)
open ZInQ.Manuscript.RC.Limits (stageIdeal GRetract)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx GHom)
open ZInQ.Manuscript.RC.SelmerComplex (Places)
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Manuscript.RC.Rings (LambdaTwo iotaO)
open ZInQ.Manuscript.RC.Determinant (OO)
open ZInQ.Contrib.RC53Assist.OuterRealization (RetainedInstanceModel IsGenuineTwoTermModel)

/-! ### Matrices of a retained model -/

section Matrices

variable {A : Type} [CommRing A]

/-- The matrix of a linear map applied to coordinates is the coordinates of the image.
Kind: PROVED. -/
theorem matIn_mulVec {V W : Type} [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W]
    {ι κ : Type} [Fintype ι] [DecidableEq ι] (e : V ≃ₗ[A] (ι → A)) (e' : W ≃ₗ[A] (κ → A))
    (φ : V →ₗ[A] W) (v : V) : matIn e e' φ *ᵥ e v = e' (φ v) := by
  rw [matIn, LinearMap.toMatrix'_mulVec]
  simp

variable {X : GCx A} {a : Fin 4 → ℕ}

/-- **The four-term model of a retained finite free model** (tex 4391–4406, 4444–4448): the
matrices of the differentials of the model in its bases, the class `x` transported by the
retraction, in coordinates, and a functional given in coordinates. Kind: definition. -/
def retainedFour (RM : RetainedModel X (Fin (a 0)) (Fin (a 1)) (Fin (a 2)) (Fin (a 3)))
    (x : X.X 1) (lam : Fin (a 2) → A) : FourModel A a where
  d0 := matIn RM.b.e0 RM.b.e1 (RM.Y.d 0 1 (by norm_num))
  d1 := matIn RM.b.e1 RM.b.e2 (RM.Y.d 1 2 (by norm_num))
  d2 := matIn RM.b.e2 RM.b.e3 (RM.Y.d 2 3 (by norm_num))
  z := RM.b.e1 (RM.R.p.f 1 1 rfl x)
  lam := lam

/-- **The identities of the four-term model of a retained model** (tex 4391–4406): a complex, the
transported class of a cycle is a cycle, and a closed functional is closed. Kind: PROVED. -/
theorem retainedFour_holds (RM : RetainedModel X (Fin (a 0)) (Fin (a 1)) (Fin (a 2)) (Fin (a 3)))
    (x : X.X 1) (hx : X.d 1 2 (by norm_num) x = 0) (lam : Fin (a 2) → A)
    (hlam : lam ᵥ* matIn RM.b.e1 RM.b.e2 (RM.Y.d 1 2 (by norm_num)) = 0) :
    (retainedFour RM x lam).Holds where
  h10 := by
    change matIn RM.b.e1 RM.b.e2 _ * matIn RM.b.e0 RM.b.e1 _ = 0
    rw [matIn_comp]
    have e : (RM.Y.d 1 2 (by norm_num)) ∘ₗ (RM.Y.d 0 1 (by norm_num)) = 0 :=
      LinearMap.ext fun y => RM.Y.d_d 0 1 2 (by norm_num) (by norm_num) y
    rw [e, matIn_zero]
  h21 := by
    change matIn RM.b.e2 RM.b.e3 _ * matIn RM.b.e1 RM.b.e2 _ = 0
    rw [matIn_comp]
    have e : (RM.Y.d 2 3 (by norm_num)) ∘ₗ (RM.Y.d 1 2 (by norm_num)) = 0 :=
      LinearMap.ext fun y => RM.Y.d_d 1 2 3 (by norm_num) (by norm_num) y
    rw [e, matIn_zero]
  hz := by
    change matIn RM.b.e1 RM.b.e2 _ *ᵥ RM.b.e1 (RM.R.p.f 1 1 rfl x) = 0
    rw [matIn_mulVec]
    have hc := RM.R.p.comm 1 2 1 2 rfl (by norm_num) (by norm_num) rfl x
    rw [← hc, hx, map_zero, map_zero]
  hlam := hlam

end Matrices

/-! ### Lifts of stage models to `Λ` -/

section Lifts

/-- A lift `A_s → Λ` (a set-theoretic section of the reduction). Kind: definition. -/
def liftΛ (s : ℕ) (y : StageRing s) : LamL :=
  (Ideal.Quotient.mk_surjective y).choose

theorem mk_liftΛ (s : ℕ) (y : StageRing s) :
    Ideal.Quotient.mk (stageIdeal s) (liftΛ s y) = y :=
  (Ideal.Quotient.mk_surjective y).choose_spec

variable {a : Fin 4 → ℕ}

/-- **The lift of a stage model to `Λ`** (tex 4401–4406): every entry lifted. Kind: definition. -/
def liftFour (s : ℕ) (c : FourModel (StageRing s) a) : FourModel LamL a where
  d0 := c.d0.map (liftΛ s)
  d1 := c.d1.map (liftΛ s)
  d2 := c.d2.map (liftΛ s)
  z := liftΛ s ∘ c.z
  lam := liftΛ s ∘ c.lam

/-- The reduction of the lift is the stage model. Kind: PROVED. -/
theorem liftFour_map (s : ℕ) (c : FourModel (StageRing s) a) :
    (liftFour s c).map (Ideal.Quotient.mk (stageIdeal s)) = c := by
  cases c
  simp only [liftFour, FourModel.map, FourModel.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j; simp [mk_liftΛ]
  · ext i j; simp [mk_liftΛ]
  · ext i j; simp [mk_liftΛ]
  · funext i; simp [mk_liftΛ]
  · funext i; simp [mk_liftΛ]

/-- **The lift satisfies the identities modulo the stage ideal** (tex 4401–4406). Kind: PROVED. -/
theorem liftFour_holdsMod (s : ℕ) (c : FourModel (StageRing s) a) (hc : c.Holds) :
    (liftFour s c).HoldsMod (stageIdeal s) := by
  have h := hc
  rw [← liftFour_map s c] at h
  set c' := liftFour s c
  have mk0 : ∀ y : LamL, Ideal.Quotient.mk (stageIdeal s) y = 0 → y ∈ stageIdeal s :=
    fun y hy => Ideal.Quotient.eq_zero_iff_mem.1 hy
  refine ⟨fun i j => mk0 _ ?_, fun i j => mk0 _ ?_, fun i => mk0 _ ?_, fun j => mk0 _ ?_⟩
  · have := congrFun (congrFun h.h10 i) j
    simpa [FourModel.map, ← Matrix.map_mul] using this
  · have := congrFun (congrFun h.h21 i) j
    simpa [FourModel.map, ← Matrix.map_mul] using this
  · have := congrFun h.hz i
    simp only [FourModel.map, Matrix.mulVec, dotProduct, Matrix.map_apply, Function.comp_apply,
      Pi.zero_apply] at this
    rw [Matrix.mulVec, dotProduct, map_sum]
    simpa using this
  · have := congrFun h.hlam j
    simp only [FourModel.map, Matrix.vecMul, dotProduct, Matrix.map_apply, Function.comp_apply,
      Pi.zero_apply] at this
    rw [Matrix.vecMul, dotProduct, map_sum]
    simpa using this

end Lifts

/-! ### The data of a ring instance -/

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]

open scoped Classical in
/-- **The stage models lifted to `Λ`** (tex 4401–4406): on the stages of `G`, the lift of the
four-term model of the retained model with the transported stage class; zero elsewhere.
Kind: definition. -/
def stageSeq {h k : ℤ} (P : RIPresentation ℓ h k) (dec : ∀ s, DecidableEq (Places P.K (P.S₀ s)))
    (a : Fin 4 → ℕ) (G : Set ℕ)
    (RM : ∀ s, s ∈ G → letI := dec s
      RetainedModel (riCx P s) (Fin (a 0)) (Fin (a 1)) (Fin (a 2)) (Fin (a 3)))
    (x : ∀ s, s ∈ G → letI := dec s; ((riCx P s).X 1 : Type))
    (lam : ∀ s, s ∈ G → Fin (a 2) → StageRing s) (s : ℕ) : FourModel LamL a :=
  if hs : s ∈ G then
    letI := dec s
    liftFour s (retainedFour (RM s hs) (x s hs) (lam s hs))
  else ⟨0, 0, 0, 0, 0⟩

variable (W : WData ℓ)

/-- **The data of a ring instance `r = (h, k')`** (tex 2720–2760, 4385–4451, 4927–4940). Fields
and kinds:

* `P`, `dec` (definition; tex 2720–2760): the per-instance presentation over `K = ℚ(√k')`;
* `U`, `hU` (definition; tex 4444): one nonprincipal ultrafilter on the coefficient stages;
* `a`, `G`, `hG` (definition; tex 4401–4402, 4444–4445): ranks fixed on a `U`-large set of stages
  (bounded ranks fix them there);
* `RM` (manuscript, Lemma `ex:limits-inner-limit`, tex 4391–4440): at each stage of `G` a retained
  finite free model of the genuine primitive stage complex `riCx P s` (a retract onto a finite free
  complex in degrees `0, …, 3`). The lemma derives it from the flatness of continuous cochains
  with finite coefficients (tex 4421–4424) and the finiteness of the residual Galois cohomology
  (finiteness of Galois cohomology of number fields and their completions with finite
  coefficients; UNREAD); neither input is formalized here;
* `x`, `hx` (definition; tex 4928–4930): at each stage of `G` a genuine Selmer cycle of
  `riCx P s` in degree one, the actual stage class (its identification with the Kummer image of the
  ring-class point, tex 2418–2446, is not formalized here);
* `lam`, `hlam` (definition; tex 3864–3869): the actual paired functional on the model in degree
  two, closed (its identification with the cup product with the conjugate class is not formalized
  here);
* `resH0`, `resH3` (manuscript; tex 4767–4772, and the duality of Lemma
  `ex:arith-conjugate-duality`, tex 2765–2777): the residual `H⁰` and `H³` of the limit model over
  `Λ_{(2)}` vanish (residual left inverse of `d0`, right inverse of `d2`);
* `euler` (manuscript, tex 4938, where the minimal completed models are square; it rests on the
  global and local Euler characteristic formulas of Tate, UNREAD): `a 1 + a 3 = a 0 + a 2`;
* `notBdry` (manuscript; tex 4928–4934: "the retained central class nonzero [...] the actual lifted
  cycle would vanish, contradicting its central value"): the limit class is not a boundary.

Kind: definition (data). -/
structure InstanceData (r : RingInstance W) : Type 1 where
  P : RIPresentation ℓ r.h r.k
  dec : ∀ s, DecidableEq (Places P.K (P.S₀ s))
  U : Ultrafilter ℕ
  hU : (U : Filter ℕ) ≤ cofinite
  a : Fin 4 → ℕ
  G : Set ℕ
  hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G
  RM : ∀ s, s ∈ G → letI := dec s
    RetainedModel (riCx P s) (Fin (a 0)) (Fin (a 1)) (Fin (a 2)) (Fin (a 3))
  x : ∀ s, s ∈ G → letI := dec s; ((riCx P s).X 1 : Type)
  hx : ∀ s (hs : s ∈ G), letI := dec s; (riCx P s).d 1 2 (by norm_num) (x s hs) = 0
  lam : ∀ s, s ∈ G → Fin (a 2) → StageRing s
  hlam : ∀ s (hs : s ∈ G), letI := dec s
    lam s hs ᵥ* matIn (RM s hs).b.e1 (RM s hs).b.e2 ((RM s hs).Y.d 1 2 (by norm_num)) = 0
  resH0 : ResLeftInv ((limitModel (stageSeq P dec a G RM x lam) U).map
    (algebraMap Lambda LambdaTwo)).d0
  resH3 : ResRightInv ((limitModel (stageSeq P dec a G RM x lam) U).map
    (algebraMap Lambda LambdaTwo)).d2
  euler : a 1 + a 3 = a 0 + a 2
  notBdry : ∀ y, ((limitModel (stageSeq P dec a G RM x lam) U).map
      (algebraMap Lambda LambdaTwo)).z ≠
    ((limitModel (stageSeq P dec a G RM x lam) U).map (algebraMap Lambda LambdaTwo)).d0 *ᵥ y

namespace InstanceData

variable {W} {r : RingInstance W} (D : InstanceData W r)

/-- The stage models of the instance lifted to `Λ`. Kind: definition. -/
abbrev stageModel : ℕ → FourModel LamL D.a := stageSeq D.P D.dec D.a D.G D.RM D.x D.lam

/-- **The stage identities hold modulo `(2^s, t^s)` on `G`.** Kind: PROVED. -/
theorem stageModel_holdsMod {s : ℕ} (hs : s ∈ D.G) :
    (D.stageModel s).HoldsMod (stageIdeal s) := by
  simp only [stageModel, stageSeq, hs, ↓reduceDIte]
  exact liftFour_holdsMod s _ (retainedFour_holds _ _ (D.hx s hs) _ (D.hlam s hs))

/-- **The inner limit over `Λ`** (tex 4444–4448). Kind: definition. -/
def limitΛ : FourModel LamL D.a := limitModel D.stageModel D.U

/-- **The inner limit is exact** (tex 4447–4448). Kind: PROVED. -/
theorem limitΛ_holds : D.limitΛ.Holds :=
  limitModel_holds D.stageModel D.U D.hU (D.hG.mono fun _ hs => D.stageModel_holdsMod hs)

/-- **The limit model over `Λ_{(2)}`.** Kind: definition. -/
def limit2 : FourModel LambdaTwo D.a := D.limitΛ.map (algebraMap Lambda LambdaTwo)

/-- **The reduction hypotheses of the limit model** (exactness PROVED; the residual vanishing,
the Euler characteristic and the nonzero class from the fields). Kind: PROVED. -/
theorem reductionHyp : ReductionHyp D.limit2 where
  holds := D.limitΛ_holds.map _
  resH0 := D.resH0
  resH3 := D.resH3
  euler := D.euler
  notBdry := D.notBdry

end InstanceData

/-- **The data of a ring instance at generic corank one**: the instance data and the corank
condition on its minimal completed model (tex 4931–4934). Kind: definition (data). -/
structure InstanceModel (r : RingInstance W) : Type 1 where
  data : InstanceData W r
  corank : data.reductionHyp.GenericCorankOne

/-- **The ring-instance package over `𝒪`** (tex 2403–2446, 4909–4972): the data of every ring
instance at generic corank one. Kind: definition (data). -/
structure RingInstancePackage : Type 1 where
  inst : ∀ r : RingInstance W, InstanceModel W r

namespace RingInstancePackage

variable {W} (pkg : RingInstancePackage W)

/-- The size (minus one) of the minimal completed model at `r`. Kind: definition. -/
def n (r : RingInstance W) : ℕ := (pkg.inst r).data.reductionHyp.n

/-- **The retained model over `Λ_{(2)}` at `r`.** Kind: definition. -/
def X2 (r : RingInstance W) : RetainedInstanceModel LambdaTwo FL (pkg.n r) :=
  (pkg.inst r).data.reductionHyp.retained (pkg.inst r).corank

/-- **The minimal completed model of the ring instance `r` over `𝒪`** (tex 4938). Kind:
definition. -/
def X (r : RingInstance W) : RetainedInstanceModel OO FO (pkg.n r) :=
  (pkg.inst r).data.reductionHyp.retainedO (pkg.inst r).corank

/-- **The primitive coordinate at `r`, in `Frac Λ`** (tex 3877–3892, 4913–4918). Kind:
definition. -/
def uprim (r : RingInstance W) : FL := (pkg.X2 r).coord

/-- **`ι_𝒪 u_prim` is the coordinate of the minimal completed model.** Kind: PROVED. -/
theorem iotaO_uprim (r : RingInstance W) : iotaO (pkg.uprim r) = (pkg.X r).coord :=
  ((pkg.inst r).data.reductionHyp.retainedO_coord (pkg.inst r).corank).symm

/-- **The minimal completed model is minimal over `𝒪`** (entries in `(2)`). Kind: PROVED. -/
theorem X_minimal (r : RingInstance W) : IsMinimalMat (pkg.X r).M :=
  (pkg.inst r).data.reductionHyp.retainedO_minimal (pkg.inst r).corank

/-- **The coordinate lies in `ι_𝒪 (Frac Λ)`** (the field `hrange` of the datum). Kind: PROVED. -/
theorem coord_mem_range (r : RingInstance W) : (pkg.X r).coord ∈ Set.range iotaO :=
  ⟨pkg.uprim r, pkg.iotaO_uprim r⟩

/-- **The ring-instance datum pinned to the package** (`RingInstanceDatum`): sizes and models of
the package; `hrange` PROVED; the genuineness `hgen` of the pinned form is taken as a hypothesis
(see `Gap.lean`: it is not supplied by the manuscript's construction). Kind: definition. -/
def toDatum (hgen : ∀ r, IsGenuineTwoTermModel (pkg.X r).M) : RingInstanceDatum W where
  n := pkg.n
  X := pkg.X
  hgen := hgen
  hrange := pkg.coord_mem_range

/-- **The datum's `u_prim` is the package's coordinate.** Kind: PROVED. -/
theorem toDatum_uprim (hgen : ∀ r, IsGenuineTwoTermModel (pkg.X r).M) (r : RingInstance W) :
    (pkg.toDatum hgen).uprim r = pkg.uprim r :=
  ((pkg.toDatum hgen).uprim_unique r (pkg.uprim r) (pkg.iotaO_uprim r)).symm

end RingInstancePackage

end ZInQ.Manuscript.MsEq35
