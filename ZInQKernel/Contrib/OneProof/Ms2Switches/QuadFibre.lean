import ZInQKernel.Contrib.OneProof.Ms2Switches.FibreSwitch
import ZInQKernel.Contrib.CloudB3RC53.UniformSwitch.Regularity

/-!
# The quadratic switch at the fibre: the involution, the sign planes and the signed (5.5a)

Manuscript `diophantine_zq.tex`, Proposition `ex:limits-uniform-lower-bound`, paragraph
"Height-one regularity, including quadratic specializations" (tex 5004–5136).

At `𝔭 = (t)` or `(t+2)` the scalar character is quadratic, and the actual conjugation `τ` acts on
cocycles by `c ↦ J c(τ⁻¹ · τ)`, `J = ρ_T(τ)` (tex 5010–5014): a `k`-linear involution on
cohomology. At a new inert derivative prime it acts on the finite plane `F` by `J` and on the
singular plane `S` by `−J` (tex 5026–5034), and the transported cross pairing is
`β(x, y) = ε e₂(x, J y)` (tex 5035–5043). On the retained split switch diagram `SwData` of the
lane this is **retained involution data**: matrices `τ⁰, τ¹, τ², τ³` on the strict terms commuting
with `e⁰, e¹, e²`, intertwining `g_F` with `J` and `g_S` with `−J`, all squares `1`, `det J = −1`,
and the pairing identities `b_FS = ε · Ω J` (`Ω` the matrix of `e₂`) and `b_SF = b_FSᵀ`. These are
stage-level matrix identities (the "conjugate transport" of the old conditions, tex 5055–5059),
retained with the models like the duality data, and they survive base change and the inner
limit.

PROVED here:

* `InvData`, `InvData.Holds`, `InvData.HoldsMod`, `InvData.map`, **`InvData.holds_map`**,
  **`InvData.holds_ulim`** (identities modulo the stage ideals for `U`-many stages give exact
  identities in the entrywise ultralimit, next to `SwData.holds_ulimD`); `SwInv D` packages data
  satisfying the identities on a fixed diagram `D`, with `SwInv.map` and `SwInv.ulim`;
* over a field `k` with `2 ≠ 0`:
  - `SwData.relImgP`: the relaxed image `U` in the coordinates `F × S` of the sign-plane library;
    **`dot_β_ofProd`**: `β` is the symmetric local pairing `localPair ε J`;
    **`SwData.mem_relImgP_iff`**: `U = U^⊥` for `localPair ε J` (from `SwData.mem_relImg_iff`);
  - **`SwData.relImgP_stable`**: `U` is stable under the involution `(x, y) ↦ (J x, −J y)`;
  - **`SwData.selfAnn_sign_parts`**: `U_± = U ∩ H_±` is its own annihilator in the sign plane `H_±`;
  - the involutions `σ_F = τ¹ ⊕ J`, `σ_S = τ¹ ⊕ (−J)` on the degree-one terms of `C_F`, `C_S`
    preserve cycles and boundaries; the sign dimensions `h¹(C_X)^± = dim Z¹(C_X)^± − dim B¹^±`
    (`h1FSign`, `h1SSign`, `h1StrSign`);
  - **the signed (5.5a)** `signed_55a` (from `finrank_signPart_ker_fromCols`, `h1FSign_eq_aux`,
    `h1SSign_eq_aux`): `h¹(C_F)^± = h¹(C_str)^± + dim(U_± ∩ F(e_±))` and
    `h¹(C_S)^± = h¹(C_str)^± + dim(U_± ∩ S(e_∓))`;
  - **`h1F_eq_sign_add`**, **`h1S_eq_sign_add`**: the sign dimensions add up to `h¹(C_F)`,
    `h¹(C_S)` of the lane;
  - **`quadMixedDims`**, **`quadSingleDims`**: the repo's `QuadMixedDims`, `QuadSingleDims` built
    from the diagram, the involution and the detection inputs (tex 5087–5121); hence
    **`quad_mixed_drop`** (`h¹(C_S) + 2 = h¹(C_F)`, tex 5116–5122) and **`quad_single_result`**
    (`h¹(C_S) = h¹(C_F)` with both new signs nonzero, tex 5123–5136).

The detection inputs (a nonzero `±`-eigenvector of `J` in `U ∩ F`; tex 5087–5115, by finite
Chebotarev) are hypotheses of the packaging theorems, as in the repo's cores.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Switches

open Matrix Module Filter ZInQ.Manuscript.RC.Uniform.QuadraticCase

/-- The matrix `Ω` of the determinant pairing: `x ⬝ᵥ (Ω *ᵥ y) = e₂(x, y)`. Kind: definition. -/
def e2Mat (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R := !![0, 1; -1, 0]

theorem e2Mat_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (e2Mat R).map f = e2Mat S := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e2Mat]

/-- **Retained involution data** for a split switch diagram (tex 5010–5043): the scalar `ε`, the
matrix `J = ρ_T(τ)` acting on the planes (`J` on `F`, `−J` on `S`), and the action `τ⁰, …, τ³` of
the conjugation on the strict terms. Kind: definition (data). -/
structure InvData (R : Type*) [CommRing R] (ι0 ι1 ι2 ι3 : Type*) where
  /-- the unit of the transported cross pairing -/
  ε : R
  /-- the action of `τ` on the Tate module, hence on `F` (and `−J` on `S`) -/
  J : Matrix (Fin 2) (Fin 2) R
  /-- the action on `B⁰` -/
  τ0 : Matrix ι0 ι0 R
  /-- the action on `B¹` -/
  τ1 : Matrix ι1 ι1 R
  /-- the action on `B²` -/
  τ2 : Matrix ι2 ι2 R
  /-- the action on `B³` -/
  τ3 : Matrix ι3 ι3 R

namespace InvData

variable {R S : Type*} [CommRing R] [CommRing S] {ι0 ι1 ι2 ι3 : Type*}

section Identities

variable [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3] [DecidableEq ι0] [DecidableEq ι1]
  [DecidableEq ι2] [DecidableEq ι3]

/-- **The identities of the retained involution** on the diagram `D`: involutions, a chain map
of the strict complex, intertwining `g_F` with `J` and `g_S` with `−J`, `J² = 1`, `det J = −1`,
and the pairing identities `b_FS = ε Ω J`, `b_SF = b_FSᵀ` (tex 5026–5043). Kind: definition. -/
structure Holds (D : SwData R ι0 ι1 ι2 ι3) (T : InvData R ι0 ι1 ι2 ι3) : Prop where
  sq0 : T.τ0 * T.τ0 - 1 = 0
  sq1 : T.τ1 * T.τ1 - 1 = 0
  sq2 : T.τ2 * T.τ2 - 1 = 0
  sq3 : T.τ3 * T.τ3 - 1 = 0
  sqJ : T.J * T.J - 1 = 0
  detJ : T.J.det + 1 = 0
  c0 : T.τ1 * D.e0 - D.e0 * T.τ0 = 0
  c1 : T.τ2 * D.e1 - D.e1 * T.τ1 = 0
  c2 : T.τ3 * D.e2 - D.e2 * T.τ2 = 0
  cF : T.τ2 * D.gF - D.gF * T.J = 0
  cS : T.τ2 * D.gS + D.gS * T.J = 0
  pFS : D.bFS - T.ε • (e2Mat R * T.J) = 0
  pSF : D.bSF - D.bFSᵀ = 0

/-- **The identities modulo an ideal** (finite coefficient stage). Kind: definition. -/
structure HoldsMod (I : Ideal R) (D : SwData R ι0 ι1 ι2 ι3) (T : InvData R ι0 ι1 ι2 ι3) :
    Prop where
  sq0 : ∀ a b, (T.τ0 * T.τ0 - 1) a b ∈ I
  sq1 : ∀ a b, (T.τ1 * T.τ1 - 1) a b ∈ I
  sq2 : ∀ a b, (T.τ2 * T.τ2 - 1) a b ∈ I
  sq3 : ∀ a b, (T.τ3 * T.τ3 - 1) a b ∈ I
  sqJ : ∀ a b, (T.J * T.J - 1) a b ∈ I
  detJ : T.J.det + 1 ∈ I
  c0 : ∀ a b, (T.τ1 * D.e0 - D.e0 * T.τ0) a b ∈ I
  c1 : ∀ a b, (T.τ2 * D.e1 - D.e1 * T.τ1) a b ∈ I
  c2 : ∀ a b, (T.τ3 * D.e2 - D.e2 * T.τ2) a b ∈ I
  cF : ∀ a b, (T.τ2 * D.gF - D.gF * T.J) a b ∈ I
  cS : ∀ a b, (T.τ2 * D.gS + D.gS * T.J) a b ∈ I
  pFS : ∀ a b, (D.bFS - T.ε • (e2Mat R * T.J)) a b ∈ I
  pSF : ∀ a b, (D.bSF - D.bFSᵀ) a b ∈ I

theorem mat_eq_zero_iff {m n : Type*} (M : Matrix m n R) :
    M = 0 ↔ ∀ a b, M a b ∈ (⊥ : Ideal R) := by
  constructor
  · rintro rfl a b; exact Ideal.zero_mem _
  · intro h; exact Matrix.ext fun a b => Ideal.mem_bot.1 (h a b)

/-- Exact identities are the identities modulo `⊥`. Kind: PROVED. -/
theorem holds_iff_holdsMod_bot (D : SwData R ι0 ι1 ι2 ι3) (T : InvData R ι0 ι1 ι2 ι3) :
    T.Holds D ↔ T.HoldsMod ⊥ D := by
  constructor
  · intro h
    exact ⟨(mat_eq_zero_iff _).1 h.sq0, (mat_eq_zero_iff _).1 h.sq1,
      (mat_eq_zero_iff _).1 h.sq2, (mat_eq_zero_iff _).1 h.sq3, (mat_eq_zero_iff _).1 h.sqJ,
      by rw [h.detJ]; exact Ideal.zero_mem _, (mat_eq_zero_iff _).1 h.c0,
      (mat_eq_zero_iff _).1 h.c1, (mat_eq_zero_iff _).1 h.c2, (mat_eq_zero_iff _).1 h.cF,
      (mat_eq_zero_iff _).1 h.cS, (mat_eq_zero_iff _).1 h.pFS, (mat_eq_zero_iff _).1 h.pSF⟩
  · intro h
    exact ⟨(mat_eq_zero_iff _).2 h.sq0, (mat_eq_zero_iff _).2 h.sq1,
      (mat_eq_zero_iff _).2 h.sq2, (mat_eq_zero_iff _).2 h.sq3, (mat_eq_zero_iff _).2 h.sqJ,
      Ideal.mem_bot.1 h.detJ, (mat_eq_zero_iff _).2 h.c0, (mat_eq_zero_iff _).2 h.c1,
      (mat_eq_zero_iff _).2 h.c2, (mat_eq_zero_iff _).2 h.cF, (mat_eq_zero_iff _).2 h.cS,
      (mat_eq_zero_iff _).2 h.pFS, (mat_eq_zero_iff _).2 h.pSF⟩

end Identities

/-- **Base change of the involution data.** Kind: definition. -/
def map (f : R →+* S) (T : InvData R ι0 ι1 ι2 ι3) : InvData S ι0 ι1 ι2 ι3 where
  ε := f T.ε
  J := T.J.map f
  τ0 := T.τ0.map f
  τ1 := T.τ1.map f
  τ2 := T.τ2.map f
  τ3 := T.τ3.map f

section Res

variable (f : R →+* S)

theorem res_sq {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n R) :
    M.map f * M.map f - 1 = (M * M - 1).map f := by
  rw [Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_one _ (map_zero f) (map_one f)]

theorem res_comm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m m R) (B : Matrix m n R)
    (C : Matrix n n R) : A.map f * B.map f - B.map f * C.map f = (A * B - B * C).map f := by
  rw [Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul]

theorem res_comm' {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m m R) (B : Matrix m n R)
    (C : Matrix n n R) : A.map f * B.map f + B.map f * C.map f = (A * B + B * C).map f := by
  rw [Matrix.map_add _ (map_add f), Matrix.map_mul, Matrix.map_mul]

theorem res_det [DecidableEq ι1] (T : InvData R ι0 ι1 ι2 ι3) :
    (T.map f).J.det + 1 = f (T.J.det + 1) := by
  rw [map_add, map_one, RingHom.map_det, RingHom.mapMatrix_apply]; rfl

theorem res_pFS (D : SwData R ι0 ι1 ι2 ι3) (T : InvData R ι0 ι1 ι2 ι3) :
    (D.map f).bFS - (T.map f).ε • (e2Mat S * (T.map f).J) =
      (D.bFS - T.ε • (e2Mat R * T.J)).map f := by
  rw [Matrix.map_sub _ (map_sub f), Matrix.map_smul' _ _ _ (map_mul f), Matrix.map_mul,
    e2Mat_map]; rfl

theorem res_pSF (D : SwData R ι0 ι1 ι2 ι3) :
    (D.map f).bSF - (D.map f).bFSᵀ = (D.bSF - D.bFSᵀ).map f := by
  rw [Matrix.map_sub _ (map_sub f), transpose_map]; rfl

/-- **The identities modulo an ideal are preserved by base change.** Kind: PROVED. -/
theorem HoldsMod.map [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3] [DecidableEq ι0]
    [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3] {I : Ideal R} {J : Ideal S}
    (hIJ : ∀ x ∈ I, f x ∈ J)
    {D : SwData R ι0 ι1 ι2 ι3} {T : InvData R ι0 ι1 ι2 ι3} (h : T.HoldsMod I D) :
    (T.map f).HoldsMod J (D.map f) where
  sq0 a b := by
    show (T.τ0.map f * T.τ0.map f - 1) a b ∈ J
    rw [res_sq]; exact hIJ _ (h.sq0 a b)
  sq1 a b := by
    show (T.τ1.map f * T.τ1.map f - 1) a b ∈ J
    rw [res_sq]; exact hIJ _ (h.sq1 a b)
  sq2 a b := by
    show (T.τ2.map f * T.τ2.map f - 1) a b ∈ J
    rw [res_sq]; exact hIJ _ (h.sq2 a b)
  sq3 a b := by
    show (T.τ3.map f * T.τ3.map f - 1) a b ∈ J
    rw [res_sq]; exact hIJ _ (h.sq3 a b)
  sqJ a b := by
    show (T.J.map f * T.J.map f - 1) a b ∈ J
    rw [res_sq]; exact hIJ _ (h.sqJ a b)
  detJ := by rw [res_det]; exact hIJ _ h.detJ
  c0 a b := by
    show (T.τ1.map f * D.e0.map f - D.e0.map f * T.τ0.map f) a b ∈ J
    rw [res_comm]; exact hIJ _ (h.c0 a b)
  c1 a b := by
    show (T.τ2.map f * D.e1.map f - D.e1.map f * T.τ1.map f) a b ∈ J
    rw [res_comm]; exact hIJ _ (h.c1 a b)
  c2 a b := by
    show (T.τ3.map f * D.e2.map f - D.e2.map f * T.τ2.map f) a b ∈ J
    rw [res_comm]; exact hIJ _ (h.c2 a b)
  cF a b := by
    show (T.τ2.map f * D.gF.map f - D.gF.map f * T.J.map f) a b ∈ J
    rw [res_comm]; exact hIJ _ (h.cF a b)
  cS a b := by
    show (T.τ2.map f * D.gS.map f + D.gS.map f * T.J.map f) a b ∈ J
    rw [res_comm']; exact hIJ _ (h.cS a b)
  pFS a b := by rw [res_pFS]; exact hIJ _ (h.pFS a b)
  pSF a b := by rw [res_pSF]; exact hIJ _ (h.pSF a b)

/-- **The identities are preserved by base change.** Kind: PROVED. -/
theorem holds_map [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3] [DecidableEq ι0]
    [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3] {D : SwData R ι0 ι1 ι2 ι3}
    {T : InvData R ι0 ι1 ι2 ι3} (h : T.Holds D) :
    (T.map f).Holds (D.map f) := by
  rw [holds_iff_holdsMod_bot] at h ⊢
  exact h.map f fun x hx => by rw [Ideal.mem_bot.1 hx, map_zero]; exact Ideal.zero_mem _

end Res

/-! ### The inner limit -/

section Limit

open ZInQ.Manuscript.RC.Limits

/-- The sequence of stage involution data over the product ring `ℕ → R`. Kind: definition. -/
def seq (T : ℕ → InvData R ι0 ι1 ι2 ι3) : InvData (ℕ → R) ι0 ι1 ι2 ι3 where
  ε := fun i => (T i).ε
  J := Matrix.of fun a b i => (T i).J a b
  τ0 := Matrix.of fun a b i => (T i).τ0 a b
  τ1 := Matrix.of fun a b i => (T i).τ1 a b
  τ2 := Matrix.of fun a b i => (T i).τ2 a b
  τ3 := Matrix.of fun a b i => (T i).τ3 a b

theorem seq_map_eval (T : ℕ → InvData R ι0 ι1 ι2 ι3) (i : ℕ) :
    (seq T).map (Pi.evalRingHom (fun _ => R) i) = T i := rfl

variable [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R]

/-- **The inner limit of the involution data**: the entrywise ultralimit along `U`
(tex 4444–4448). Kind: definition. -/
def ulim (U : Ultrafilter ℕ) (T : ℕ → InvData R ι0 ι1 ι2 ι3) : InvData R ι0 ι1 ι2 ι3 :=
  (seq T).map (ulimHom U)

/-- **The involution identities survive the inner limit**: if the stage data satisfy them modulo
the stage ideals for `U`-many stages, the ultralimit data satisfy them exactly on the ultralimit
diagram. Kind: PROVED. -/
theorem holds_ulim [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3] [DecidableEq ι0]
    [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3] {I : ℕ → Ideal R}
    (hI : IdealsTendToZero I) {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite)
    (D : ℕ → SwData R ι0 ι1 ι2 ι3) (T : ℕ → InvData R ι0 ι1 ι2 ι3)
    (h : ∀ᶠ i in (U : Filter ℕ), (T i).HoldsMod (I i) (D i)) :
    (ulim U T).Holds (SwData.ulimD U D) := by
  rw [holds_iff_holdsMod_bot]
  refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_, fun a b => ?_, fun a b => ?_, ?_,
    fun a b => ?_, fun a b => ?_, fun a b => ?_, fun a b => ?_, fun a b => ?_, fun a b => ?_,
    fun a b => ?_⟩
  · show ((seq T).τ0.map (ulimHom U) * (seq T).τ0.map (ulimHom U) - 1) a b ∈ ⊥
    rw [res_sq]
    exact SwData.map_ulimHom_mem_bot hI hU _ (fun i => (T i).τ0 * (T i).τ0 - 1)
      (fun i => by rw [← res_sq]; rfl) (h.mono fun i hi => hi.sq0) a b
  · show ((seq T).τ1.map (ulimHom U) * (seq T).τ1.map (ulimHom U) - 1) a b ∈ ⊥
    rw [res_sq]
    exact SwData.map_ulimHom_mem_bot hI hU _ (fun i => (T i).τ1 * (T i).τ1 - 1)
      (fun i => by rw [← res_sq]; rfl) (h.mono fun i hi => hi.sq1) a b
  · show ((seq T).τ2.map (ulimHom U) * (seq T).τ2.map (ulimHom U) - 1) a b ∈ ⊥
    rw [res_sq]
    exact SwData.map_ulimHom_mem_bot hI hU _ (fun i => (T i).τ2 * (T i).τ2 - 1)
      (fun i => by rw [← res_sq]; rfl) (h.mono fun i hi => hi.sq2) a b
  · show ((seq T).τ3.map (ulimHom U) * (seq T).τ3.map (ulimHom U) - 1) a b ∈ ⊥
    rw [res_sq]
    exact SwData.map_ulimHom_mem_bot hI hU _ (fun i => (T i).τ3 * (T i).τ3 - 1)
      (fun i => by rw [← res_sq]; rfl) (h.mono fun i hi => hi.sq3) a b
  · show ((seq T).J.map (ulimHom U) * (seq T).J.map (ulimHom U) - 1) a b ∈ ⊥
    rw [res_sq]
    exact SwData.map_ulimHom_mem_bot hI hU _ (fun i => (T i).J * (T i).J - 1)
      (fun i => by rw [← res_sq]; rfl) (h.mono fun i hi => hi.sqJ) a b
  · rw [ulim, res_det, ulimHom_apply, Ideal.mem_bot]
    refine ulim_eq_zero_of_mem hI hU (h.mono fun i hi => ?_)
    have e : ((seq T).J.det + 1) i = (T i).J.det + 1 := by
      have := res_det (Pi.evalRingHom (fun _ => R) i) (seq T)
      rw [seq_map_eval] at this
      exact this.symm
    rw [e]; exact hi.detJ
  · show ((seq T).τ1.map (ulimHom U) * (SwData.seq D).e0.map (ulimHom U) -
      (SwData.seq D).e0.map (ulimHom U) * (seq T).τ0.map (ulimHom U)) a b ∈ ⊥
    rw [res_comm]
    exact SwData.map_ulimHom_mem_bot hI hU _ (fun i => (T i).τ1 * (D i).e0 - (D i).e0 * (T i).τ0)
      (fun i => by rw [← res_comm]; rfl) (h.mono fun i hi => hi.c0) a b
  · show ((seq T).τ2.map (ulimHom U) * (SwData.seq D).e1.map (ulimHom U) -
      (SwData.seq D).e1.map (ulimHom U) * (seq T).τ1.map (ulimHom U)) a b ∈ ⊥
    rw [res_comm]
    exact SwData.map_ulimHom_mem_bot hI hU _ (fun i => (T i).τ2 * (D i).e1 - (D i).e1 * (T i).τ1)
      (fun i => by rw [← res_comm]; rfl) (h.mono fun i hi => hi.c1) a b
  · show ((seq T).τ3.map (ulimHom U) * (SwData.seq D).e2.map (ulimHom U) -
      (SwData.seq D).e2.map (ulimHom U) * (seq T).τ2.map (ulimHom U)) a b ∈ ⊥
    rw [res_comm]
    exact SwData.map_ulimHom_mem_bot hI hU _ (fun i => (T i).τ3 * (D i).e2 - (D i).e2 * (T i).τ2)
      (fun i => by rw [← res_comm]; rfl) (h.mono fun i hi => hi.c2) a b
  · show ((seq T).τ2.map (ulimHom U) * (SwData.seq D).gF.map (ulimHom U) -
      (SwData.seq D).gF.map (ulimHom U) * (seq T).J.map (ulimHom U)) a b ∈ ⊥
    rw [res_comm]
    exact SwData.map_ulimHom_mem_bot hI hU _ (fun i => (T i).τ2 * (D i).gF - (D i).gF * (T i).J)
      (fun i => by rw [← res_comm]; rfl) (h.mono fun i hi => hi.cF) a b
  · show ((seq T).τ2.map (ulimHom U) * (SwData.seq D).gS.map (ulimHom U) +
      (SwData.seq D).gS.map (ulimHom U) * (seq T).J.map (ulimHom U)) a b ∈ ⊥
    rw [res_comm']
    exact SwData.map_ulimHom_mem_bot hI hU _ (fun i => (T i).τ2 * (D i).gS + (D i).gS * (T i).J)
      (fun i => by rw [← res_comm']; rfl) (h.mono fun i hi => hi.cS) a b
  · rw [ulim, SwData.ulimD, res_pFS]
    exact SwData.map_ulimHom_mem_bot hI hU _ _
      (fun i => by rw [← res_pFS, seq_map_eval, SwData.seq_map_eval])
      (h.mono fun i hi => hi.pFS) a b
  · rw [SwData.ulimD, res_pSF]
    exact SwData.map_ulimHom_mem_bot hI hU _ _
      (fun i => by rw [← res_pSF, SwData.seq_map_eval])
      (h.mono fun i hi => hi.pSF) a b

end Limit

end InvData

/-- **Retained involution data on a fixed diagram** `D`: data with their identities.
Kind: definition. -/
structure SwInv {R : Type*} [CommRing R] {ι0 ι1 ι2 ι3 : Type*} [Fintype ι0] [Fintype ι1]
    [Fintype ι2] [Fintype ι3] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
    (D : SwData R ι0 ι1 ι2 ι3) where
  /-- the involution data -/
  T : InvData R ι0 ι1 ι2 ι3
  /-- their identities on `D` -/
  holds : T.Holds D

namespace SwInv

variable {R S : Type*} [CommRing R] [CommRing S] {ι0 ι1 ι2 ι3 : Type*} [Fintype ι0] [Fintype ι1]
  [Fintype ι2] [Fintype ι3] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]

/-- **Base change of retained involution data** along a ring homomorphism. Kind: definition
(PROVED field). -/
def map (f : R →+* S) {D : SwData R ι0 ι1 ι2 ι3} (X : SwInv D) : SwInv (D.map f) where
  T := X.T.map f
  holds := InvData.holds_map f X.holds

open ZInQ.Manuscript.RC.Limits in
/-- **Retained involution data on the inner limit**: stage data satisfying the identities modulo
the stage ideals for `U`-many stages give involution data on the ultralimit diagram
(tex 4444–4449, 5055–5059). Kind: definition (PROVED field). -/
def ulim [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R]
    {I : ℕ → Ideal R} (hI : IdealsTendToZero I) {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ cofinite) (D : ℕ → SwData R ι0 ι1 ι2 ι3)
    (T : ℕ → InvData R ι0 ι1 ι2 ι3) (h : ∀ᶠ i in (U : Filter ℕ), (T i).HoldsMod (I i) (D i)) :
    SwInv (SwData.ulimD U D) where
  T := InvData.ulim U T
  holds := InvData.holds_ulim hI hU D T h

end SwInv

/-! ### Over a field: the relaxed image in the sign-plane coordinates -/

namespace SwData

section FieldPairing

variable {k : Type*} [Field k] {ι0 ι1 ι2 ι3 : Type*}

/-- The identification `F × S ≃ (F ⊕ S → k)` of the sign-plane library with the lane's
coordinates. Kind: definition. -/
def ofProd : ((Fin 2 → k) × (Fin 2 → k)) →ₗ[k] (Wd → k) where
  toFun p := Sum.elim p.1 p.2
  map_add' p q := by ext (i | i) <;> rfl
  map_smul' r p := by ext (i | i) <;> rfl

theorem ofProd_apply (p : (Fin 2 → k) × (Fin 2 → k)) : ofProd p = Sum.elim p.1 p.2 := rfl

theorem eq_ofProd (w : Wd → k) : w = ofProd (w ∘ Sum.inl, w ∘ Sum.inr) := by
  ext (i | i) <;> rfl

variable (D : SwData k ι0 ι1 ι2 ι3)

/-- **The relaxed localization image `U` in the coordinates `F × S`**. Kind: definition. -/
def relImgP [Fintype ι1] [Fintype ι2] : Submodule k ((Fin 2 → k) × (Fin 2 → k)) :=
  D.relImg.comap ofProd

theorem mem_relImgP [Fintype ι1] [Fintype ι2] (p : (Fin 2 → k) × (Fin 2 → k)) :
    p ∈ D.relImgP ↔ ofProd p ∈ D.relImg := Iff.rfl

/-- **The transported pairing is the symmetric local pairing**: with `b_FS = ε Ω J` and
`b_SF = b_FSᵀ`, `⟨(x, y), (x', y')⟩_β = ε e₂(x, J y') + ε e₂(x', J y)` (tex 5035–5043).
Kind: PROVED. -/
theorem dot_β_ofProd (T : InvData k ι0 ι1 ι2 ι3) (hFS : D.bFS = T.ε • (e2Mat k * T.J))
    (hSF : D.bSF = D.bFSᵀ) (p q : (Fin 2 → k) × (Fin 2 → k)) :
    ofProd p ⬝ᵥ (D.β *ᵥ ofProd q) = localPair T.ε T.J.mulVecLin p q := by
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  rw [β, hSF, hFS]
  simp [ofProd, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
    localPair, crossPair, e₂_apply, mulVec, e2Mat, vecMul]
  ring

/-- **`U = U^⊥` for the local pairing `localPair ε J`** (tex 5067–5071), from the lane's
`mem_relImg_iff` and the pairing identities. Kind: PROVED. -/
theorem mem_relImgP_iff [Fintype ι1] [Fintype ι2] [Fintype ι3] [DecidableEq ι1] [DecidableEq ι2]
    (h : D.Holds) (T : InvData k ι0 ι1 ι2 ι3) (hFS : D.bFS = T.ε • (e2Mat k * T.J))
    (hSF : D.bSF = D.bFSᵀ) (p : (Fin 2 → k) × (Fin 2 → k)) :
    p ∈ D.relImgP ↔ ∀ q ∈ D.relImgP, localPair T.ε T.J.mulVecLin p q = 0 := by
  rw [mem_relImgP, D.mem_relImg_iff h]
  constructor
  · intro H q hq
    rw [← D.dot_β_ofProd T hFS hSF]
    exact H _ hq
  · intro H u hu
    rw [eq_ofProd u] at hu ⊢
    rw [D.dot_β_ofProd T hFS hSF]
    exact H _ hu

end FieldPairing

section FieldInvolution

variable {k : Type*} [Field k] {ι0 ι1 ι2 ι3 : Type*} (D : SwData k ι0 ι1 ι2 ι3)

theorem g_mulVec_ofProd [Fintype ι1] (q : (Fin 2 → k) × (Fin 2 → k)) :
    D.g *ᵥ ofProd q = D.gF *ᵥ q.1 + D.gS *ᵥ q.2 := by
  rw [g, fromCols_mulVec]; rfl

/-- **The relaxed image is stable under the involution** `(x, y) ↦ (J x, −J y)` (tex 5055–5059,
5083): the conjugation is a chain map of the relaxed complex acting by `J` on `F` and `−J` on `S`.
Kind: PROVED. -/
theorem relImgP_stable [Fintype ι1] [Fintype ι2] (T : InvData k ι0 ι1 ι2 ι3)
    (hc1 : T.τ2 * D.e1 = D.e1 * T.τ1) (hcF : T.τ2 * D.gF = D.gF * T.J)
    (hcS : T.τ2 * D.gS = -(D.gS * T.J)) (p : (Fin 2 → k) × (Fin 2 → k)) (hp : p ∈ D.relImgP) :
    ((T.J.mulVecLin p.1, -T.J.mulVecLin p.2) : (Fin 2 → k) × (Fin 2 → k)) ∈ D.relImgP := by
  rw [mem_relImgP, mem_relImg] at hp ⊢
  obtain ⟨b, hb⟩ := hp
  refine ⟨T.τ1 *ᵥ b, ?_⟩
  rw [g_mulVec_ofProd] at hb ⊢
  have h := congrArg (fun v => T.τ2 *ᵥ v) hb
  simp only [mulVec_add, mulVec_mulVec, hc1, hcF, hcS, mulVec_zero] at h
  rw [← mulVec_mulVec, ← mulVec_mulVec, neg_mulVec, ← mulVec_mulVec] at h
  simpa only [mulVecLin_apply, mulVec_neg] using h

/-- `J² = 1` as linear maps. Kind: PROVED. -/
theorem J_comp_J [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
    [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3]
    {T : InvData k ι0 ι1 ι2 ι3} (hT : T.Holds D) :
    T.J.mulVecLin ∘ₗ T.J.mulVecLin = LinearMap.id := by
  rw [← Matrix.mulVecLin_mul, sub_eq_zero.1 hT.sqJ, Matrix.mulVecLin_one]

/-- `det J = −1` as a linear map. Kind: PROVED. -/
theorem det_J [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
    [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3]
    {T : InvData k ι0 ι1 ι2 ι3} (hT : T.Holds D) : LinearMap.det T.J.mulVecLin = -1 := by
  rw [← Matrix.toLin'_apply', LinearMap.det_toLin']
  exact eq_neg_of_add_eq_zero_left hT.detJ

/-- The pairing unit is nonzero at the fibre: the cross block `b_SF = ε (Ω J)ᵀ` is invertible.
Kind: PROVED. -/
theorem eps_ne_zero [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
    [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3] (h : D.Holds)
    {T : InvData k ι0 ι1 ι2 ι3} (hT : T.Holds D) : T.ε ≠ 0 := by
  intro h0
  have hc := sub_eq_zero.1 h.cross
  rw [sub_eq_zero.1 hT.pSF, sub_eq_zero.1 hT.pFS, h0, zero_smul, transpose_zero,
    Matrix.zero_mul] at hc
  exact zero_ne_one hc

/-- The `+` part `U_+ = U ∩ H_+` of the relaxed image. Kind: definition. -/
def Up [Fintype ι1] [Fintype ι2] (ep em : Fin 2 → k) : Submodule k ((Fin 2 → k) × (Fin 2 → k)) :=
  D.relImgP ⊓ signPlane ep em

/-- The `−` part `U_- = U ∩ H_-` of the relaxed image. Kind: definition. -/
def Um [Fintype ι1] [Fintype ι2] (ep em : Fin 2 → k) : Submodule k ((Fin 2 → k) × (Fin 2 → k)) :=
  D.relImgP ⊓ signPlane em ep

/-- **Each sign part `U_±` is its own annihilator in its sign plane `H_±`** (tex 5083–5085),
from `U = U^⊥` (`mem_relImgP_iff`) and the stability of `U` under the involution, through the
repo's `selfAnnihilating_sign_parts`. Kind: PROVED. -/
theorem selfAnn_sign_parts [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
    [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3] (h2 : (2 : k) ≠ 0) (h : D.Holds)
    {T : InvData k ι0 ι1 ι2 ι3} (hT : T.Holds D) {ep em : Fin 2 → k}
    (hp : T.J.mulVecLin ep = ep) (hm : T.J.mulVecLin em = -em) (he : e₂ ep em ≠ 0) :
    IsSelfAnnihilatingIn T.ε T.J.mulVecLin (signPlane ep em) (D.Up ep em) ∧
      IsSelfAnnihilatingIn T.ε T.J.mulVecLin (signPlane em ep) (D.Um ep em) :=
  selfAnnihilating_sign_parts h2 T.ε T.J.mulVecLin (D.J_comp_J hT) ep em hp hm he D.relImgP
    (fun u hu => D.relImgP_stable T (sub_eq_zero.1 hT.c1) (sub_eq_zero.1 hT.cF)
      (eq_neg_of_add_eq_zero_left hT.cS) u hu)
    (D.mem_relImgP_iff h T (sub_eq_zero.1 hT.pFS) (sub_eq_zero.1 hT.pSF))

end FieldInvolution

end SwData

/-! ### Sign parts and the signed sequences (5.5a) -/

section Signs

variable {k : Type*} [Field k]

/-- The `δ`-part `{x ∈ W | σ x = δ x}` of a submodule under an endomorphism. Kind: definition. -/
def signPart {V : Type*} [AddCommGroup V] [Module k V] (σ : V →ₗ[k] V) (δ : k)
    (W : Submodule k V) : Submodule k V :=
  W ⊓ LinearMap.ker (σ - δ • LinearMap.id)

theorem mem_signPart {V : Type*} [AddCommGroup V] [Module k V] (σ : V →ₗ[k] V) (δ : k)
    (W : Submodule k V) (x : V) : x ∈ signPart σ δ W ↔ x ∈ W ∧ σ x = δ • x := by
  simp [signPart, sub_eq_zero]

/-- **The sign decomposition of a stable subspace** under an involution, `2 ≠ 0`:
`dim W = dim W^+ + dim W^-`. Kind: PROVED. -/
theorem finrank_eq_signPart_add {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (h2 : (2 : k) ≠ 0) (σ : V →ₗ[k] V) (hσ : ∀ x, σ (σ x) = x) (W : Submodule k V)
    (hW : ∀ x ∈ W, σ x ∈ W) :
    finrank k W = finrank k (signPart σ 1 W) + finrank k (signPart σ (-1) W) := by
  have hinf : signPart σ 1 W ⊓ signPart σ (-1) W = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.1 hx
    have e1 := ((mem_signPart _ _ _ _).1 hx1).2
    have e2 := ((mem_signPart _ _ _ _).1 hx2).2
    have h2x : (2 : k) • x = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← one_smul k x]
      rw [← e1, e2, neg_one_smul, neg_add_cancel]
    rw [Submodule.mem_bot]
    exact (smul_eq_zero.1 h2x).resolve_left h2
  have hsup : signPart σ 1 W ⊔ signPart σ (-1) W = W := by
    refine le_antisymm (sup_le inf_le_left inf_le_left) (fun x hx => ?_)
    refine Submodule.mem_sup.2 ⟨(2⁻¹ : k) • (x + σ x), (mem_signPart _ _ _ _).2
      ⟨W.smul_mem _ (W.add_mem hx (hW x hx)), ?_⟩, (2⁻¹ : k) • (x - σ x),
      (mem_signPart _ _ _ _).2 ⟨W.smul_mem _ (W.sub_mem hx (hW x hx)), ?_⟩, ?_⟩
    · rw [map_smul, map_add, hσ, one_smul, add_comm]
    · rw [map_smul, map_sub, hσ, neg_one_smul, ← smul_neg, neg_sub]
    · rw [← smul_add, add_add_sub_cancel, ← two_smul k x, smul_smul, inv_mul_cancel₀ h2,
        one_smul]
  have := Submodule.finrank_sup_add_finrank_inf_eq (signPart σ 1 W) (signPart σ (-1) W)
  rw [hsup, hinf, finrank_bot, add_zero] at this
  exact this

theorem fromBlocks_mulVec_diag {ι1 n : Type*} [Fintype ι1] [Fintype n] (T1 : Matrix ι1 ι1 k)
    (T : Matrix n n k) (c : ι1 ⊕ n → k) :
    fromBlocks T1 0 0 T *ᵥ c = Sum.elim (T1 *ᵥ (c ∘ Sum.inl)) (T *ᵥ (c ∘ Sum.inr)) := by
  rw [fromBlocks_mulVec]; simp

/-- **Signed cycles of an extension by a plane** (the sign parts of (5.5a), tex 5072–5085): for
an involution `T¹ ⊕ T` of `B¹ ⊕ X` compatible with `[A | G]` through `T²`, and `2 ≠ 0`,
`dim ker[A | G]^δ = dim (ker A)^δ + dim (image of the cycles in X)^δ`. The surjectivity onto the
`δ`-part of the image averages a lift. Kind: PROVED. -/
theorem finrank_signPart_ker_fromCols {ι1 ι2 n : Type*} [Fintype ι1] [Fintype ι2] [Fintype n]
    [DecidableEq ι1] [DecidableEq n] (h2 : (2 : k) ≠ 0) (A : Matrix ι2 ι1 k) (G : Matrix ι2 n k)
    (T1 : Matrix ι1 ι1 k) (T2 : Matrix ι2 ι2 k) (T : Matrix n n k) (δ : k) (hδ : δ * δ = 1)
    (h1 : T1 * T1 = 1) (hA : T2 * A = A * T1) (hG : T2 * G = G * T) (L : Submodule k (n → k))
    (hL : ∀ f, f ∈ L ↔ T *ᵥ f = δ • f) :
    finrank k (signPart (fromBlocks T1 0 0 T).mulVecLin δ
        (LinearMap.ker (fromCols A G).mulVecLin)) =
      finrank k (signPart T1.mulVecLin δ (LinearMap.ker A.mulVecLin)) +
        finrank k ↥((LinearMap.ker (fromCols A G).mulVecLin).map SwData.projR ⊓ L) := by
  set Z := LinearMap.ker (fromCols A G).mulVecLin with hZdef
  set σ := (fromBlocks T1 0 0 T).mulVecLin with hσdef
  have hσ : ∀ c : ι1 ⊕ n → k, σ c = Sum.elim (T1 *ᵥ (c ∘ Sum.inl)) (T *ᵥ (c ∘ Sum.inr)) := by
    intro c; rw [hσdef, mulVecLin_apply, fromBlocks_mulVec_diag]
  have hZ : ∀ c, c ∈ Z ↔ A *ᵥ (c ∘ Sum.inl) + G *ᵥ (c ∘ Sum.inr) = 0 := by
    intro c; rw [hZdef, LinearMap.mem_ker, mulVecLin_apply, fromCols_mulVec]
  set Zs := signPart σ δ Z with hZsdef
  let π : Zs →ₗ[k] (n → k) := SwData.projR ∘ₗ Zs.subtype
  have hπ : LinearMap.range π = Z.map SwData.projR ⊓ L := by
    ext f
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨hzZ, hzσ⟩ := (mem_signPart _ _ _ _).1 z.2
      refine Submodule.mem_inf.2 ⟨⟨z.1, hzZ, rfl⟩, (hL _).2 ?_⟩
      have := congrArg (fun c : ι1 ⊕ n → k => c ∘ Sum.inr) hzσ
      rw [hσ] at this
      exact this
    · intro hf
      obtain ⟨⟨c, hc, rfl⟩, hfL⟩ := Submodule.mem_inf.1 hf
      have hTf : T *ᵥ (c ∘ Sum.inr) = δ • (c ∘ Sum.inr) := (hL _).1 hfL
      have hc' := (hZ c).1 hc
      set b := c ∘ Sum.inl
      set f := c ∘ Sum.inr
      have hAb : A *ᵥ b = -(G *ᵥ f) := eq_neg_of_add_eq_zero_left hc'
      have key : A *ᵥ (T1 *ᵥ b) = -(δ • (G *ᵥ f)) := by
        rw [mulVec_mulVec, ← hA, ← mulVec_mulVec, hAb, mulVec_neg, mulVec_mulVec, hG,
          ← mulVec_mulVec, hTf, mulVec_smul]
      set b' := (2⁻¹ : k) • (b + δ • (T1 *ᵥ b)) with hb'def
      have hb'A : A *ᵥ b' + G *ᵥ f = 0 := by
        rw [hb'def, mulVec_smul, mulVec_add, mulVec_smul, key, hAb, smul_neg, smul_smul, hδ,
          one_smul, ← neg_add, ← two_smul k, smul_neg, smul_smul, inv_mul_cancel₀ h2, one_smul,
          neg_add_cancel]
      have hb'T : T1 *ᵥ b' = δ • b' := by
        rw [hb'def, mulVec_smul, mulVec_add, mulVec_smul, mulVec_mulVec, h1, one_mulVec,
          smul_comm δ (2⁻¹ : k) (b + δ • (T1 *ᵥ b))]
        congr 1
        rw [smul_add, smul_smul, hδ, one_smul, add_comm]
      refine ⟨⟨Sum.elim b' f, (mem_signPart _ _ _ _).2 ⟨(hZ _).2 ?_, ?_⟩⟩, rfl⟩
      · rw [Sum.elim_comp_inl, Sum.elim_comp_inr]; exact hb'A
      · rw [hσ, Sum.elim_comp_inl, Sum.elim_comp_inr, hb'T, hTf]
        ext (i | i) <;> rfl
  let ι : signPart T1.mulVecLin δ (LinearMap.ker A.mulVecLin) →ₗ[k] Zs :=
    { toFun := fun b => ⟨Sum.elim b.1 0, by
        obtain ⟨hbk, hbT⟩ := (mem_signPart _ _ _ _).1 b.2
        rw [LinearMap.mem_ker, mulVecLin_apply] at hbk
        rw [mulVecLin_apply] at hbT
        refine (mem_signPart _ _ _ _).2 ⟨(hZ _).2 ?_, ?_⟩
        · rw [Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, add_zero]; exact hbk
        · rw [hσ, Sum.elim_comp_inl, Sum.elim_comp_inr, hbT, mulVec_zero]
          ext (i | i) <;> simp⟩
      map_add' := fun a b => by ext (i | i) <;> simp
      map_smul' := fun r a => by ext (i | i) <;> simp }
  have hι : Function.Injective ι := by
    intro a b hab
    ext i
    have := congrArg (fun z : Zs => z.1 (Sum.inl i)) hab
    simpa [ι] using this
  have hker : LinearMap.range ι = LinearMap.ker π := by
    ext z
    constructor
    · rintro ⟨b, rfl⟩
      rw [LinearMap.mem_ker]
      funext j
      rfl
    · intro hz
      rw [LinearMap.mem_ker] at hz
      have hz2 : z.1 ∘ Sum.inr = 0 := hz
      obtain ⟨hzZ, hzσ⟩ := (mem_signPart _ _ _ _).1 z.2
      have hzA : A *ᵥ (z.1 ∘ Sum.inl) = 0 := by
        have := (hZ _).1 hzZ
        rw [hz2, mulVec_zero, add_zero] at this
        exact this
      have hzT : T1 *ᵥ (z.1 ∘ Sum.inl) = δ • (z.1 ∘ Sum.inl) := by
        have := congrArg (fun c : ι1 ⊕ n → k => c ∘ Sum.inl) hzσ
        rw [hσ] at this
        exact this
      refine ⟨⟨z.1 ∘ Sum.inl, (mem_signPart _ _ _ _).2
        ⟨by rw [LinearMap.mem_ker, mulVecLin_apply]; exact hzA,
          by rw [mulVecLin_apply]; exact hzT⟩⟩, ?_⟩
      ext (i | i)
      · rfl
      · exact (congrFun hz2 i).symm
  have hrn := LinearMap.finrank_range_add_finrank_ker π
  rw [hπ, ← hker, LinearMap.finrank_range_of_inj hι] at hrn
  omega

/-- **Signed boundaries**: the `δ`-part of the boundaries `im [A; 0]` of an extension is that of
`im A`. Kind: PROVED. -/
theorem finrank_signPart_range_fromRows {ι0 ι1 n : Type*} [Fintype ι0] [Fintype ι1] [Fintype n]
    (A : Matrix ι1 ι0 k) (T1 : Matrix ι1 ι1 k) (T : Matrix n n k) (δ : k) :
    finrank k (signPart (fromBlocks T1 0 0 T).mulVecLin δ
        (LinearMap.range (fromRows A (0 : Matrix n ι0 k)).mulVecLin)) =
      finrank k (signPart T1.mulVecLin δ (LinearMap.range A.mulVecLin)) := by
  let e : (ι1 → k) →ₗ[k] (ι1 ⊕ n → k) :=
    { toFun := fun b => Sum.elim b 0
      map_add' := fun a b => by ext (i | i) <;> simp
      map_smul' := fun r a => by ext (i | i) <;> simp }
  have he : Function.Injective e := by
    intro a b hab
    funext i
    have := congrFun hab (Sum.inl i)
    simpa [e] using this
  have hr : signPart (fromBlocks T1 0 0 T).mulVecLin δ
      (LinearMap.range (fromRows A (0 : Matrix n ι0 k)).mulVecLin) =
      (signPart T1.mulVecLin δ (LinearMap.range A.mulVecLin)).map e := by
    ext x
    rw [mem_signPart, Submodule.mem_map]
    constructor
    · rintro ⟨⟨v, rfl⟩, hσ⟩
      have hx : (fromRows A (0 : Matrix n ι0 k)).mulVecLin v = Sum.elim (A *ᵥ v) 0 := by
        rw [mulVecLin_apply, fromRows_mulVec, zero_mulVec]
      rw [hx, mulVecLin_apply, fromBlocks_mulVec_diag, Sum.elim_comp_inl] at hσ
      refine ⟨A *ᵥ v, (mem_signPart _ _ _ _).2 ⟨⟨v, rfl⟩, ?_⟩, hx.symm⟩
      have := congrArg (fun c : ι1 ⊕ n → k => c ∘ Sum.inl) hσ
      rw [mulVecLin_apply]
      exact this
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨⟨v, rfl⟩, hbT⟩ := (mem_signPart _ _ _ _).1 hb
      rw [mulVecLin_apply] at hbT
      refine ⟨⟨v, ?_⟩, ?_⟩
      · rw [mulVecLin_apply, fromRows_mulVec, zero_mulVec]; rfl
      · rw [mulVecLin_apply, fromBlocks_mulVec_diag]
        show Sum.elim (T1 *ᵥ (A.mulVecLin v)) (T *ᵥ 0) = δ • Sum.elim (A.mulVecLin v) 0
        rw [hbT, mulVec_zero]
        ext (i | i) <;> simp
  rw [hr]
  exact (Submodule.equivMapOfInjective e he _).finrank_eq.symm

/-- **The sign parts of the degree-one cohomology add up** (with the boundaries inside the cycles
and both stable). Kind: PROVED. -/
theorem h1_eq_sign_add {ι0 ι1 ι2 n : Type*} [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype n]
    [DecidableEq ι1] [DecidableEq n] (h2 : (2 : k) ≠ 0) (A : Matrix ι2 ι1 k)
    (G : Matrix ι2 n k) (A0 : Matrix ι1 ι0 k) (T0 : Matrix ι0 ι0 k) (T1 : Matrix ι1 ι1 k)
    (T2 : Matrix ι2 ι2 k) (T : Matrix n n k) (h10 : A * A0 = 0) (h1 : T1 * T1 = 1)
    (hT : T * T = 1) (h0 : T1 * A0 = A0 * T0) (hA : T2 * A = A * T1) (hG : T2 * G = G * T) :
    finrank k (LinearMap.ker (fromCols A G).mulVecLin) -
        finrank k (LinearMap.range (fromRows A0 (0 : Matrix n ι0 k)).mulVecLin) =
      (finrank k (signPart (fromBlocks T1 0 0 T).mulVecLin 1
          (LinearMap.ker (fromCols A G).mulVecLin)) -
        finrank k (signPart (fromBlocks T1 0 0 T).mulVecLin 1
          (LinearMap.range (fromRows A0 (0 : Matrix n ι0 k)).mulVecLin))) +
      (finrank k (signPart (fromBlocks T1 0 0 T).mulVecLin (-1)
          (LinearMap.ker (fromCols A G).mulVecLin)) -
        finrank k (signPart (fromBlocks T1 0 0 T).mulVecLin (-1)
          (LinearMap.range (fromRows A0 (0 : Matrix n ι0 k)).mulVecLin))) := by
  set σ := (fromBlocks T1 0 0 T).mulVecLin with hσdef
  set Z := LinearMap.ker (fromCols A G).mulVecLin with hZdef
  set B := LinearMap.range (fromRows A0 (0 : Matrix n ι0 k)).mulVecLin with hBdef
  have hσ : ∀ c : ι1 ⊕ n → k, σ c = Sum.elim (T1 *ᵥ (c ∘ Sum.inl)) (T *ᵥ (c ∘ Sum.inr)) := by
    intro c; rw [hσdef, mulVecLin_apply, fromBlocks_mulVec_diag]
  have hσσ : ∀ c, σ (σ c) = c := by
    intro c
    rw [hσ, hσ, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_mulVec, mulVec_mulVec, h1, hT,
      one_mulVec, one_mulVec]
    ext (i | i) <;> rfl
  have hZ : ∀ c, c ∈ Z ↔ A *ᵥ (c ∘ Sum.inl) + G *ᵥ (c ∘ Sum.inr) = 0 := by
    intro c; rw [hZdef, LinearMap.mem_ker, mulVecLin_apply, fromCols_mulVec]
  have hBv : ∀ v, (fromRows A0 (0 : Matrix n ι0 k)).mulVecLin v = Sum.elim (A0 *ᵥ v) 0 := by
    intro v; rw [mulVecLin_apply, fromRows_mulVec, zero_mulVec]
  have hZs : ∀ c ∈ Z, σ c ∈ Z := by
    intro c hc
    rw [hZ] at hc ⊢
    rw [hσ, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_mulVec, mulVec_mulVec, ← hA, ← hG,
      ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_add, hc, mulVec_zero]
  have hBs : ∀ x ∈ B, σ x ∈ B := by
    rintro _ ⟨v, rfl⟩
    refine ⟨T0 *ᵥ v, ?_⟩
    rw [hBv, hBv, hσ, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, mulVec_mulVec,
      mulVec_mulVec, h0]
  have hBZ : B ≤ Z := by
    rintro _ ⟨v, rfl⟩
    rw [hZ, hBv, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, add_zero, mulVec_mulVec, h10,
      zero_mulVec]
  have eZ := finrank_eq_signPart_add h2 σ hσσ Z hZs
  have eB := finrank_eq_signPart_add h2 σ hσσ B hBs
  have l1 : finrank k (signPart σ 1 B) ≤ finrank k (signPart σ 1 Z) :=
    Submodule.finrank_mono (inf_le_inf_right _ hBZ)
  have l2 : finrank k (signPart σ (-1) B) ≤ finrank k (signPart σ (-1) Z) :=
    Submodule.finrank_mono (inf_le_inf_right _ hBZ)
  omega

end Signs

/-! ### The signed (5.5a) at the quadratic fibre and the packaging -/

namespace SwData

section SignedFibre

variable {k : Type*} [Field k] {ι0 ι1 ι2 ι3 : Type*} (D : SwData k ι0 ι1 ι2 ι3)
  (T : InvData k ι0 ι1 ι2 ι3)

/-- The involution `σ_F = τ¹ ⊕ J` on the degree-one term `B¹ ⊕ F` of `C_F`. Kind: definition. -/
def σF [Fintype ι1] : (ι1 ⊕ Fin 2 → k) →ₗ[k] (ι1 ⊕ Fin 2 → k) :=
  (fromBlocks T.τ1 0 0 T.J).mulVecLin

/-- The involution `σ_S = τ¹ ⊕ (−J)` on the degree-one term `B¹ ⊕ S` of `C_S`.
Kind: definition. -/
def σS [Fintype ι1] : (ι1 ⊕ Fin 2 → k) →ₗ[k] (ι1 ⊕ Fin 2 → k) :=
  (fromBlocks T.τ1 0 0 (-T.J)).mulVecLin

/-- The sign dimension `h¹(C_F)^δ = dim Z¹(C_F)^δ − dim B¹(C_F)^δ`. Kind: definition. -/
def h1FSign [Fintype ι0] [Fintype ι1] (δ : k) : ℕ :=
  finrank k (signPart (σF T) δ (LinearMap.ker (fromCols D.e1 D.gF).mulVecLin)) -
    finrank k (signPart (σF T) δ
      (LinearMap.range (fromRows D.e0 (0 : Matrix (Fin 2) ι0 k)).mulVecLin))

/-- The sign dimension `h¹(C_S)^δ = dim Z¹(C_S)^δ − dim B¹(C_S)^δ`. Kind: definition. -/
def h1SSign [Fintype ι0] [Fintype ι1] (δ : k) : ℕ :=
  finrank k (signPart (σS T) δ (LinearMap.ker (fromCols D.e1 D.gS).mulVecLin)) -
    finrank k (signPart (σS T) δ
      (LinearMap.range (fromRows D.e0 (0 : Matrix (Fin 2) ι0 k)).mulVecLin))

/-- The sign dimension `h¹(C_str)^δ = dim (ker e¹)^δ − dim (im e⁰)^δ` (the `K₀^δ` of the text).
Kind: definition. -/
def h1StrSign [Fintype ι0] [Fintype ι1] (δ : k) : ℕ :=
  finrank k (signPart T.τ1.mulVecLin δ (LinearMap.ker D.e1.mulVecLin)) -
    finrank k (signPart T.τ1.mulVecLin δ (LinearMap.range D.e0.mulVecLin))

theorem signPart_range_e0_le [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3] [DecidableEq ι2]
    (h : D.Holds) (δ : k) :
    finrank k (signPart T.τ1.mulVecLin δ (LinearMap.range D.e0.mulVecLin)) ≤
      finrank k (signPart T.τ1.mulVecLin δ (LinearMap.ker D.e1.mulVecLin)) := by
  refine Submodule.finrank_mono (inf_le_inf_right _ ?_)
  rintro _ ⟨v, rfl⟩
  rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, h.e10, zero_mulVec]

/-- **The signed (5.5a) for `C_F`**, in a general eigenline form: if `L` is the `δ`-eigenspace of
`J`, then `h¹(C_F)^δ = h¹(C_str)^δ + dim(U ∩ F ∩ L)`. Kind: PROVED. -/
theorem h1FSign_eq_aux [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
    [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3] (h2 : (2 : k) ≠ 0) (h : D.Holds)
    (hT : T.Holds D) (δ : k) (hδ : δ * δ = 1) (L : Submodule k (Fin 2 → k))
    (hL : ∀ f, f ∈ L ↔ T.J *ᵥ f = δ • f) :
    D.h1FSign T δ = D.h1StrSign T δ + finrank k ↥(D.UF ⊓ L) := by
  have hc := finrank_signPart_ker_fromCols h2 D.e1 D.gF T.τ1 T.τ2 T.J δ hδ
    (sub_eq_zero.1 hT.sq1) (sub_eq_zero.1 hT.c1) (sub_eq_zero.1 hT.cF) L hL
  have hb := finrank_signPart_range_fromRows D.e0 T.τ1 T.J δ
  have hle := D.signPart_range_e0_le T h δ
  unfold h1FSign h1StrSign σF
  rw [hc, hb]
  unfold UF
  omega

/-- **The signed (5.5a) for `C_S`**, in a general eigenline form: if `L` is the `δ`-eigenspace of
`−J`, then `h¹(C_S)^δ = h¹(C_str)^δ + dim(U ∩ S ∩ L)`. Kind: PROVED. -/
theorem h1SSign_eq_aux [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
    [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3] (h2 : (2 : k) ≠ 0) (h : D.Holds)
    (hT : T.Holds D) (δ : k) (hδ : δ * δ = 1) (L : Submodule k (Fin 2 → k))
    (hL : ∀ f, f ∈ L ↔ (-T.J) *ᵥ f = δ • f) :
    D.h1SSign T δ = D.h1StrSign T δ + finrank k ↥(D.US ⊓ L) := by
  have hc := finrank_signPart_ker_fromCols h2 D.e1 D.gS T.τ1 T.τ2 (-T.J) δ hδ
    (sub_eq_zero.1 hT.sq1) (sub_eq_zero.1 hT.c1)
    (by rw [Matrix.mul_neg]; exact eq_neg_of_add_eq_zero_left hT.cS) L hL
  have hb := finrank_signPart_range_fromRows D.e0 T.τ1 (-T.J) δ
  have hle := D.signPart_range_e0_le T h δ
  unfold h1SSign h1StrSign σS
  rw [hc, hb]
  unfold US
  omega

/-- `U ∩ F ∩ L` in the coordinates `F × S`. Kind: PROVED. -/
theorem map_inl_UF [Fintype ι1] [Fintype ι2] (L L' : Submodule k (Fin 2 → k)) :
    (D.UF ⊓ L).map (LinearMap.inl k (Fin 2 → k) (Fin 2 → k)) =
      D.relImgP ⊓ L.prod L' ⊓ L.prod ⊥ := by
  ext p
  simp only [Submodule.mem_map, Submodule.mem_inf, Submodule.mem_prod, Submodule.mem_bot,
    LinearMap.inl_apply]
  constructor
  · rintro ⟨f, ⟨hfU, hfL⟩, rfl⟩
    exact ⟨⟨(D.mem_UF f).1 hfU, hfL, L'.zero_mem⟩, hfL, rfl⟩
  · rintro ⟨⟨hU, hL1, -⟩, -, h0⟩
    refine ⟨p.1, ⟨(D.mem_UF _).2 ?_, hL1⟩, Prod.ext rfl h0.symm⟩
    have hU' := (D.mem_relImgP p).1 hU
    rw [ofProd_apply, h0] at hU'
    exact hU'

/-- `U ∩ S ∩ L` in the coordinates `F × S`. Kind: PROVED. -/
theorem map_inr_US [Fintype ι1] [Fintype ι2] (L L' : Submodule k (Fin 2 → k)) :
    (D.US ⊓ L).map (LinearMap.inr k (Fin 2 → k) (Fin 2 → k)) =
      D.relImgP ⊓ L'.prod L ⊓ (⊥ : Submodule k (Fin 2 → k)).prod L := by
  ext p
  simp only [Submodule.mem_map, Submodule.mem_inf, Submodule.mem_prod, Submodule.mem_bot,
    LinearMap.inr_apply]
  constructor
  · rintro ⟨f, ⟨hfU, hfL⟩, rfl⟩
    exact ⟨⟨(D.mem_US f).1 hfU, L'.zero_mem, hfL⟩, rfl, hfL⟩
  · rintro ⟨⟨hU, -, hL1⟩, h0, -⟩
    refine ⟨p.2, ⟨(D.mem_US _).2 ?_, hL1⟩, Prod.ext h0.symm rfl⟩
    have hU' := (D.mem_relImgP p).1 hU
    rw [ofProd_apply, h0] at hU'
    exact hU'

theorem finrank_UF_inf [Fintype ι1] [Fintype ι2] (L L' : Submodule k (Fin 2 → k)) :
    finrank k ↥(D.UF ⊓ L) = finrank k ↥(D.relImgP ⊓ L.prod L' ⊓ L.prod ⊥) := by
  rw [← D.map_inl_UF L L']
  exact (Submodule.equivMapOfInjective _ LinearMap.inl_injective _).finrank_eq

theorem finrank_US_inf [Fintype ι1] [Fintype ι2] (L L' : Submodule k (Fin 2 → k)) :
    finrank k ↥(D.US ⊓ L) =
      finrank k ↥(D.relImgP ⊓ L'.prod L ⊓ (⊥ : Submodule k (Fin 2 → k)).prod L) := by
  rw [← D.map_inr_US L L']
  exact (Submodule.equivMapOfInjective _ LinearMap.inr_injective _).finrank_eq

/-- **The signed (5.5a)** in the coordinates of `QuadMixedDims` (tex 5072–5085, 5116–5136): for
`J e₊ = e₊`, `J e₋ = −e₋`, `e₂(e₊, e₋) ≠ 0` and `2 ≠ 0`,
`h¹(C_F)^± = h¹(C_str)^± + dim(U_± ∩ F(e_±))` and `h¹(C_S)^± = h¹(C_str)^± + dim(U_± ∩ S(e_∓))`.
Kind: PROVED. -/
theorem signed_55a [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
    [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3] (h2 : (2 : k) ≠ 0) (h : D.Holds)
    (hT : T.Holds D) {ep em : Fin 2 → k} (hp : T.J.mulVecLin ep = ep)
    (hm : T.J.mulVecLin em = -em) (he : e₂ ep em ≠ 0) :
    D.h1FSign T 1 = D.h1StrSign T 1 + finrank k ↥(D.Up ep em ⊓ finAxis ep) ∧
    D.h1FSign T (-1) = D.h1StrSign T (-1) + finrank k ↥(D.Um ep em ⊓ finAxis em) ∧
    D.h1SSign T 1 = D.h1StrSign T 1 + finrank k ↥(D.Up ep em ⊓ singAxis em) ∧
    D.h1SSign T (-1) = D.h1StrSign T (-1) + finrank k ↥(D.Um ep em ⊓ singAxis ep) := by
  have hP : ∀ f, f ∈ (k ∙ ep) ↔ T.J *ᵥ f = f := fun f =>
    (mem_span_plus_iff (J := T.J.mulVecLin) h2 hp hm he f).trans (by rw [mulVecLin_apply])
  have hM : ∀ f, f ∈ (k ∙ em) ↔ T.J *ᵥ f = -f := fun f =>
    (mem_span_minus_iff (J := T.J.mulVecLin) h2 hp hm he f).trans (by rw [mulVecLin_apply])
  have h11 : (1 : k) * 1 = 1 := one_mul 1
  have hmm : (-1 : k) * (-1) = 1 := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [D.h1FSign_eq_aux T h2 h hT 1 h11 (k ∙ ep) (fun f => by rw [one_smul]; exact hP f),
      D.finrank_UF_inf (k ∙ ep) (k ∙ em)]
    rfl
  · rw [D.h1FSign_eq_aux T h2 h hT (-1) hmm (k ∙ em) (fun f => by rw [neg_one_smul]; exact hM f),
      D.finrank_UF_inf (k ∙ em) (k ∙ ep)]
    rfl
  · rw [D.h1SSign_eq_aux T h2 h hT 1 h11 (k ∙ em)
      (fun f => by rw [one_smul, neg_mulVec, neg_eq_iff_eq_neg]; exact hM f),
      D.finrank_US_inf (k ∙ em) (k ∙ ep)]
    rfl
  · rw [D.h1SSign_eq_aux T h2 h hT (-1) hmm (k ∙ ep)
      (fun f => by rw [neg_one_smul, neg_mulVec, neg_inj]; exact hP f),
      D.finrank_US_inf (k ∙ ep) (k ∙ em)]
    rfl

/-- **The sign dimensions of `C_F` add up to the lane's `h¹(C_F)`.** Kind: PROVED. -/
theorem h1F_eq_sign_add [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
    [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3] (h2 : (2 : k) ≠ 0) (h : D.Holds)
    (hT : T.Holds D) : D.h1F = D.h1FSign T 1 + D.h1FSign T (-1) :=
  h1_eq_sign_add h2 D.e1 D.gF D.e0 T.τ0 T.τ1 T.τ2 T.J h.e10 (sub_eq_zero.1 hT.sq1)
    (sub_eq_zero.1 hT.sqJ) (sub_eq_zero.1 hT.c0) (sub_eq_zero.1 hT.c1) (sub_eq_zero.1 hT.cF)

/-- **The sign dimensions of `C_S` add up to the lane's `h¹(C_S)`.** Kind: PROVED. -/
theorem h1S_eq_sign_add [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
    [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3] (h2 : (2 : k) ≠ 0) (h : D.Holds)
    (hT : T.Holds D) : D.h1S = D.h1SSign T 1 + D.h1SSign T (-1) :=
  h1_eq_sign_add h2 D.e1 D.gS D.e0 T.τ0 T.τ1 T.τ2 (-T.J) h.e10 (sub_eq_zero.1 hT.sq1)
    (by rw [neg_mul_neg]; exact sub_eq_zero.1 hT.sqJ) (sub_eq_zero.1 hT.c0)
    (sub_eq_zero.1 hT.c1) (by rw [Matrix.mul_neg]; exact eq_neg_of_add_eq_zero_left hT.cS)

/-- A detected class: a nonzero `J`-eigenvector of sign `+` in `U ∩ F` gives the detection input
of `QuadMixedDims` on the axis `F(e₊)`. Kind: PROVED. -/
theorem detect_plus [Fintype ι1] [Fintype ι2] (h2 : (2 : k) ≠ 0) {ep em : Fin 2 → k}
    (hp : T.J.mulVecLin ep = ep) (hm : T.J.mulVecLin em = -em) (he : e₂ ep em ≠ 0)
    (hdet : ∃ f ∈ D.UF, T.J *ᵥ f = f ∧ f ≠ 0) :
    ∃ x ∈ D.Up ep em, x ∈ finAxis ep ∧ x ≠ 0 := by
  obtain ⟨f, hfU, hfJ, hf0⟩ := hdet
  have hf : f ∈ k ∙ ep :=
    (mem_span_plus_iff (J := T.J.mulVecLin) h2 hp hm he f).2 (by rw [mulVecLin_apply]; exact hfJ)
  refine ⟨(f, 0), Submodule.mem_inf.2 ⟨(D.mem_UF f).1 hfU, Submodule.mem_prod.2
    ⟨hf, Submodule.zero_mem _⟩⟩, Submodule.mem_prod.2 ⟨hf, Submodule.zero_mem _⟩, ?_⟩
  intro h0
  exact hf0 (congrArg Prod.fst h0)

/-- A detected class of sign `−`: a nonzero `(−1)`-eigenvector of `J` in `U ∩ F` gives the
detection input on the axis `F(e₋)`. Kind: PROVED. -/
theorem detect_minus [Fintype ι1] [Fintype ι2] (h2 : (2 : k) ≠ 0) {ep em : Fin 2 → k}
    (hp : T.J.mulVecLin ep = ep) (hm : T.J.mulVecLin em = -em) (he : e₂ ep em ≠ 0)
    (hdet : ∃ f ∈ D.UF, T.J *ᵥ f = -f ∧ f ≠ 0) :
    ∃ x ∈ D.Um ep em, x ∈ finAxis em ∧ x ≠ 0 := by
  obtain ⟨f, hfU, hfJ, hf0⟩ := hdet
  have hf : f ∈ k ∙ em :=
    (mem_span_minus_iff (J := T.J.mulVecLin) h2 hp hm he f).2 (by rw [mulVecLin_apply]; exact hfJ)
  refine ⟨(f, 0), Submodule.mem_inf.2 ⟨(D.mem_UF f).1 hfU, Submodule.mem_prod.2
    ⟨hf, Submodule.zero_mem _⟩⟩, Submodule.mem_prod.2 ⟨hf, Submodule.zero_mem _⟩, ?_⟩
  intro h0
  exact hf0 (congrArg Prod.fst h0)

/-- **`QuadMixedDims` from the diagram, the involution and two detected classes of opposite
signs** (tex 5083–5122): the sign dimensions of `H¹(C_F)` and `H¹(C_S)` with the common
`K₀^± = H¹(C_str)^±`, the self-annihilating sign parts of `U`, and the eigenbasis `e_±`.
Kind: definition (PROVED fields). -/
def quadMixedDims [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
    [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3] (h2 : (2 : k) ≠ 0) (h : D.Holds)
    (hT : T.Holds D) {ep em : Fin 2 → k} (hp : T.J.mulVecLin ep = ep)
    (hm : T.J.mulVecLin em = -em) (he : e₂ ep em ≠ 0)
    (hdetp : ∃ f ∈ D.UF, T.J *ᵥ f = f ∧ f ≠ 0) (hdetm : ∃ f ∈ D.UF, T.J *ᵥ f = -f ∧ f ≠ 0) :
    ZInQ.Contrib.CloudB3RC53.UniformSwitch.QuadMixedDims (k := k)
      (D.h1FSign T 1) (D.h1FSign T (-1)) (D.h1SSign T 1) (D.h1SSign T (-1)) where
  h2 := h2
  ε := T.ε
  hε := D.eps_ne_zero h hT
  J := T.J.mulVecLin
  ep := ep
  em := em
  hp := hp
  hm := hm
  he := he
  Up := D.Up ep em
  Um := D.Um ep em
  hUp := (D.selfAnn_sign_parts h2 h hT hp hm he).1
  hUm := (D.selfAnn_sign_parts h2 h hT hp hm he).2
  hdetp := D.detect_plus T h2 hp hm he hdetp
  hdetm := D.detect_minus T h2 hp hm he hdetm
  kp := D.h1StrSign T 1
  km := D.h1StrSign T (-1)
  hVp := (D.signed_55a T h2 h hT hp hm he).1
  hVm := (D.signed_55a T h2 h hT hp hm he).2.1
  hVp' := (D.signed_55a T h2 h hT hp hm he).2.2.1
  hVm' := (D.signed_55a T h2 h hT hp hm he).2.2.2

/-- **`QuadSingleDims` from the diagram, the involution and one detected class**, when only the
sign `+` occurs in `H¹(C_F)` and `h¹(C_F) > 1` (tex 5123–5136). Kind: definition (PROVED
fields). -/
def quadSingleDims [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
    [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3] (h2 : (2 : k) ≠ 0) (h : D.Holds)
    (hT : T.Holds D) {ep em : Fin 2 → k} (hp : T.J.mulVecLin ep = ep)
    (hm : T.J.mulVecLin em = -em) (he : e₂ ep em ≠ 0) (hs : 1 < D.h1FSign T 1)
    (hV0 : D.h1FSign T (-1) = 0) (hdetp : ∃ f ∈ D.UF, T.J *ᵥ f = f ∧ f ≠ 0) :
    ZInQ.Contrib.CloudB3RC53.UniformSwitch.QuadSingleDims (k := k)
      (D.h1FSign T 1) (D.h1SSign T 1) (D.h1SSign T (-1)) where
  h2 := h2
  ε := T.ε
  hε := D.eps_ne_zero h hT
  J := T.J.mulVecLin
  ep := ep
  em := em
  hp := hp
  hm := hm
  he := he
  Up := D.Up ep em
  Um := D.Um ep em
  hUp := (D.selfAnn_sign_parts h2 h hT hp hm he).1
  hUm := (D.selfAnn_sign_parts h2 h hT hp hm he).2
  hdetp := D.detect_plus T h2 hp hm he hdetp
  kp := D.h1StrSign T 1
  km := D.h1StrSign T (-1)
  hs := hs
  hVp := (D.signed_55a T h2 h hT hp hm he).1
  hVm := hV0 ▸ (D.signed_55a T h2 h hT hp hm he).2.1
  hVp' := (D.signed_55a T h2 h hT hp hm he).2.2.1
  hVm' := (D.signed_55a T h2 h hT hp hm he).2.2.2

/-- The eigenbasis of `J` at the fibre (`J² = 1`, `det J = −1`, `2 ≠ 0`; tex 5043–5044).
Kind: PROVED. -/
theorem exists_eigen [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
    [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3] (h2 : (2 : k) ≠ 0)
    (hT : T.Holds D) : ∃ ep em : Fin 2 → k,
      T.J.mulVecLin ep = ep ∧ T.J.mulVecLin em = -em ∧ e₂ ep em ≠ 0 := by
  obtain ⟨ep, em, -, -, hp, hm, he, -, -⟩ :=
    exists_J_eigenbasis h2 T.J.mulVecLin (D.J_comp_J hT) (D.det_J hT)
  exact ⟨ep, em, hp, hm, he⟩

/-- **The mixed quadratic switch at the fibre** (tex 5116–5122): from the retained diagram, the
retained involution and two detected classes of opposite signs in `U ∩ F`, the repo's
`QuadMixedDims` holds for the sign dimensions of `H¹(C_F)` and `H¹(C_S)`, and
`h¹(C_S)^+ + h¹(C_S)^- + 2 = h¹(C_F)^+ + h¹(C_F)^-`, i.e. `h¹(C_S) + 2 = h¹(C_F)`.
Kind: PROVED. -/
theorem quad_mixed_drop [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
    [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3] (h2 : (2 : k) ≠ 0) (h : D.Holds)
    (hT : T.Holds D) (hdetp : ∃ f ∈ D.UF, T.J *ᵥ f = f ∧ f ≠ 0)
    (hdetm : ∃ f ∈ D.UF, T.J *ᵥ f = -f ∧ f ≠ 0) :
    Nonempty (ZInQ.Contrib.CloudB3RC53.UniformSwitch.QuadMixedDims (k := k)
      (D.h1FSign T 1) (D.h1FSign T (-1)) (D.h1SSign T 1) (D.h1SSign T (-1))) ∧
    D.h1SSign T 1 + D.h1SSign T (-1) + 2 = D.h1FSign T 1 + D.h1FSign T (-1) ∧
    D.h1S + 2 = D.h1F := by
  obtain ⟨ep, em, hp, hm, he⟩ := D.exists_eigen T h2 hT
  have X := D.quadMixedDims T h2 h hT hp hm he hdetp hdetm
  have hd := X.drop
  refine ⟨⟨X⟩, hd, ?_⟩
  rw [D.h1S_eq_sign_add T h2 h hT, D.h1F_eq_sign_add T h2 h hT]
  exact hd

/-- **The single-sign quadratic switch at the fibre** (tex 5123–5136): if `H¹(C_F)` has only the
sign `+`, of dimension `s > 1`, and one class is detected in `U ∩ F`, the repo's `QuadSingleDims`
holds, the switched sign dimensions are both positive with sum `s`, and `h¹(C_S) = h¹(C_F)`.
Kind: PROVED. -/
theorem quad_single_result [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
    [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3] (h2 : (2 : k) ≠ 0) (h : D.Holds)
    (hT : T.Holds D) (hs : 1 < D.h1FSign T 1) (hV0 : D.h1FSign T (-1) = 0)
    (hdetp : ∃ f ∈ D.UF, T.J *ᵥ f = f ∧ f ≠ 0) :
    Nonempty (ZInQ.Contrib.CloudB3RC53.UniformSwitch.QuadSingleDims (k := k)
      (D.h1FSign T 1) (D.h1SSign T 1) (D.h1SSign T (-1))) ∧
    (D.h1SSign T 1 + D.h1SSign T (-1) = D.h1FSign T 1 ∧ 0 < D.h1SSign T 1 ∧
      0 < D.h1SSign T (-1)) ∧
    D.h1S = D.h1F := by
  obtain ⟨ep, em, hp, hm, he⟩ := D.exists_eigen T h2 hT
  have X := D.quadSingleDims T h2 h hT hp hm he hs hV0 hdetp
  have hr := X.result
  refine ⟨⟨X⟩, hr, ?_⟩
  rw [D.h1S_eq_sign_add T h2 h hT, D.h1F_eq_sign_add T h2 h hT, hV0, add_zero]
  exact hr.1

end SignedFibre

end SwData

end ZInQ.Contrib.OneProof.Ms2Switches
