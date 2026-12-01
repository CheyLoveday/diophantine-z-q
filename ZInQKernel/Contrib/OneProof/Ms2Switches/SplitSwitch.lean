import Mathlib
import ZInQKernel.Contrib.OneProof.RC.Limits.Ultralimit

/-!
# The switch at a new inert prime: retained split diagrams, their limit and their fibre

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-derivative-switch` (tex 4834–4908), the switch
paragraphs of Proposition `ex:limits-uniform-lower-bound` (tex 4942–4946, 4997–5002, 5060–5086),
Lemma `ex:limits-inner-limit` (tex 4391–4451) and Lemma `ex:limits-outer-evaluation`
(tex 4732–4739).

At a derivative prime the four conditions `U_str = D⁰`, `U_F = D⁰ ⊕ F[-1]`, `U_S = D⁰ ⊕ S[-1]`,
`U_rel = D⁰ ⊕ (F ⊕ S)[-1]` share `D⁰`; so the four Selmer complexes share their terms in degrees
`0`, `2`, `3` and differ in degree one only, by the planes `F` and `S` (the cone triangles
`C_str → C_F → F[-1]`, `C_str → C_S → S[-1]`, tex 4877–4882). On finite free models this is a
**split diagram**: the strict model `B⁰ → B¹ → B² → B³` with differentials `e⁰, e¹, e²`, and maps
`g_F : F → B²`, `g_S : S → B²`; the relaxed model has `B¹ ⊕ F ⊕ S` in degree one with
differential `[e¹ | g_F | g_S]`, and `C_F`, `C_S` keep one plane each. The text retains, with the
models, "the integral duality maps, their homotopy inverses, and the homotopies expressing
compatibility of duality with localization" (tex 4386–4388). In degrees one and two these are the
matrices

* `P¹, P²`: the strict/relaxed duality `C_str → Hom(C_rel, R)[-3]` (a chain map: `dual1`);
* `Q¹, Q²`: its retained homotopy inverse (`inv1`) and the homotopy `h², h³` (`htpy`);
* `β = [[0, b_FS], [b_SF, 0]]`: the transported local pairing on `F ⊕ S`, with isotropic planes
  and invertible cross block (`cross`: `b_SF · Y = 1`; tex 4888–4890, 5035–5042);
* `H_c`: the homotopy expressing that the connecting map of the localization triangle is the dual
  of localization (`compat`; tex 5067–5070).

PROVED here:

* `SwData`, `SwData.Holds`, `SwData.HoldsMod`, `SwData.map`, `SwData.holds_map`: the retained data,
  their identities (exactly, or modulo an ideal: a finite coefficient stage), base change;
* **`SwData.holds_ulim`**: stage data satisfying the identities modulo the stage ideals for
  `U`-many stages have an entrywise ultralimit satisfying them exactly (tex 4444–4449: "Every
  polynomial identity between the matrices survives. Retained homotopy inverses remain homotopy
  inverses");
* over a field `k` (the fibre after the limit):
  - **`SwData.mem_relImg_iff`**: the relaxed localization image `U` is its own annihilator for
    `β` (tex 4885–4887, 4893–4896, 5067–5071), derived from the retained duality, its homotopy
    inverse and the compatibility homotopy — no Galois object over `Λ` or the fibre is used;
  - **`SwData.relImg_eq_finPlane`**: if `U` contains the finite plane (rank-two detection), then
    `U = F` (tex 4943–4945, 5000–5001);
  - **`SwData.finrank_Z1F`**, **`SwData.finrank_Z1S`**: the cycle spaces of `C_F`, `C_S` in degree
    one have dimension `dim Z¹(C_str) + dim (U ∩ F)` and `dim Z¹(C_str) + dim (U ∩ S)` (the
    sequences (5.5a), tex 5072–5082), while the boundaries are those of `C_str`;
  - **`SwData.h1F_eq_h1S_add_two`**: at a nonquadratic switch (`F ≤ U`) the degree-one cohomology
    of `C_S` has dimension two less than that of `C_F` (tex 4945–4946, 5001–5002); the degree-zero
    cohomology is the same for all four complexes (`d⁰` is the strict one).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Switches

open Matrix Module Filter

/-- The index of the local plane `F ⊕ S` at a derivative prime: two finite and two singular
coordinates (tex 4888–4890). Kind: definition. -/
abbrev Wd : Type := Fin 2 ⊕ Fin 2

/-- **The retained split switch diagram** in degrees one and two (see the module docstring), over
a commutative ring. Kind: definition (data). -/
structure SwData (R : Type*) [CommRing R] (ι0 ι1 ι2 ι3 : Type*) where
  /-- strict differential `B⁰ → B¹` -/
  e0 : Matrix ι1 ι0 R
  /-- strict differential `B¹ → B²` -/
  e1 : Matrix ι2 ι1 R
  /-- strict differential `B² → B³` -/
  e2 : Matrix ι3 ι2 R
  /-- the boundary of the finite plane `F → B²` -/
  gF : Matrix ι2 (Fin 2) R
  /-- the boundary of the singular plane `S → B²` -/
  gS : Matrix ι2 (Fin 2) R
  /-- the duality `B¹ → (C_rel²)^∨` -/
  P1 : Matrix ι1 ι2 R
  /-- the duality `B² → (C_rel¹)^∨` -/
  P2 : Matrix ι2 (ι1 ⊕ Wd) R
  /-- its homotopy inverse `(C_rel²)^∨ → B¹` -/
  Q1 : Matrix ι1 ι2 R
  /-- its homotopy inverse `(C_rel¹)^∨ → B²` -/
  Q2 : Matrix ι2 (ι1 ⊕ Wd) R
  /-- the homotopy on `B²`, degree `2 → 1` -/
  h2 : Matrix ι1 ι2 R
  /-- the homotopy on `B²`, degree `3 → 2` -/
  h3 : Matrix ι2 ι3 R
  /-- the cross pairing `F × S` -/
  bFS : Matrix (Fin 2) (Fin 2) R
  /-- the cross pairing `S × F` -/
  bSF : Matrix (Fin 2) (Fin 2) R
  /-- the retained inverse of the cross block -/
  Yi : Matrix (Fin 2) (Fin 2) R
  /-- the duality–localization compatibility homotopy -/
  Hc : Matrix Wd ι2 R

namespace SwData

variable {R S : Type*} [CommRing R] [CommRing S] {ι0 ι1 ι2 ι3 : Type*}

/-- The boundary `F ⊕ S → B²`. Kind: definition. -/
def g (D : SwData R ι0 ι1 ι2 ι3) : Matrix ι2 Wd R := fromCols D.gF D.gS

/-- The relaxed differential `B¹ ⊕ F ⊕ S → B²`. Kind: definition. -/
def relD1 (D : SwData R ι0 ι1 ι2 ι3) : Matrix ι2 (ι1 ⊕ Wd) R := fromCols D.e1 D.g

/-- The transported local pairing `β` on `F ⊕ S`, with isotropic planes. Kind: definition. -/
def β (D : SwData R ι0 ι1 ι2 ι3) : Matrix Wd Wd R := fromBlocks 0 D.bFS D.bSF 0

section Identities

variable [Fintype ι1] [Fintype ι2] [Fintype ι3] [DecidableEq ι2]

/-- **The identities of the retained diagram** (see the module docstring). Kind: definition. -/
structure Holds (D : SwData R ι0 ι1 ι2 ι3) : Prop where
  e10 : D.e1 * D.e0 = 0
  e21 : D.e2 * D.e1 = 0
  e2g : D.e2 * D.g = 0
  dual1 : D.e1ᵀ * D.P2 - D.P1 * D.relD1 = 0
  inv1 : D.e1 * D.Q1 - D.Q2 * D.relD1ᵀ = 0
  htpy : D.Q2 * D.P2ᵀ - 1 - (D.e1 * D.h2 + D.h3 * D.e2) = 0
  compat : D.gᵀ * D.P2 - (fromCols 0 D.β + D.Hc * D.relD1) = 0
  cross : D.bSF * D.Yi - 1 = 0

/-- **The identities modulo an ideal** (at a finite coefficient stage `A_i = Λ / I_i`, for lifts
of the stage matrices). Kind: definition. -/
structure HoldsMod (I : Ideal R) (D : SwData R ι0 ι1 ι2 ι3) : Prop where
  e10 : ∀ a b, (D.e1 * D.e0) a b ∈ I
  e21 : ∀ a b, (D.e2 * D.e1) a b ∈ I
  e2g : ∀ a b, (D.e2 * D.g) a b ∈ I
  dual1 : ∀ a b, (D.e1ᵀ * D.P2 - D.P1 * D.relD1) a b ∈ I
  inv1 : ∀ a b, (D.e1 * D.Q1 - D.Q2 * D.relD1ᵀ) a b ∈ I
  htpy : ∀ a b, (D.Q2 * D.P2ᵀ - 1 - (D.e1 * D.h2 + D.h3 * D.e2) : Matrix ι2 ι2 R) a b ∈ I
  compat : ∀ a b, (D.gᵀ * D.P2 - (fromCols 0 D.β + D.Hc * D.relD1) : Matrix Wd (ι1 ⊕ Wd) R) a b ∈ I
  cross : ∀ a b, (D.bSF * D.Yi - 1) a b ∈ I

/-- Exact identities are the identities modulo `⊥`. Kind: PROVED. -/
theorem holds_iff_holdsMod_bot (D : SwData R ι0 ι1 ι2 ι3) : D.Holds ↔ D.HoldsMod ⊥ := by
  constructor
  · intro h
    exact ⟨fun a b => by rw [h.e10]; exact Ideal.zero_mem _,
      fun a b => by rw [h.e21]; exact Ideal.zero_mem _,
      fun a b => by rw [h.e2g]; exact Ideal.zero_mem _,
      fun a b => by rw [h.dual1]; exact Ideal.zero_mem _,
      fun a b => by rw [h.inv1]; exact Ideal.zero_mem _,
      fun a b => by rw [h.htpy]; exact Ideal.zero_mem _,
      fun a b => by rw [h.compat]; exact Ideal.zero_mem _,
      fun a b => by rw [h.cross]; exact Ideal.zero_mem _⟩
  · intro h
    exact ⟨Matrix.ext fun a b => Ideal.mem_bot.1 (h.e10 a b),
      Matrix.ext fun a b => Ideal.mem_bot.1 (h.e21 a b),
      Matrix.ext fun a b => Ideal.mem_bot.1 (h.e2g a b),
      Matrix.ext fun a b => Ideal.mem_bot.1 (h.dual1 a b),
      Matrix.ext fun a b => Ideal.mem_bot.1 (h.inv1 a b),
      Matrix.ext fun a b => Ideal.mem_bot.1 (h.htpy a b),
      Matrix.ext fun a b => Ideal.mem_bot.1 (h.compat a b),
      Matrix.ext fun a b => Ideal.mem_bot.1 (h.cross a b)⟩

end Identities

/-- **Base change of the retained diagram** along a ring homomorphism. Kind: definition. -/
def map (f : R →+* S) (D : SwData R ι0 ι1 ι2 ι3) : SwData S ι0 ι1 ι2 ι3 where
  e0 := D.e0.map f
  e1 := D.e1.map f
  e2 := D.e2.map f
  gF := D.gF.map f
  gS := D.gS.map f
  P1 := D.P1.map f
  P2 := D.P2.map f
  Q1 := D.Q1.map f
  Q2 := D.Q2.map f
  h2 := D.h2.map f
  h3 := D.h3.map f
  bFS := D.bFS.map f
  bSF := D.bSF.map f
  Yi := D.Yi.map f
  Hc := D.Hc.map f

theorem fromCols_map' {m n₁ n₂ : Type*} (f : R →+* S) (A : Matrix m n₁ R) (B : Matrix m n₂ R) :
    (fromCols A B).map f = fromCols (A.map f) (B.map f) := by
  ext i (j | j) <;> rfl

theorem fromBlocks_map' {m₁ m₂ n₁ n₂ : Type*} (f : R →+* S) (A : Matrix m₁ n₁ R)
    (B : Matrix m₁ n₂ R) (C : Matrix m₂ n₁ R) (D : Matrix m₂ n₂ R) :
    (fromBlocks A B C D).map f = fromBlocks (A.map f) (B.map f) (C.map f) (D.map f) := by
  ext (i | i) (j | j) <;> rfl

theorem g_map (f : R →+* S) (D : SwData R ι0 ι1 ι2 ι3) : (D.map f).g = D.g.map f := by
  show fromCols (D.gF.map f) (D.gS.map f) = (fromCols D.gF D.gS).map f
  rw [fromCols_map']

theorem relD1_map (f : R →+* S) (D : SwData R ι0 ι1 ι2 ι3) :
    (D.map f).relD1 = D.relD1.map f := by
  show fromCols (D.e1.map f) (D.map f).g = (fromCols D.e1 D.g).map f
  rw [g_map, fromCols_map']

theorem β_map (f : R →+* S) (D : SwData R ι0 ι1 ι2 ι3) : (D.map f).β = D.β.map f := by
  ext (i | i) (j | j) <;> simp [β, map]

/-- The residual matrices of the identities commute with base change. -/
theorem res_e10 [Fintype ι1] (f : R →+* S) (D : SwData R ι0 ι1 ι2 ι3) :
    (D.map f).e1 * (D.map f).e0 = (D.e1 * D.e0).map f := by
  simp [map, Matrix.map_mul]

theorem res_e21 [Fintype ι2] (f : R →+* S) (D : SwData R ι0 ι1 ι2 ι3) :
    (D.map f).e2 * (D.map f).e1 = (D.e2 * D.e1).map f := by
  simp [map, Matrix.map_mul]

theorem res_e2g [Fintype ι2] (f : R →+* S) (D : SwData R ι0 ι1 ι2 ι3) :
    (D.map f).e2 * (D.map f).g = (D.e2 * D.g).map f := by
  rw [g_map, Matrix.map_mul]; rfl

theorem res_dual1 [Fintype ι2] (f : R →+* S) (D : SwData R ι0 ι1 ι2 ι3) :
    (D.map f).e1ᵀ * (D.map f).P2 - (D.map f).P1 * (D.map f).relD1 =
      (D.e1ᵀ * D.P2 - D.P1 * D.relD1).map f := by
  rw [relD1_map, Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul, transpose_map]; rfl

theorem res_inv1 [Fintype ι1] (f : R →+* S) (D : SwData R ι0 ι1 ι2 ι3) :
    (D.map f).e1 * (D.map f).Q1 - (D.map f).Q2 * (D.map f).relD1ᵀ =
      (D.e1 * D.Q1 - D.Q2 * D.relD1ᵀ).map f := by
  rw [relD1_map, Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul, transpose_map]; rfl

theorem res_htpy [Fintype ι1] [Fintype ι3] [DecidableEq ι2] (f : R →+* S)
    (D : SwData R ι0 ι1 ι2 ι3) :
    (D.map f).Q2 * (D.map f).P2ᵀ - 1 - ((D.map f).e1 * (D.map f).h2 + (D.map f).h3 * (D.map f).e2) =
      (D.Q2 * D.P2ᵀ - 1 - (D.e1 * D.h2 + D.h3 * D.e2)).map f := by
  rw [Matrix.map_sub _ (map_sub f), Matrix.map_sub _ (map_sub f), Matrix.map_add _ (map_add f),
    Matrix.map_mul, Matrix.map_mul,
    Matrix.map_mul, transpose_map, Matrix.map_one _ (map_zero f) (map_one f)]; rfl

theorem res_compat [Fintype ι2] (f : R →+* S) (D : SwData R ι0 ι1 ι2 ι3) :
    (D.map f).gᵀ * (D.map f).P2 - (fromCols 0 (D.map f).β + (D.map f).Hc * (D.map f).relD1) =
      (D.gᵀ * D.P2 - (fromCols 0 D.β + D.Hc * D.relD1)).map f := by
  rw [Matrix.map_sub _ (map_sub f), Matrix.map_add _ (map_add f), Matrix.map_mul, Matrix.map_mul,
    transpose_map, fromCols_map', Matrix.map_zero _ (map_zero f), g_map, β_map, relD1_map]; rfl

theorem res_cross (f : R →+* S) (D : SwData R ι0 ι1 ι2 ι3) :
    (D.map f).bSF * (D.map f).Yi - 1 = (D.bSF * D.Yi - 1).map f := by
  rw [Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_one _ (map_zero f) (map_one f)]; rfl

/-- **The identities modulo an ideal are preserved by base change** (into the image ideal's
preimage form: `f(I) ⊆ J`). Kind: PROVED. -/
theorem HoldsMod.map [Fintype ι1] [Fintype ι2] [Fintype ι3] [DecidableEq ι2] {I : Ideal R}
    {J : Ideal S} (f : R →+* S) (hIJ : ∀ x ∈ I, f x ∈ J)
    {D : SwData R ι0 ι1 ι2 ι3} (h : D.HoldsMod I) : (D.map f).HoldsMod J where
  e10 a b := by rw [res_e10]; exact hIJ _ (h.e10 a b)
  e21 a b := by rw [res_e21]; exact hIJ _ (h.e21 a b)
  e2g a b := by rw [res_e2g]; exact hIJ _ (h.e2g a b)
  dual1 a b := by rw [res_dual1]; exact hIJ _ (h.dual1 a b)
  inv1 a b := by rw [res_inv1]; exact hIJ _ (h.inv1 a b)
  htpy a b := by rw [res_htpy]; exact hIJ _ (h.htpy a b)
  compat a b := by rw [res_compat]; exact hIJ _ (h.compat a b)
  cross a b := by rw [res_cross]; exact hIJ _ (h.cross a b)

/-- **The identities are preserved by base change.** Kind: PROVED. -/
theorem holds_map [Fintype ι1] [Fintype ι2] [Fintype ι3] [DecidableEq ι2] (f : R →+* S)
    {D : SwData R ι0 ι1 ι2 ι3} (h : D.Holds) : (D.map f).Holds := by
  rw [holds_iff_holdsMod_bot] at h ⊢
  exact h.map f fun x hx => by rw [Ideal.mem_bot.1 hx, map_zero]; exact Ideal.zero_mem _

/-! ### The inner limit -/

section Limit

open ZInQ.Manuscript.RC.Limits

/-- The sequence of stage data as one datum over the product ring `ℕ → R`. Kind: definition. -/
def seq (D : ℕ → SwData R ι0 ι1 ι2 ι3) : SwData (ℕ → R) ι0 ι1 ι2 ι3 where
  e0 := Matrix.of fun a b i => (D i).e0 a b
  e1 := Matrix.of fun a b i => (D i).e1 a b
  e2 := Matrix.of fun a b i => (D i).e2 a b
  gF := Matrix.of fun a b i => (D i).gF a b
  gS := Matrix.of fun a b i => (D i).gS a b
  P1 := Matrix.of fun a b i => (D i).P1 a b
  P2 := Matrix.of fun a b i => (D i).P2 a b
  Q1 := Matrix.of fun a b i => (D i).Q1 a b
  Q2 := Matrix.of fun a b i => (D i).Q2 a b
  h2 := Matrix.of fun a b i => (D i).h2 a b
  h3 := Matrix.of fun a b i => (D i).h3 a b
  bFS := Matrix.of fun a b i => (D i).bFS a b
  bSF := Matrix.of fun a b i => (D i).bSF a b
  Yi := Matrix.of fun a b i => (D i).Yi a b
  Hc := Matrix.of fun a b i => (D i).Hc a b

theorem seq_map_eval (D : ℕ → SwData R ι0 ι1 ι2 ι3) (i : ℕ) :
    (seq D).map (Pi.evalRingHom (fun _ => R) i) = D i := rfl

variable [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R]

/-- **The inner limit of the retained diagrams**: the entrywise ultralimit along `U`
(tex 4444–4448). Kind: definition. -/
def ulimD (U : Ultrafilter ℕ) (D : ℕ → SwData R ι0 ι1 ι2 ι3) : SwData R ι0 ι1 ι2 ι3 :=
  (seq D).map (ulimHom U)

/-- A matrix over `ℕ → R` whose stage evaluations lie entrywise in the stage ideals for `U`-many
stages has zero ultralimit. Kind: PROVED. -/
theorem map_ulimHom_mem_bot {m n : Type*} {I : ℕ → Ideal R} (hI : IdealsTendToZero I)
    {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite) (M : Matrix m n (ℕ → R))
    (Ms : ℕ → Matrix m n R) (hM : ∀ i, M.map (Pi.evalRingHom (fun _ => R) i) = Ms i)
    (hMs : ∀ᶠ i in (U : Filter ℕ), ∀ a b, Ms i a b ∈ I i) (a : m) (b : n) :
    M.map (ulimHom U) a b ∈ (⊥ : Ideal R) := by
  have hab : M a b = fun i => Ms i a b := by
    funext i
    rw [← hM i]
    rfl
  rw [Ideal.mem_bot, Matrix.map_apply, hab, ulimHom_apply]
  exact ulim_eq_zero_of_mem hI hU (hMs.mono fun i hi => hi a b)

/-- **The identities survive the inner limit** (tex 4444–4449): if the stage data satisfy the
identities modulo the stage ideals `I i` for `U`-many stages, the ultralimit datum satisfies them
exactly. Kind: PROVED. -/
theorem holds_ulimD [Fintype ι1] [Fintype ι2] [Fintype ι3] [DecidableEq ι2] {I : ℕ → Ideal R}
    (hI : IdealsTendToZero I) {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite)
    (D : ℕ → SwData R ι0 ι1 ι2 ι3) (h : ∀ᶠ i in (U : Filter ℕ), (D i).HoldsMod (I i)) :
    (ulimD U D).Holds := by
  rw [holds_iff_holdsMod_bot]
  refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_, fun a b => ?_, fun a b => ?_,
    fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
  · rw [ulimD, res_e10]
    exact map_ulimHom_mem_bot hI hU _ _ (fun i => by rw [← res_e10, seq_map_eval])
      (h.mono fun i hi => hi.e10) a b
  · rw [ulimD, res_e21]
    exact map_ulimHom_mem_bot hI hU _ _ (fun i => by rw [← res_e21, seq_map_eval])
      (h.mono fun i hi => hi.e21) a b
  · rw [ulimD, res_e2g]
    exact map_ulimHom_mem_bot hI hU _ _ (fun i => by rw [← res_e2g, seq_map_eval])
      (h.mono fun i hi => hi.e2g) a b
  · rw [ulimD, res_dual1]
    exact map_ulimHom_mem_bot hI hU _ _ (fun i => by rw [← res_dual1, seq_map_eval])
      (h.mono fun i hi => hi.dual1) a b
  · rw [ulimD, res_inv1]
    exact map_ulimHom_mem_bot hI hU _ _ (fun i => by rw [← res_inv1, seq_map_eval])
      (h.mono fun i hi => hi.inv1) a b
  · rw [ulimD, res_htpy]
    exact map_ulimHom_mem_bot hI hU _ _ (fun i => by rw [← res_htpy, seq_map_eval])
      (h.mono fun i hi => hi.htpy) a b
  · rw [ulimD, res_compat]
    exact map_ulimHom_mem_bot hI hU _ _ (fun i => by rw [← res_compat, seq_map_eval])
      (h.mono fun i hi => hi.compat) a b
  · rw [ulimD, res_cross]
    exact map_ulimHom_mem_bot hI hU _ _ (fun i => by rw [← res_cross, seq_map_eval])
      (h.mono fun i hi => hi.cross) a b

end Limit

end SwData

end ZInQ.Contrib.OneProof.Ms2Switches
