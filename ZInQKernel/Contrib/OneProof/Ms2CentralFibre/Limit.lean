import ZInQKernel.Contrib.OneProof.Ms2CentralFibre.HomotopyEquiv
import ZInQKernel.Contrib.OneProof.Ms2CentralFibre.Stagewise

/-!
# Stagewise comparisons of four-term matrix complexes and their inner limit

Manuscript `diophantine_zq.tex`: Lemma 9.1 (`ex:limits-inner-limit`, tex 4391–4451: "One fixed
nonprincipal ultrafilter gives a diagram over `Λ` at all coefficient precisions, preserving its
matrix identities and retained homotopy inverses"), and (5.7c) (tex 5315–5353: "This comparison is
retained before the inner limit … Pass to their limit at every coefficient precision using the
same retained finite diagram").

A *stagewise comparison* between a fixed four-term matrix complex `A` over `ℤ₂` (the finite free
model of `C_K`) and the four-term matrices `T` of a stage model is a tuple of matrices over `ℤ₂`
— a chain map `f : A → T`, a chain map `g : T → A`, homotopies `h` on `A` and `k` on `T`, and a
scalar `λ` — whose identities

* `f d = d f`, `g d = d g`,
* `g f = λ·1 + d h + h d`, `f g = λ·1 + d k + k d`

hold modulo `2^s` (`CmpMats.Holds`). The scalar `λ` allows the comparison to be a homotopy
equivalence only up to a bounded factor: at `t = 0` the stage complex differs from `C_K` by the
singular disks at the moving prime, whose determinants have valuation at most `c_E`
(tex 5315–5333).

* `CmpMats`, `CmpMats.Holds`, `CmpMats.Exact` (definitions);
* **`CmpMats.lim_exact`** (PROVED): the ultralimit of comparisons that hold modulo `2^s` at
  `U`-many stages holds exactly over `ℤ₂`, against the ultralimit of the stage matrices;
* **`CmpMats.Exact.toHom`, `toInvHom`, `toInverse`** (definitions, identities PROVED): if
  `λ ≠ 0`, over `ℚ₂` the limit is a cochain map with a homotopy inverse (`g` scaled by `λ⁻¹`),
  so it induces isomorphisms of matrix cohomology (`HomotopyEquiv.lean`).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2CentralFibre

open Matrix Filter
open ZInQ.Manuscript.RC.Limits (ulim ulimMat ulimMat_mul ulimMat_sub ulimMat_add ulimMat_const
  ulimMat_apply ulimMat_eq_zero_of_mem)
open ZInQ.Manuscript.RC.BaseZeroLimit (twoAdicStage twoAdicStage_tendsToZero ulim_map)
open ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Contrib.OneProof.MsLemma88 (FourHom FourHomotopyInverse)

/-- All entries of a matrix lie in the ideal `I`. Definition. -/
def MatIn {m n : Type} (I : Ideal ℤ_[2]) (M : Matrix m n ℤ_[2]) : Prop :=
  ∀ a b, M a b ∈ I

/-- **A comparison of four-term matrix complexes** `A ⇄ T` over `ℤ₂`: chain maps `f`, `g`,
homotopies `h`, `k` and a scalar `λ`. Definition (data). -/
structure CmpMats (α0 α1 α2 α3 β0 β1 β2 β3 : Type) where
  f0 : Matrix β0 α0 ℤ_[2]
  f1 : Matrix β1 α1 ℤ_[2]
  f2 : Matrix β2 α2 ℤ_[2]
  f3 : Matrix β3 α3 ℤ_[2]
  g0 : Matrix α0 β0 ℤ_[2]
  g1 : Matrix α1 β1 ℤ_[2]
  g2 : Matrix α2 β2 ℤ_[2]
  g3 : Matrix α3 β3 ℤ_[2]
  h1 : Matrix α0 α1 ℤ_[2]
  h2 : Matrix α1 α2 ℤ_[2]
  h3 : Matrix α2 α3 ℤ_[2]
  k1 : Matrix β0 β1 ℤ_[2]
  k2 : Matrix β1 β2 ℤ_[2]
  k3 : Matrix β2 β3 ℤ_[2]
  lam : ℤ_[2]

variable {α0 α1 α2 α3 β0 β1 β2 β3 : Type} [Fintype α0] [Fintype α1] [Fintype α2] [Fintype α3]
  [Fintype β0] [Fintype β1] [Fintype β2] [Fintype β3]
  [DecidableEq α0] [DecidableEq α1] [DecidableEq α2] [DecidableEq α3]
  [DecidableEq β0] [DecidableEq β1] [DecidableEq β2] [DecidableEq β3]

namespace CmpMats

/-- **The identities of a comparison modulo `I`.** Definition. -/
structure Holds (X : CmpMats α0 α1 α2 α3 β0 β1 β2 β3) (A0 : Matrix α1 α0 ℤ_[2])
    (A1 : Matrix α2 α1 ℤ_[2]) (A2 : Matrix α3 α2 ℤ_[2]) (T0 : Matrix β1 β0 ℤ_[2])
    (T1 : Matrix β2 β1 ℤ_[2]) (T2 : Matrix β3 β2 ℤ_[2]) (I : Ideal ℤ_[2]) : Prop where
  c0 : MatIn I (X.f1 * A0 - T0 * X.f0)
  c1 : MatIn I (X.f2 * A1 - T1 * X.f1)
  c2 : MatIn I (X.f3 * A2 - T2 * X.f2)
  d0 : MatIn I (X.g1 * T0 - A0 * X.g0)
  d1 : MatIn I (X.g2 * T1 - A1 * X.g1)
  d2 : MatIn I (X.g3 * T2 - A2 * X.g2)
  e0 : MatIn I (X.g0 * X.f0 - (X.lam • 1 + X.h1 * A0))
  e1 : MatIn I (X.g1 * X.f1 - (X.lam • 1 + A0 * X.h1 + X.h2 * A1))
  e2 : MatIn I (X.g2 * X.f2 - (X.lam • 1 + A1 * X.h2 + X.h3 * A2))
  e3 : MatIn I (X.g3 * X.f3 - (X.lam • 1 + A2 * X.h3))
  e0' : MatIn I (X.f0 * X.g0 - (X.lam • 1 + X.k1 * T0))
  e1' : MatIn I (X.f1 * X.g1 - (X.lam • 1 + T0 * X.k1 + X.k2 * T1))
  e2' : MatIn I (X.f2 * X.g2 - (X.lam • 1 + T1 * X.k2 + X.k3 * T2))
  e3' : MatIn I (X.f3 * X.g3 - (X.lam • 1 + T2 * X.k3))

/-- **The identities of a comparison, exactly.** Definition. -/
structure Exact (X : CmpMats α0 α1 α2 α3 β0 β1 β2 β3) (A0 : Matrix α1 α0 ℤ_[2])
    (A1 : Matrix α2 α1 ℤ_[2]) (A2 : Matrix α3 α2 ℤ_[2]) (T0 : Matrix β1 β0 ℤ_[2])
    (T1 : Matrix β2 β1 ℤ_[2]) (T2 : Matrix β3 β2 ℤ_[2]) : Prop where
  c0 : X.f1 * A0 = T0 * X.f0
  c1 : X.f2 * A1 = T1 * X.f1
  c2 : X.f3 * A2 = T2 * X.f2
  d0 : X.g1 * T0 = A0 * X.g0
  d1 : X.g2 * T1 = A1 * X.g1
  d2 : X.g3 * T2 = A2 * X.g2
  e0 : X.g0 * X.f0 = X.lam • 1 + X.h1 * A0
  e1 : X.g1 * X.f1 = X.lam • 1 + A0 * X.h1 + X.h2 * A1
  e2 : X.g2 * X.f2 = X.lam • 1 + A1 * X.h2 + X.h3 * A2
  e3 : X.g3 * X.f3 = X.lam • 1 + A2 * X.h3
  e0' : X.f0 * X.g0 = X.lam • 1 + X.k1 * T0
  e1' : X.f1 * X.g1 = X.lam • 1 + T0 * X.k1 + X.k2 * T1
  e2' : X.f2 * X.g2 = X.lam • 1 + T1 * X.k2 + X.k3 * T2
  e3' : X.f3 * X.g3 = X.lam • 1 + T2 * X.k3

/-- **The ultralimit of a sequence of comparisons** (tex 4444–4448). Definition. -/
def lim (U : Ultrafilter ℕ) (X : ℕ → CmpMats α0 α1 α2 α3 β0 β1 β2 β3) :
    CmpMats α0 α1 α2 α3 β0 β1 β2 β3 where
  f0 := ulimMat U fun s => (X s).f0
  f1 := ulimMat U fun s => (X s).f1
  f2 := ulimMat U fun s => (X s).f2
  f3 := ulimMat U fun s => (X s).f3
  g0 := ulimMat U fun s => (X s).g0
  g1 := ulimMat U fun s => (X s).g1
  g2 := ulimMat U fun s => (X s).g2
  g3 := ulimMat U fun s => (X s).g3
  h1 := ulimMat U fun s => (X s).h1
  h2 := ulimMat U fun s => (X s).h2
  h3 := ulimMat U fun s => (X s).h3
  k1 := ulimMat U fun s => (X s).k1
  k2 := ulimMat U fun s => (X s).k2
  k3 := ulimMat U fun s => (X s).k3
  lam := ulim U fun s => (X s).lam

end CmpMats

/-- The ultralimit of `λₛ · 1` is `(lim λ) · 1`. PROVED. -/
theorem ulimMat_smul_one {n : Type} [DecidableEq n] (U : Ultrafilter ℕ) (lam : ℕ → ℤ_[2]) :
    (ulimMat U fun s => lam s • (1 : Matrix n n ℤ_[2])) = ulim U lam • 1 := by
  ext a b
  rw [ulimMat_apply]
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact congrArg _ (ulim_map U (g := fun x => x * (1 : Matrix n n ℤ_[2]) a b)
    (continuous_id.mul continuous_const) lam)

/-- Two sequences agreeing modulo `2^s` at `U`-many stages have the same ultralimit. PROVED. -/
theorem ulimMat_eq_of_matIn {m n : Type} {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite)
    {M N : ℕ → Matrix m n ℤ_[2]} (h : ∀ᶠ s in (U : Filter ℕ), MatIn (twoAdicStage s) (M s - N s)) :
    ulimMat U M = ulimMat U N := by
  have h0 := ulimMat_eq_zero_of_mem twoAdicStage_tendsToZero hU (M := fun s => M s - N s)
    (h.mono fun s hs a b => hs a b)
  rw [ulimMat_sub, sub_eq_zero] at h0
  exact h0

namespace CmpMats

/-- **The ultralimit of comparisons holding modulo `2^s` at `U`-many stages holds exactly**
(tex 4444–4449: "Every polynomial identity between the matrices survives. Retained homotopy
inverses remain homotopy inverses"). PROVED. -/
theorem lim_exact {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite)
    (X : ℕ → CmpMats α0 α1 α2 α3 β0 β1 β2 β3) (A0 : Matrix α1 α0 ℤ_[2])
    (A1 : Matrix α2 α1 ℤ_[2]) (A2 : Matrix α3 α2 ℤ_[2]) (T0 : ℕ → Matrix β1 β0 ℤ_[2])
    (T1 : ℕ → Matrix β2 β1 ℤ_[2]) (T2 : ℕ → Matrix β3 β2 ℤ_[2])
    (h : ∀ᶠ s in (U : Filter ℕ), (X s).Holds A0 A1 A2 (T0 s) (T1 s) (T2 s) (twoAdicStage s)) :
    (lim U X).Exact A0 A1 A2 (ulimMat U T0) (ulimMat U T1) (ulimMat U T2) := by
  constructor
  · have e := ulimMat_eq_of_matIn hU (h.mono fun s hs => hs.c0)
    simp only [ulimMat_mul, ulimMat_const] at e
    exact e
  · have e := ulimMat_eq_of_matIn hU (h.mono fun s hs => hs.c1)
    simp only [ulimMat_mul, ulimMat_const] at e
    exact e
  · have e := ulimMat_eq_of_matIn hU (h.mono fun s hs => hs.c2)
    simp only [ulimMat_mul, ulimMat_const] at e
    exact e
  · have e := ulimMat_eq_of_matIn hU (h.mono fun s hs => hs.d0)
    simp only [ulimMat_mul, ulimMat_const] at e
    exact e
  · have e := ulimMat_eq_of_matIn hU (h.mono fun s hs => hs.d1)
    simp only [ulimMat_mul, ulimMat_const] at e
    exact e
  · have e := ulimMat_eq_of_matIn hU (h.mono fun s hs => hs.d2)
    simp only [ulimMat_mul, ulimMat_const] at e
    exact e
  · have e := ulimMat_eq_of_matIn hU (h.mono fun s hs => hs.e0)
    simp only [ulimMat_mul, ulimMat_const, ulimMat_add, ulimMat_smul_one] at e
    exact e
  · have e := ulimMat_eq_of_matIn hU (h.mono fun s hs => hs.e1)
    simp only [ulimMat_mul, ulimMat_const, ulimMat_add, ulimMat_smul_one] at e
    exact e
  · have e := ulimMat_eq_of_matIn hU (h.mono fun s hs => hs.e2)
    simp only [ulimMat_mul, ulimMat_const, ulimMat_add, ulimMat_smul_one] at e
    exact e
  · have e := ulimMat_eq_of_matIn hU (h.mono fun s hs => hs.e3)
    simp only [ulimMat_mul, ulimMat_const, ulimMat_add, ulimMat_smul_one] at e
    exact e
  · have e := ulimMat_eq_of_matIn hU (h.mono fun s hs => hs.e0')
    simp only [ulimMat_mul, ulimMat_add, ulimMat_smul_one] at e
    exact e
  · have e := ulimMat_eq_of_matIn hU (h.mono fun s hs => hs.e1')
    simp only [ulimMat_mul, ulimMat_add, ulimMat_smul_one] at e
    exact e
  · have e := ulimMat_eq_of_matIn hU (h.mono fun s hs => hs.e2')
    simp only [ulimMat_mul, ulimMat_add, ulimMat_smul_one] at e
    exact e
  · have e := ulimMat_eq_of_matIn hU (h.mono fun s hs => hs.e3')
    simp only [ulimMat_mul, ulimMat_add, ulimMat_smul_one] at e
    exact e

end CmpMats

/-! ### Over `ℚ₂`: a homotopy inverse after scaling by `λ⁻¹` -/

section Rational

/-- `ℤ₂ → ℚ₂`. -/
abbrev ρQ : ℤ_[2] →+* ℚ_[2] := PadicInt.Coe.ringHom

theorem map_smul_one {n : Type} [DecidableEq n] (lam : ℤ_[2]) :
    (lam • (1 : Matrix n n ℤ_[2])).map ρQ = ρQ lam • (1 : Matrix n n ℚ_[2]) := by
  ext a b
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

theorem map_eq2 {m n p : Type} [Fintype m] [Fintype n] [DecidableEq p] [Fintype p]
    {G : Matrix p m ℤ_[2]} {F : Matrix m p ℤ_[2]} {lam : ℤ_[2]} {H : Matrix p n ℤ_[2]}
    {A : Matrix n p ℤ_[2]} (e : G * F = lam • 1 + H * A) :
    G.map ρQ * F.map ρQ = ρQ lam • 1 + H.map ρQ * A.map ρQ := by
  have e' := congrArg (fun M => M.map ρQ) e
  rw [Matrix.map_mul, Matrix.map_add _ (map_add ρQ), Matrix.map_mul, map_smul_one] at e'
  exact e'

theorem map_eq2' {m n p : Type} [Fintype m] [Fintype n] [DecidableEq p] [Fintype p]
    {G : Matrix p m ℤ_[2]} {F : Matrix m p ℤ_[2]} {lam : ℤ_[2]} {H : Matrix n p ℤ_[2]}
    {A : Matrix p n ℤ_[2]} (e : G * F = lam • 1 + A * H) :
    G.map ρQ * F.map ρQ = ρQ lam • 1 + A.map ρQ * H.map ρQ := by
  have e' := congrArg (fun M => M.map ρQ) e
  rw [Matrix.map_mul, Matrix.map_add _ (map_add ρQ), Matrix.map_mul, map_smul_one] at e'
  exact e'

theorem map_eq3 {m n o p : Type} [Fintype m] [Fintype n] [Fintype o] [DecidableEq p]
    [Fintype p] {G : Matrix p m ℤ_[2]} {F : Matrix m p ℤ_[2]} {lam : ℤ_[2]}
    {A : Matrix p n ℤ_[2]} {H : Matrix n p ℤ_[2]} {H' : Matrix p o ℤ_[2]} {A' : Matrix o p ℤ_[2]}
    (e : G * F = lam • 1 + A * H + H' * A') :
    G.map ρQ * F.map ρQ = ρQ lam • 1 + A.map ρQ * H.map ρQ + H'.map ρQ * A'.map ρQ := by
  have e' := congrArg (fun M => M.map ρQ) e
  rw [Matrix.map_mul, Matrix.map_add _ (map_add ρQ), Matrix.map_add _ (map_add ρQ),
    Matrix.map_mul, Matrix.map_mul, map_smul_one] at e'
  exact e'

theorem map_comm {m n p q : Type} [Fintype m] [Fintype n] {F : Matrix q m ℤ_[2]}
    {A : Matrix m p ℤ_[2]} {T : Matrix q n ℤ_[2]} {F' : Matrix n p ℤ_[2]}
    (e : F * A = T * F') : F.map ρQ * A.map ρQ = T.map ρQ * F'.map ρQ := by
  rw [← Matrix.map_mul, ← Matrix.map_mul, e]

variable {X : CmpMats α0 α1 α2 α3 β0 β1 β2 β3} {A0 : Matrix α1 α0 ℤ_[2]}
  {A1 : Matrix α2 α1 ℤ_[2]} {A2 : Matrix α3 α2 ℤ_[2]} {T0 : Matrix β1 β0 ℤ_[2]}
  {T1 : Matrix β2 β1 ℤ_[2]} {T2 : Matrix β3 β2 ℤ_[2]}

namespace CmpMats.Exact

/-- **The limit cochain map over `ℚ₂`** `B → C`, for `B`, `C` with the mapped differentials.
Definition. -/
def toHom (hX : X.Exact A0 A1 A2 T0 T1 T2) (B : FourCx ℚ_[2] α0 α1 α2 α3)
    (C : FourCx ℚ_[2] β0 β1 β2 β3) (hB0 : B.d0 = A0.map ρQ) (hB1 : B.d1 = A1.map ρQ)
    (hB2 : B.d2 = A2.map ρQ) (hC0 : C.d0 = T0.map ρQ) (hC1 : C.d1 = T1.map ρQ)
    (hC2 : C.d2 = T2.map ρQ) : FourHom B C where
  f0 := X.f0.map ρQ
  f1 := X.f1.map ρQ
  f2 := X.f2.map ρQ
  f3 := X.f3.map ρQ
  c0 := by rw [hB0, hC0]; exact map_comm hX.c0
  c1 := by rw [hB1, hC1]; exact map_comm hX.c1
  c2 := by rw [hB2, hC2]; exact map_comm hX.c2

/-- **The scaled limit map back** `C → B`, `λ⁻¹ g`. Definition. -/
def toInvHom (hX : X.Exact A0 A1 A2 T0 T1 T2) (B : FourCx ℚ_[2] α0 α1 α2 α3)
    (C : FourCx ℚ_[2] β0 β1 β2 β3) (hB0 : B.d0 = A0.map ρQ) (hB1 : B.d1 = A1.map ρQ)
    (hB2 : B.d2 = A2.map ρQ) (hC0 : C.d0 = T0.map ρQ) (hC1 : C.d1 = T1.map ρQ)
    (hC2 : C.d2 = T2.map ρQ) : FourHom C B where
  f0 := (ρQ X.lam)⁻¹ • X.g0.map ρQ
  f1 := (ρQ X.lam)⁻¹ • X.g1.map ρQ
  f2 := (ρQ X.lam)⁻¹ • X.g2.map ρQ
  f3 := (ρQ X.lam)⁻¹ • X.g3.map ρQ
  c0 := by rw [hB0, hC0, Matrix.smul_mul, Matrix.mul_smul, map_comm hX.d0]
  c1 := by rw [hB1, hC1, Matrix.smul_mul, Matrix.mul_smul, map_comm hX.d1]
  c2 := by rw [hB2, hC2, Matrix.smul_mul, Matrix.mul_smul, map_comm hX.d2]

/-- **The limit is a homotopy equivalence over `ℚ₂`** when `λ ≠ 0`: `λ⁻¹ g` is a homotopy
inverse of `f`, with homotopies `λ⁻¹ h`, `λ⁻¹ k`. Definition (identities PROVED). -/
def toInverse (hX : X.Exact A0 A1 A2 T0 T1 T2) (hlam : X.lam ≠ 0)
    (B : FourCx ℚ_[2] α0 α1 α2 α3) (C : FourCx ℚ_[2] β0 β1 β2 β3) (hB0 : B.d0 = A0.map ρQ)
    (hB1 : B.d1 = A1.map ρQ) (hB2 : B.d2 = A2.map ρQ) (hC0 : C.d0 = T0.map ρQ)
    (hC1 : C.d1 = T1.map ρQ) (hC2 : C.d2 = T2.map ρQ) :
    FourHomotopyInverse (hX.toHom B C hB0 hB1 hB2 hC0 hC1 hC2)
      (hX.toInvHom B C hB0 hB1 hB2 hC0 hC1 hC2) := by
  have hl : ρQ X.lam ≠ 0 := by
    intro h0
    exact hlam (PadicInt.coe_eq_zero.mp h0)
  refine
    { h1 := (ρQ X.lam)⁻¹ • X.h1.map ρQ
      h2 := (ρQ X.lam)⁻¹ • X.h2.map ρQ
      h3 := (ρQ X.lam)⁻¹ • X.h3.map ρQ
      k1 := (ρQ X.lam)⁻¹ • X.k1.map ρQ
      k2 := (ρQ X.lam)⁻¹ • X.k2.map ρQ
      k3 := (ρQ X.lam)⁻¹ • X.k3.map ρQ
      e0 := ?_, e1 := ?_, e2 := ?_, e3 := ?_, e0' := ?_, e1' := ?_, e2' := ?_, e3' := ?_ } <;>
  simp only [toHom, toInvHom, hB0, hB1, hB2, hC0, hC1, hC2, Matrix.smul_mul, Matrix.mul_smul]
  · rw [map_eq2 hX.e0, smul_add, smul_smul, inv_mul_cancel₀ hl, one_smul]
  · rw [map_eq3 hX.e1, smul_add, smul_add, smul_smul, inv_mul_cancel₀ hl, one_smul]
  · rw [map_eq3 hX.e2, smul_add, smul_add, smul_smul, inv_mul_cancel₀ hl, one_smul]
  · rw [map_eq2' hX.e3, smul_add, smul_smul, inv_mul_cancel₀ hl, one_smul]
  · rw [map_eq2 hX.e0', smul_add, smul_smul, inv_mul_cancel₀ hl, one_smul]
  · rw [map_eq3 hX.e1', smul_add, smul_add, smul_smul, inv_mul_cancel₀ hl, one_smul]
  · rw [map_eq3 hX.e2', smul_add, smul_add, smul_smul, inv_mul_cancel₀ hl, one_smul]
  · rw [map_eq2' hX.e3', smul_add, smul_smul, inv_mul_cancel₀ hl, one_smul]

end CmpMats.Exact

end Rational

end ZInQ.Contrib.OneProof.Ms2CentralFibre
