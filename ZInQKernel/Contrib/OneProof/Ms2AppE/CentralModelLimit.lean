import Mathlib

/-!
# Finite free `ℤ₂`-complexes and their reductions modulo `2^{n+1}`

Manuscript App. E, proof of Proposition `ex:app-even-scalar` (tex 7386–7426): the compatible
finite free models over the finite coefficient quotients come from one bounded finite free limit
model ("the bounded finite free limit model", tex 7422–7424), whose cohomology is then compared
with the inverse limit of the finite-level cohomology. This file does the commutative algebra of
that passage over `ℤ₂`, for one degree of a matrix complex `ℤ₂^l --A--> ℤ₂^m --B--> ℤ₂^k`
(`B A = 0`):

* `red n : ℤ₂ → ℤ/2^{n+1}` and `tr n : ℤ/2^{n+2} → ℤ/2^{n+1}`; `eq_zero_of_red` (a `2`-adic
  integer is determined by its reductions) and `exists_of_compat` (a compatible family of
  residues comes from a `2`-adic integer); PROVED;
* `MH A B = ker B / im A` and the maps `mhMap φ` induced by a ring map on the coefficients;
* `mhLimEquiv` — **`H(F) ≅ lim_n H(F ⊗ ℤ/2^{n+1})`**: the reduction maps identify the middle
  cohomology of the `ℤ₂`-complex with the compatible families of middle cohomology classes of
  its reductions. Injectivity is the Krull intersection theorem for the finitely generated
  `ℤ₂`-module `ℤ₂^m / im A`; surjectivity is the successive lifting of representatives
  (Mittag-Leffler for the termwise surjective reductions). PROVED.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Manuscript.Ms2AppE.CentralModel

open Matrix

/-! ### Reductions of `ℤ₂` -/

section Reduction

/-- The reduction `ℤ₂ → ℤ/2^{n+1}`. -/
abbrev red (n : ℕ) : ℤ_[2] →+* ZMod (2 ^ (n + 1)) := PadicInt.toZModPow (n + 1)

/-- The transition `ℤ/2^{n+2} → ℤ/2^{n+1}`. -/
abbrev tr (n : ℕ) : ZMod (2 ^ (n + 1 + 1)) →+* ZMod (2 ^ (n + 1)) :=
  ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (n + 1))) _

theorem tr_red (n : ℕ) (x : ℤ_[2]) : tr n (red (n + 1) x) = red n x :=
  RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow (n + 1) (n + 1 + 1) (Nat.le_succ _)) x

theorem tr_surjective (n : ℕ) : Function.Surjective (tr n) :=
  ZMod.castHom_surjective _

theorem red_surjective (n : ℕ) : Function.Surjective (red n) := by
  intro y
  refine ⟨(y.val : ℤ_[2]), ?_⟩
  rw [map_natCast, ZMod.natCast_zmod_val]

/-- A `2`-adic integer all of whose reductions vanish is zero. PROVED. -/
theorem eq_zero_of_red (x : ℤ_[2]) (h : ∀ n, red n x = 0) : x = 0 := by
  refine PadicInt.ext_of_toZModPow.1 fun n => ?_
  rcases n with _ | n
  · exact Subsingleton.elim (α := ZMod 1) _ _
  · rw [map_zero]; exact h n

/-- The cast `ℤ/2^{m+1} → ℤ/2^{n+1}` for `n ≤ m`. -/
abbrev castDown {n m : ℕ} (h : n ≤ m) : ZMod (2 ^ (m + 1)) →+* ZMod (2 ^ (n + 1)) :=
  ZMod.castHom (pow_dvd_pow 2 (Nat.succ_le_succ h)) _

theorem castDown_compat (y : ∀ n, ZMod (2 ^ (n + 1))) (hy : ∀ n, tr n (y (n + 1)) = y n)
    {n m : ℕ} (h : n ≤ m) : castDown h (y m) = y n := by
  induction m, h using Nat.le_induction with
  | base => exact ZMod.cast_id _ _
  | succ m hnm ih =>
    rw [← ih, ← hy m]
    change _ = ((castDown hnm).comp (tr m)) (y (m + 1))
    rw [ZMod.castHom_comp]

/-- The compatible families in `∏_k ℤ/2^k`. -/
def compatSub : Subring (∀ k : ℕ, ZMod (2 ^ k)) where
  carrier := {z | ∀ k₁ k₂ (h : k₁ ≤ k₂), ZMod.castHom (pow_dvd_pow 2 h) _ (z k₂) = z k₁}
  mul_mem' {a b} ha hb k₁ k₂ h := by
    simp only [Pi.mul_apply, map_mul, ha k₁ k₂ h, hb k₁ k₂ h]
  one_mem' k₁ k₂ h := by simp only [Pi.one_apply, map_one]
  add_mem' {a b} ha hb k₁ k₂ h := by
    simp only [Pi.add_apply, map_add, ha k₁ k₂ h, hb k₁ k₂ h]
  zero_mem' k₁ k₂ h := by simp only [Pi.zero_apply, map_zero]
  neg_mem' {a} ha k₁ k₂ h := by simp only [Pi.neg_apply, map_neg, ha k₁ k₂ h]

/-- The projections of the compatible families. -/
def compatProj (k : ℕ) : compatSub →+* ZMod (2 ^ k) :=
  (Pi.evalRingHom (fun k => ZMod (2 ^ k)) k).comp compatSub.subtype

theorem compatProj_compat (k₁ k₂ : ℕ) (hk : k₁ ≤ k₂) :
    (ZMod.castHom (pow_dvd_pow 2 hk) (ZMod (2 ^ k₁))).comp (compatProj k₂) = compatProj k₁ := by
  ext z
  exact z.2 k₁ k₂ hk

/-- **A compatible family of residues `y_n ∈ ℤ/2^{n+1}` comes from a `2`-adic integer.**
PROVED (`PadicInt.lift`). -/
theorem exists_of_compat (y : ∀ n, ZMod (2 ^ (n + 1))) (hy : ∀ n, tr n (y (n + 1)) = y n) :
    ∃ x : ℤ_[2], ∀ n, red n x = y n := by
  let z : ∀ k : ℕ, ZMod (2 ^ k) := fun k => ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ k)) _ (y k)
  have hz : z ∈ compatSub := by
    intro k₁ k₂ h
    show (ZMod.castHom (pow_dvd_pow 2 h) _) (z k₂) = z k₁
    simp only [z]
    rw [← castDown_compat y hy h, ← RingHom.comp_apply, ← RingHom.comp_apply, ZMod.castHom_comp,
      ZMod.castHom_comp]
  refine ⟨PadicInt.lift compatProj_compat ⟨z, hz⟩, fun n => ?_⟩
  have := RingHom.congr_fun (PadicInt.lift_spec compatProj_compat (n + 1)) ⟨z, hz⟩
  rw [RingHom.comp_apply] at this
  rw [this]
  exact hy n

theorem exists_of_compat_vec {ι : Type*} (y : ∀ n, ι → ZMod (2 ^ (n + 1)))
    (hy : ∀ n, tr n ∘ y (n + 1) = y n) : ∃ x : ι → ℤ_[2], ∀ n, red n ∘ x = y n := by
  have h : ∀ i, ∃ x : ℤ_[2], ∀ n, red n x = y n i := fun i =>
    exists_of_compat (fun n => y n i) (fun n => congrFun (hy n) i)
  choose x hx using h
  exact ⟨x, fun n => funext fun i => hx i n⟩

/-- The kernel of the reduction of vectors is `2^{n+1}` times the lattice. -/
theorem exists_eq_smul_of_red {ι : Type*} (v : ι → ℤ_[2]) (n : ℕ) (hv : red n ∘ v = 0) :
    ∃ c : ι → ℤ_[2], v = (2 : ℤ_[2]) ^ (n + 1) • c := by
  have h : ∀ i, ∃ c : ℤ_[2], v i = 2 ^ (n + 1) * c := fun i => by
    have hi : v i ∈ RingHom.ker (red n) := congrFun hv i
    rw [PadicInt.ker_toZModPow] at hi
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hi
    exact ⟨c, by rw [← hc]; push_cast; ring⟩
  choose c hc using h
  exact ⟨c, funext fun i => by rw [Pi.smul_apply, smul_eq_mul, hc i]⟩

theorem exists_lift_vec {ι : Type*} {n : ℕ} (y : ι → ZMod (2 ^ (n + 1))) :
    ∃ y' : ι → ℤ_[2], red n ∘ y' = y :=
  ⟨fun i => (red_surjective n (y i)).choose,
    funext fun i => (red_surjective n (y i)).choose_spec⟩

theorem exists_lift_vec_tr {ι : Type*} {n : ℕ} (y : ι → ZMod (2 ^ (n + 1))) :
    ∃ y' : ι → ZMod (2 ^ (n + 1 + 1)), tr n ∘ y' = y :=
  ⟨fun i => (tr_surjective n (y i)).choose,
    funext fun i => (tr_surjective n (y i)).choose_spec⟩

end Reduction

/-! ### Middle cohomology of a matrix complex and its reductions -/

section MH

variable {R : Type*} [CommRing R] {l m k : Type*} [Fintype l] [Fintype m] [DecidableEq l]
  [DecidableEq m]

/-- The middle cohomology `ker B / im A` of `R^l --A--> R^m --B--> R^k`. -/
abbrev MH (A : Matrix m l R) (B : Matrix k m R) : Type _ :=
  LinearMap.ker (Matrix.toLin' B) ⧸
    (LinearMap.range (Matrix.toLin' A)).comap (LinearMap.ker (Matrix.toLin' B)).subtype

variable {R' : Type*} [CommRing R'] (φ : R →+* R') {A : Matrix m l R} {B : Matrix k m R}
  {A' : Matrix m l R'} {B' : Matrix k m R'}

omit [DecidableEq m] in
theorem map_mulVec_eq (hB : B.map φ = B') (v : m → R) : φ ∘ (B *ᵥ v) = B' *ᵥ (φ ∘ v) := by
  rw [← hB]
  funext i
  exact RingHom.map_mulVec φ B v i

theorem map_mem_ker (hB : B.map φ = B') {v : m → R} (hv : v ∈ LinearMap.ker (Matrix.toLin' B)) :
    φ ∘ v ∈ LinearMap.ker (Matrix.toLin' B') := by
  rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hv ⊢
  rw [← map_mulVec_eq φ hB, hv]
  funext i
  exact map_zero φ

/-- Cocycles pushed along `φ`. -/
def kerMap (hB : B.map φ = B') :
    LinearMap.ker (Matrix.toLin' B) →+ LinearMap.ker (Matrix.toLin' B') where
  toFun v := ⟨φ ∘ v.1, map_mem_ker φ hB v.2⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero φ)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add φ _ _)

theorem kerMap_val (hB : B.map φ = B') (v : LinearMap.ker (Matrix.toLin' B)) :
    (kerMap φ hB v : m → R') = φ ∘ (v : m → R) :=
  rfl

/-- **The map on middle cohomology induced by `φ : R → R'`** (for `A.map φ = A'`,
`B.map φ = B'`). -/
def mhMap (hA : A.map φ = A') (hB : B.map φ = B') : MH A B →+ MH A' B' :=
  ((((LinearMap.range (Matrix.toLin' A)).comap
      (LinearMap.ker (Matrix.toLin' B)).subtype).restrictScalars ℤ).liftQ
    ((Submodule.mkQ _).toAddMonoidHom.comp (kerMap φ hB)).toIntLinearMap
    (by
      rintro ⟨v, hv⟩ ⟨u, hu⟩
      rw [LinearMap.mem_ker, AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.comp_apply,
        LinearMap.toAddMonoidHom_coe, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      refine ⟨φ ∘ u, ?_⟩
      change Matrix.toLin' A' (φ ∘ u) = φ ∘ v
      rw [Matrix.toLin'_apply, ← map_mulVec_eq φ hA]
      rw [Matrix.toLin'_apply] at hu
      rw [hu]
      rfl)).toAddMonoidHom.comp
    (Submodule.Quotient.restrictScalarsEquiv ℤ _).symm.toLinearMap.toAddMonoidHom

theorem mhMap_mk (hA : A.map φ = A') (hB : B.map φ = B') (v : LinearMap.ker (Matrix.toLin' B)) :
    mhMap φ hA hB (Submodule.Quotient.mk v) = Submodule.Quotient.mk (kerMap φ hB v) :=
  rfl

end MH

/-! ### Compatible families -/

section Compat

variable {X : ℕ → Type*} [∀ n, AddCommGroup (X n)] (tX : ∀ n, X (n + 1) →+ X n)

/-- The compatible families of an inverse system of abelian groups. -/
def compatFam : AddSubgroup (∀ n, X n) where
  carrier := {c | ∀ n, tX n (c (n + 1)) = c n}
  add_mem' {c d} hc hd n := by simp only [Pi.add_apply, map_add, hc n, hd n]
  zero_mem' _ := map_zero _
  neg_mem' {c} hc n := by simp only [Pi.neg_apply, map_neg, hc n]

end Compat

/-! ### The cohomology of a `ℤ₂`-complex is the limit of the cohomology of its reductions -/

section Limit

variable {l m k : Type} [Fintype l] [Fintype m] [Fintype k] [DecidableEq l] [DecidableEq m]
  {A : Matrix m l ℤ_[2]} {B : Matrix k m ℤ_[2]}
  {An : ∀ n, Matrix m l (ZMod (2 ^ (n + 1)))} {Bn : ∀ n, Matrix k m (ZMod (2 ^ (n + 1)))}
  (hA : ∀ n, A.map (red n) = An n) (hB : ∀ n, B.map (red n) = Bn n)

omit [Fintype l] [Fintype m] [DecidableEq l] [DecidableEq m] in
include hA in
theorem map_tr_A (n : ℕ) : (An (n + 1)).map (tr n) = An n := by
  rw [← hA, ← hA, Matrix.map_map]
  congr 1
  funext x
  exact tr_red n x

omit [Fintype m] [Fintype k] [DecidableEq m] in
include hB in
theorem map_tr_B (n : ℕ) : (Bn (n + 1)).map (tr n) = Bn n := by
  rw [← hB, ← hB, Matrix.map_map]
  congr 1
  funext x
  exact tr_red n x

/-- The reduction `H(F) → H(F ⊗ ℤ/2^{n+1})`. -/
abbrev mhRed (n : ℕ) : MH A B →+ MH (An n) (Bn n) := mhMap (red n) (hA n) (hB n)

/-- The transition `H(F ⊗ ℤ/2^{n+2}) → H(F ⊗ ℤ/2^{n+1})`. -/
abbrev mhTr (n : ℕ) : MH (An (n + 1)) (Bn (n + 1)) →+ MH (An n) (Bn n) :=
  mhMap (tr n) (map_tr_A hA n) (map_tr_B hB n)

omit [Fintype k] in
theorem mhTr_mhRed (n : ℕ) (c : MH A B) : mhTr hA hB n (mhRed hA hB (n + 1) c) = mhRed hA hB n c := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [mhRed, mhRed, mhMap_mk, mhMap_mk, mhMap_mk]
  congr 1
  refine Subtype.ext (funext fun i => ?_)
  exact tr_red n _

variable (An Bn) in
/-- **`lim_n H(F ⊗ ℤ/2^{n+1})`**: the compatible families of classes. -/
abbrev mhLim : AddSubgroup (∀ n, MH (An n) (Bn n)) := compatFam (mhTr hA hB)

/-- The comparison `H(F) → lim_n H(F ⊗ ℤ/2^{n+1})`. -/
def mhToLim : MH A B →+ mhLim An Bn hA hB where
  toFun c := ⟨fun n => mhRed hA hB n c, fun n => mhTr_mhRed hA hB n c⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)

theorem two_not_isUnit : ¬ IsUnit (2 : ℤ_[2]) := by
  rw [PadicInt.isUnit_iff]
  have h := PadicInt.norm_p (p := 2)
  push_cast at h
  rw [h]
  norm_num

theorem two_ne_top : Ideal.span {(2 : ℤ_[2])} ≠ ⊤ := by
  rw [Ne, Ideal.span_singleton_eq_top]
  exact two_not_isUnit

omit [Fintype k] in
include hA hB in
/-- **Injectivity** (Krull's intersection theorem for `ℤ₂^m / im A`). PROVED. -/
theorem mhToLim_injective : Function.Injective (mhToLim hA hB) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [Submodule.Quotient.mk_eq_zero]
  change z ∈ LinearMap.range (Matrix.toLin' A)
  set Q := LinearMap.range (Matrix.toLin' A)
  suffices h : Q.mkQ z = 0 by rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
  have hI : ∀ n, Q.mkQ z ∈ (Ideal.span {(2 : ℤ_[2])}) ^ n • (⊤ : Submodule ℤ_[2] ((m → ℤ_[2]) ⧸ Q)) := by
    intro n
    rcases n with _ | n
    · rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]; exact Submodule.mem_top
    have h0 := congrArg (fun c : mhLim An Bn hA hB => (c : ∀ n, MH (An n) (Bn n)) n) hc
    simp only [mhToLim, AddMonoidHom.coe_mk, ZeroHom.coe_mk, mhRed, mhMap_mk] at h0
    rw [ZeroMemClass.coe_zero, Pi.zero_apply, Submodule.Quotient.mk_eq_zero] at h0
    obtain ⟨y, hy⟩ := h0
    obtain ⟨y', hy'⟩ := exists_lift_vec y
    have hred : red n ∘ (z - A *ᵥ y') = 0 := by
      have h1 : red n ∘ (z - A *ᵥ y') = red n ∘ z - red n ∘ (A *ᵥ y') :=
        funext fun i => map_sub (red n) _ _
      rw [h1, map_mulVec_eq (red n) (hA n), hy']
      rw [Matrix.toLin'_apply] at hy
      change red n ∘ z - An n *ᵥ y = 0
      rw [hy]
      exact sub_self _
    obtain ⟨c', hc'⟩ := exists_eq_smul_of_red _ n hred
    have hz' : z = A *ᵥ y' + (2 : ℤ_[2]) ^ (n + 1) • c' := by rw [← hc']; abel
    rw [hz', map_add, map_smul]
    have hAy : Q.mkQ (A *ᵥ y') = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨y', Matrix.toLin'_apply A y'⟩
    rw [hAy, zero_add, Ideal.span_singleton_pow]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top
  have := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := (m → ℤ_[2]) ⧸ Q) _ two_ne_top
  rw [← Submodule.mem_bot ℤ_[2], ← this, Submodule.mem_iInf]
  exact hI

omit [Fintype k] in
/-- The successive lifting step of representatives. -/
theorem lift_step (hBA : B * A = 0) (c : ∀ n, MH (An n) (Bn n))
    (hc : ∀ n, mhTr hA hB n (c (n + 1)) = c n) (n : ℕ)
    (z : LinearMap.ker (Matrix.toLin' (Bn n))) (hz : Submodule.Quotient.mk z = c n) :
    ∃ z' : LinearMap.ker (Matrix.toLin' (Bn (n + 1))),
      Submodule.Quotient.mk z' = c (n + 1) ∧ kerMap (tr n) (map_tr_B hB n) z' = z := by
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (c (n + 1))
  have h1 : mhTr hA hB n (Submodule.Quotient.mk w) = Submodule.Quotient.mk z := by
    rw [hw, hc n, hz]
  rw [mhTr, mhMap_mk, Submodule.Quotient.eq] at h1
  obtain ⟨y, hy⟩ := h1
  obtain ⟨y', hy'⟩ := exists_lift_vec_tr y
  have hBA' : Bn (n + 1) * An (n + 1) = 0 := by
    rw [← hA, ← hB, ← Matrix.map_mul, hBA, Matrix.map_zero _ (map_zero _)]
  have hmem : (w : m → ZMod (2 ^ (n + 1 + 1))) - An (n + 1) *ᵥ y' ∈
      LinearMap.ker (Matrix.toLin' (Bn (n + 1))) := by
    rw [LinearMap.mem_ker, map_sub, Matrix.toLin'_apply (Bn (n + 1)) (An (n + 1) *ᵥ y'),
      Matrix.mulVec_mulVec, hBA', Matrix.zero_mulVec, sub_zero]
    exact w.2
  refine ⟨⟨_, hmem⟩, ?_, ?_⟩
  · rw [← hw, Submodule.Quotient.eq]
    refine ⟨-y', ?_⟩
    change Matrix.toLin' (An (n + 1)) (-y') = ((w : m → ZMod (2 ^ (n + 1 + 1))) -
      An (n + 1) *ᵥ y') - (w : m → ZMod (2 ^ (n + 1 + 1)))
    rw [map_neg, Matrix.toLin'_apply]
    abel
  · refine Subtype.ext ?_
    rw [kerMap_val]
    change tr n ∘ ((w : m → ZMod (2 ^ (n + 1 + 1))) - An (n + 1) *ᵥ y') = z
    have h2 : tr n ∘ ((w : m → ZMod (2 ^ (n + 1 + 1))) - An (n + 1) *ᵥ y') =
        tr n ∘ (w : m → ZMod (2 ^ (n + 1 + 1))) - tr n ∘ (An (n + 1) *ᵥ y') :=
      funext fun i => map_sub (tr n) _ _
    rw [h2, map_mulVec_eq (tr n) (map_tr_A hA n), hy']
    change tr n ∘ (w : m → ZMod (2 ^ (n + 1 + 1))) - Matrix.toLin' (An n) y = z
    rw [hy]
    change tr n ∘ (w : m → ZMod (2 ^ (n + 1 + 1))) -
      (tr n ∘ (w : m → ZMod (2 ^ (n + 1 + 1))) - (z : m → ZMod (2 ^ (n + 1)))) = z
    abel

omit [Fintype k] in
include hA hB in
/-- **Surjectivity** (successive lifting of representatives and completeness of `ℤ₂`). PROVED. -/
theorem mhToLim_surjective (hBA : B * A = 0) : Function.Surjective (mhToLim hA hB) := by
  rintro ⟨c, hc⟩
  have step := lift_step hA hB hBA c hc
  let seq : ∀ n, {z : LinearMap.ker (Matrix.toLin' (Bn n)) // Submodule.Quotient.mk z = c n} :=
    fun n => Nat.rec ⟨(Submodule.Quotient.mk_surjective _ (c 0)).choose,
        (Submodule.Quotient.mk_surjective _ (c 0)).choose_spec⟩
      (fun n s => ⟨(step n s.1 s.2).choose, (step n s.1 s.2).choose_spec.1⟩) n
  have hseq : ∀ n, kerMap (tr n) (map_tr_B hB n) (seq (n + 1)).1 = (seq n).1 := fun n =>
    (step n (seq n).1 (seq n).2).choose_spec.2
  obtain ⟨Z, hZ⟩ := exists_of_compat_vec (fun n => ((seq n).1 : m → ZMod (2 ^ (n + 1))))
    (fun n => congrArg Subtype.val (hseq n))
  have hBZ : Z ∈ LinearMap.ker (Matrix.toLin' B) := by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply]
    funext i
    refine eq_zero_of_red _ fun n => ?_
    have h1 := congrFun (map_mulVec_eq (red n) (hB n) Z) i
    have h2 := (seq n).1.2
    rw [LinearMap.mem_ker, Matrix.toLin'_apply] at h2
    change red n ((B *ᵥ Z) i) = 0
    rw [show red n ((B *ᵥ Z) i) = (red n ∘ (B *ᵥ Z)) i from rfl, h1, hZ n, h2]
    rfl
  refine ⟨Submodule.Quotient.mk ⟨Z, hBZ⟩, Subtype.ext (funext fun n => ?_)⟩
  change mhRed hA hB n (Submodule.Quotient.mk ⟨Z, hBZ⟩) = c n
  rw [mhRed, mhMap_mk, ← (seq n).2]
  congr 1
  exact Subtype.ext (hZ n)

/-- **`H(F) ≅ lim_n H(F ⊗ ℤ/2^{n+1})`** for a finite free `ℤ₂`-complex (tex 7411–7426). PROVED. -/
def mhLimEquiv (hBA : B * A = 0) : MH A B ≃+ mhLim An Bn hA hB :=
  AddEquiv.ofBijective (mhToLim hA hB) ⟨mhToLim_injective hA hB, mhToLim_surjective hA hB hBA⟩

end Limit

end ZInQ.Manuscript.Ms2AppE.CentralModel
