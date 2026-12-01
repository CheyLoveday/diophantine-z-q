import ZInQKernel.Contrib.OneProof.RC.Limits.GradedModel

/-!
# Padding a graded deformation retract by unit disks in degrees one and two

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-inner-limit` (tex 4391–4440: bounded finite
free models with actual inclusion, projection and contraction homotopy, `p i = 1`,
`1 − i p = d h + h d`) and Lemma `ex:limits-fixed-field-budget` (tex 5394–5420: "Add to `C′` the
same unit disks `E_R` …").

The model `Y` of a graded deformation retract `R : GRetract X Y` is padded by `k` unit disks
`[A --1--> A]` in degrees `1 → 2`: the padded complex `padCx Y k` has terms `Yⁿ × A^{k}` for
`n = 1, 2` (and `Yⁿ × A^∅` otherwise), with the identity of `A^k` as the new part of `d¹`.

Since `R.p_i : p i = 1` is a strict identity on the model, the padded complex can only be a
retract of the SAME complex `X` if `X` itself carries the `k` disks. The data `DiskSupply R k`
records exactly this: elements `w l ∈ X²` and functionals `ψ j` on `X²` with
`ψ j (d (h (w l))) = δ_{jl}` (a `k × k` identity block of the differential `d ∘ h` of the
contractible part of `X`). From it:

* `padCx Y k` (definition): the padded complex;
* **`DiskSupply.padRetract`** (definition, all identities PROVED): a graded deformation retract
  of `X` onto `padCx Y k`; the inclusion and projection extend those of `R` by the disk maps
  `e¹_l ↦ h(w l)`, `e²_l ↦ d h (w l)` and `x ↦ (ψ_j(d h d x))_j`, `y ↦ (ψ_j(d h y))_j`; the
  homotopy is `h − g` with `g y = ∑_j ψ_j(d h y) · h(w j)` on `X²`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3Clearing

open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx GHom)
open ZInQ.Manuscript.RC.Limits (GRetract)

variable {A : Type} [CommRing A]

/-! ### The disk index and the padded complex -/

/-- The disk generators in degree `n`: `Fin k` in degrees `1` and `2`, empty otherwise.
Kind: definition. -/
abbrev DiskIx (k : ℕ) (n : ℤ) : Type := {_l : Fin k // n = 1 ∨ n = 2}

/-- The disk generators are absent outside degrees `1, 2`. Kind: PROVED. -/
theorem DiskIx.isEmpty {k : ℕ} {n : ℤ} (h1 : n ≠ 1) (h2 : n ≠ 2) : IsEmpty (DiskIx k n) :=
  ⟨fun ⟨_, h⟩ => by rcases h with h | h <;> contradiction⟩

instance (k : ℕ) : IsEmpty (DiskIx k 0) := DiskIx.isEmpty (by norm_num) (by norm_num)

instance (k : ℕ) : IsEmpty (DiskIx k 3) := DiskIx.isEmpty (by norm_num) (by norm_num)

/-- The disk generators in degree one are `Fin k`. Kind: definition. -/
def DiskIx.equiv1 (k : ℕ) : DiskIx k 1 ≃ Fin k :=
  Equiv.subtypeUnivEquiv fun _ => Or.inl rfl

/-- The disk generators in degree two are `Fin k`. Kind: definition. -/
def DiskIx.equiv2 (k : ℕ) : DiskIx k 2 ≃ Fin k :=
  Equiv.subtypeUnivEquiv fun _ => Or.inr rfl

/-- The differential of the disks: the identity from degree `1` to degree `2`, zero otherwise.
Kind: definition. -/
def diskD (k : ℕ) (i j : ℤ) : (DiskIx k i → A) →ₗ[A] (DiskIx k j → A) :=
  LinearMap.pi fun l => if hi : i = 1 then LinearMap.proj (⟨l.1, Or.inl hi⟩ : DiskIx k i) else 0

theorem diskD_apply_one (k : ℕ) (j : ℤ) (v : DiskIx k 1 → A) (l : DiskIx k j) :
    diskD k 1 j v l = v ⟨l.1, Or.inl rfl⟩ := by
  rw [diskD, LinearMap.pi_apply, dite_eq_left rfl]
  rfl

theorem diskD_eq_zero (k : ℕ) {i : ℤ} (j : ℤ) (hi : i ≠ 1) :
    (diskD k i j : (DiskIx k i → A) →ₗ[A] _) = 0 := by
  ext v l
  simp [diskD, hi]

/-- **The padded complex** `Y ⊕ E`, `E` the `k` unit disks in degrees `1 → 2` (tex 5394–5420).
Kind: definition. -/
def padCx (Y : GCx A) (k : ℕ) : GCx A where
  X n := ModuleCat.of A (Y.X n × (DiskIx k n → A))
  d i j h := (Y.d i j h).prodMap (diskD k i j)
  d_d i j c hij hjc x := by
    refine Prod.ext (Y.d_d i j c hij hjc x.1) (funext fun l => ?_)
    change diskD k j c (diskD k i j x.2) l = 0
    by_cases hj : j = 1
    · have hi : i ≠ 1 := by omega
      rw [diskD_eq_zero k j hi]
      simp
    · rw [diskD_eq_zero k c hj]
      simp

/-! ### Casts between equal degrees -/

/-- The identity of `Xᵃ` as a map to `Xᵇ`, `a = b`. Kind: definition. -/
def castX (X : GCx A) {a b : ℤ} (h : a = b) : X.X a →ₗ[A] X.X b :=
  Eq.rec (motive := fun b _ => X.X a →ₗ[A] X.X b) LinearMap.id h

theorem castX_self (X : GCx A) {a : ℤ} (h : a = a) (x : X.X a) : castX X h x = x := rfl

/-! ### The disks carried by `X` -/

variable {X Y : GCx A}

/-- **A supply of `k` unit disks in the contractible part of `X`** (relative to the retract `R`):
elements `w l ∈ X²` and functionals `ψ j` on `X²` with `ψ j (d (h (w l))) = δ_{jl}`.
Kind: definition (data). -/
structure DiskSupply (R : GRetract X Y) (k : ℕ) where
  /-- the elements of `X²` -/
  w : Fin k → X.X 2
  /-- the functionals on `X²` -/
  ψ : Fin k → (X.X 2 →ₗ[A] A)
  /-- the identity block -/
  hψ : ∀ j l, ψ j (X.d 1 2 rfl (R.h 2 1 rfl (w l))) = if j = l then 1 else 0

namespace DiskSupply

variable {R : GRetract X Y} {k : ℕ} (S : DiskSupply R k)

/-- The degree-one disk generators `u l = h (w l)`. Kind: definition. -/
def u (l : Fin k) : X.X 1 := R.h 2 1 rfl (S.w l)

/-- The degree-two disk generators `d u l`. Kind: definition. -/
def du (l : Fin k) : X.X 2 := X.d 1 2 rfl (S.u l)

/-- The functionals `φ j = ψ j ∘ d ∘ h` on `X²`. Kind: definition. -/
def φ (j : Fin k) : X.X 2 →ₗ[A] A := S.ψ j ∘ₗ X.d 1 2 rfl ∘ₗ R.h 2 1 rfl

omit S in
/-- `h d h = h` on `X²` (from `1 − i p = d h + h d`, `p h = 0`, `h² = 0`). Kind: PROVED. -/
theorem hdh (y : X.X 2) : R.h 2 1 rfl (X.d 1 2 rfl (R.h 2 1 rfl y)) = R.h 2 1 rfl y := by
  have e := R.homotopy 1 (R.h 2 1 rfl y)
  rw [R.p_h 2 1 rfl y, map_zero, sub_zero, R.h_h 2 1 (1 - 1) rfl (by norm_num) y, map_zero,
    zero_add] at e
  exact e.symm

/-- `φ j (d u l) = δ_{jl}`. Kind: PROVED. -/
theorem φ_du (j l : Fin k) : S.φ j (S.du l) = if j = l then 1 else 0 := by
  simp only [φ, du, u, LinearMap.coe_comp, Function.comp_apply]
  rw [hdh]
  exact S.hψ j l

/-- `φ j ∘ d ∘ h = φ j` on `X²`. Kind: PROVED. -/
theorem φ_dh (j : Fin k) (y : X.X 2) : S.φ j (X.d 1 2 rfl (R.h 2 1 rfl y)) = S.φ j y := by
  simp only [φ, LinearMap.coe_comp, Function.comp_apply]
  rw [hdh]

/-- `φ j ∘ i = 0`. Kind: PROVED. -/
theorem φ_i (j : Fin k) (y : Y.X 2) : S.φ j (R.i.f 2 2 rfl y) = 0 := by
  simp [φ, R.h_i 2 1 rfl y]

/-- `φ j ∘ h = 0` on `X³`. Kind: PROVED. -/
theorem φ_h (j : Fin k) (z : X.X 3) : S.φ j (R.h 3 2 rfl z) = 0 := by
  simp [φ, R.h_h 3 2 1 rfl rfl z]

/-- `h u = 0`. Kind: PROVED. -/
theorem h_u (l : Fin k) : R.h 1 0 rfl (S.u l) = 0 := R.h_h 2 1 0 rfl rfl (S.w l)

/-- `h (d u) = u`. Kind: PROVED. -/
theorem h_du (l : Fin k) : R.h 2 1 rfl (S.du l) = S.u l := hdh (S.w l)

/-- `p u = 0`. Kind: PROVED. -/
theorem p_u (l : Fin k) : R.p.f 1 1 rfl (S.u l) = 0 := R.p_h 2 1 rfl (S.w l)

/-- `p (d u) = 0`. Kind: PROVED. -/
theorem p_du (l : Fin k) : R.p.f 2 2 rfl (S.du l) = 0 := by
  rw [du, R.p.comm 1 2 1 2 rfl rfl rfl rfl, p_u, map_zero]

/-! ### The disk maps -/

/-- The inclusion of the disks into `X`: `e¹_l ↦ u l`, `e²_l ↦ d u l`. Kind: definition. -/
def iDisk (n : ℤ) : (DiskIx k n → A) →ₗ[A] X.X n :=
  if h1 : n = 1 then
    castX X h1.symm ∘ₗ Fintype.linearCombination A S.u ∘ₗ
      LinearMap.funLeft A A (fun l => (⟨l, Or.inl h1⟩ : DiskIx k n))
  else if h2 : n = 2 then
    castX X h2.symm ∘ₗ Fintype.linearCombination A S.du ∘ₗ
      LinearMap.funLeft A A (fun l => (⟨l, Or.inr h2⟩ : DiskIx k n))
  else 0

theorem iDisk_one (v : DiskIx k 1 → A) : S.iDisk 1 v = ∑ l, v ⟨l, Or.inl rfl⟩ • S.u l := by
  rw [iDisk, dite_eq_left rfl]
  simp only [LinearMap.coe_comp, Function.comp_apply, Fintype.linearCombination_apply]
  rfl

theorem iDisk_two (v : DiskIx k 2 → A) : S.iDisk 2 v = ∑ l, v ⟨l, Or.inr rfl⟩ • S.du l := by
  rw [iDisk, dite_eq_right (by norm_num), dite_eq_left rfl]
  simp only [LinearMap.coe_comp, Function.comp_apply, Fintype.linearCombination_apply]
  rfl

theorem iDisk_eq_zero {n : ℤ} (h1 : n ≠ 1) (h2 : n ≠ 2) : S.iDisk n = 0 := by
  rw [iDisk, dite_eq_right h1, dite_eq_right h2]

/-- The projection of `X` onto the disks: `x ↦ (φ_j(d x))_j` in degree one, `y ↦ (φ_j y)_j` in
degree two. Kind: definition. -/
def bDisk (n : ℤ) : X.X n →ₗ[A] (DiskIx k n → A) :=
  LinearMap.pi fun l =>
    if h1 : n = 1 then S.φ l.1 ∘ₗ X.d 1 2 rfl ∘ₗ castX X h1
    else if h2 : n = 2 then S.φ l.1 ∘ₗ castX X h2
    else 0

theorem bDisk_one (x : X.X 1) (l : DiskIx k 1) : S.bDisk 1 x l = S.φ l.1 (X.d 1 2 rfl x) := by
  rw [bDisk, LinearMap.pi_apply, dite_eq_left rfl]
  rfl

theorem bDisk_two (y : X.X 2) (l : DiskIx k 2) : S.bDisk 2 y l = S.φ l.1 y := by
  rw [bDisk, LinearMap.pi_apply, dite_eq_right (by norm_num), dite_eq_left rfl]
  rfl

theorem bDisk_eq_zero {n : ℤ} (h1 : n ≠ 1) (h2 : n ≠ 2) : S.bDisk n = 0 := by
  ext x l
  rw [bDisk, LinearMap.pi_apply, dite_eq_right h1, dite_eq_right h2]
  rfl

/-- The correction of the homotopy, `g y = ∑_j φ_j(y) u_j : X² → X¹`. Kind: definition. -/
def gH (a b : ℤ) (_ : b + 1 = a) : X.X a →ₗ[A] X.X b :=
  if h : b = 1 then
    castX X h.symm ∘ₗ Fintype.linearCombination A S.u ∘ₗ LinearMap.pi (fun j => S.φ j) ∘ₗ
      castX X (show a = 2 by omega)
  else 0

theorem gH_two (y : X.X 2) : S.gH 2 1 rfl y = ∑ j, S.φ j y • S.u j := by
  rw [gH, dite_eq_left rfl]
  simp only [LinearMap.coe_comp, Function.comp_apply, Fintype.linearCombination_apply,
    LinearMap.pi_apply]
  rfl

theorem gH_eq_zero {a b : ℤ} (hab : b + 1 = a) (h : b ≠ 1) : S.gH a b hab = 0 := by
  rw [gH, dite_eq_right h]

/-- `∑_l (δ_{jl}) c_l = c_j`-type sums. Kind: PROVED. -/
theorem sum_φ_du (v : Fin k → A) (j : Fin k) : S.φ j (∑ l, v l • S.du l) = v j := by
  simp [map_sum, map_smul, φ_du]

/-! ### The disk identities -/

/-- The disk inclusion is a chain map. Kind: PROVED. -/
theorem iDisk_d (a b : ℤ) (hab : a + 1 = b) (v : DiskIx k a → A) :
    S.iDisk b (diskD k a b v) = X.d a b hab (S.iDisk a v) := by
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ (a ≠ 0 ∧ a ≠ 1 ∧ a ≠ 2) by omega) with
    rfl | rfl | rfl | ⟨h0, h1, h2⟩
  · rw [S.iDisk_eq_zero (n := 0) (by norm_num) (by norm_num), diskD_eq_zero k b (by norm_num)]
    simp
  · obtain rfl : b = 2 := by omega
    rw [iDisk_two, iDisk_one, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, diskD_apply_one]
    rfl
  · obtain rfl : b = 3 := by omega
    rw [S.iDisk_eq_zero (n := 3) (by norm_num) (by norm_num), iDisk_two, map_sum]
    simp only [LinearMap.zero_apply, map_smul, du]
    rw [Finset.sum_eq_zero fun l _ => by rw [X.d_d 1 2 3 rfl rfl, smul_zero]]
  · rw [S.iDisk_eq_zero h1 h2, S.iDisk_eq_zero (n := b) (by omega) (by omega)]
    simp

/-- The disk projection is a chain map. Kind: PROVED. -/
theorem bDisk_d (a b : ℤ) (hab : a + 1 = b) (x : X.X a) :
    S.bDisk b (X.d a b hab x) = diskD k a b (S.bDisk a x) := by
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ (a ≠ 0 ∧ a ≠ 1 ∧ a ≠ 2) by omega) with
    rfl | rfl | rfl | ⟨h0, h1, h2⟩
  · obtain rfl : b = 1 := by omega
    rw [diskD_eq_zero k 1 (by norm_num)]
    funext l
    rw [bDisk_one, X.d_d 0 1 2 hab rfl, map_zero]
    rfl
  · obtain rfl : b = 2 := by omega
    funext l
    rw [bDisk_two, diskD_apply_one, bDisk_one]
  · obtain rfl : b = 3 := by omega
    rw [S.bDisk_eq_zero (n := 3) (by norm_num) (by norm_num), diskD_eq_zero k 3 (by norm_num)]
    rfl
  · rw [S.bDisk_eq_zero (n := b) (by omega) (by omega), diskD_eq_zero k b h1]
    rfl

/-- `p ∘ (disk inclusion) = 0`. Kind: PROVED. -/
theorem p_iDisk (n : ℤ) (v : DiskIx k n → A) : R.p.f n n rfl (S.iDisk n v) = 0 := by
  rcases (show n = 1 ∨ n = 2 ∨ (n ≠ 1 ∧ n ≠ 2) by omega) with rfl | rfl | ⟨h1, h2⟩
  · rw [iDisk_one, map_sum]
    exact Finset.sum_eq_zero fun l _ => by rw [map_smul, p_u, smul_zero]
  · rw [iDisk_two, map_sum]
    exact Finset.sum_eq_zero fun l _ => by rw [map_smul, p_du, smul_zero]
  · rw [S.iDisk_eq_zero h1 h2, LinearMap.zero_apply, map_zero]

/-- `(disk projection) ∘ i = 0`. Kind: PROVED. -/
theorem bDisk_i (n : ℤ) (y : Y.X n) : S.bDisk n (R.i.f n n rfl y) = 0 := by
  rcases (show n = 1 ∨ n = 2 ∨ (n ≠ 1 ∧ n ≠ 2) by omega) with rfl | rfl | ⟨h1, h2⟩
  · funext l
    rw [bDisk_one, ← R.i.comm 1 2 1 2 rfl rfl rfl rfl, φ_i]
    rfl
  · funext l
    rw [bDisk_two, φ_i]
    rfl
  · rw [S.bDisk_eq_zero h1 h2]
    rfl

/-- `(disk projection) ∘ (disk inclusion) = 1`. Kind: PROVED. -/
theorem bDisk_iDisk (n : ℤ) (v : DiskIx k n → A) : S.bDisk n (S.iDisk n v) = v := by
  rcases (show n = 1 ∨ n = 2 ∨ (n ≠ 1 ∧ n ≠ 2) by omega) with rfl | rfl | ⟨h1, h2⟩
  · funext l
    rw [bDisk_one, iDisk_one, map_sum]
    simp only [map_smul]
    change S.φ l.1 (∑ j, v ⟨j, Or.inl rfl⟩ • S.du j) = v l
    rw [sum_φ_du]
  · funext l
    rw [bDisk_two, iDisk_two, sum_φ_du]
  · funext l
    exact absurd l.2 (by omega)

/-- `(disk inclusion) ∘ (disk projection) = d g + g d`. Kind: PROVED. -/
theorem iDisk_bDisk (a n c : ℤ) (han : a + 1 = n) (hnc : n + 1 = c) (x : X.X n) :
    S.iDisk n (S.bDisk n x) = X.d a n han (S.gH n a han x) + S.gH c n hnc (X.d n c hnc x) := by
  rcases (show n = 1 ∨ n = 2 ∨ (n ≠ 1 ∧ n ≠ 2) by omega) with rfl | rfl | ⟨h1, h2⟩
  · obtain rfl : a = 0 := by omega
    obtain rfl : c = 2 := by omega
    rw [S.gH_eq_zero han (by norm_num), LinearMap.zero_apply, map_zero, zero_add, gH_two,
      iDisk_one]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [bDisk_one]
  · obtain rfl : a = 1 := by omega
    obtain rfl : c = 3 := by omega
    rw [S.gH_eq_zero hnc (by norm_num), LinearMap.zero_apply, add_zero, gH_two, iDisk_two,
      map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [bDisk_two, map_smul]
    rfl
  · rw [S.iDisk_eq_zero h1 h2, S.gH_eq_zero han (by omega), S.gH_eq_zero hnc h1]
    simp

/-- `h g = 0`. Kind: PROVED. -/
theorem h_gH (a b c : ℤ) (hab : b + 1 = a) (hbc : c + 1 = b) (x : X.X a) :
    R.h b c hbc (S.gH a b hab x) = 0 := by
  by_cases hb : b = 1
  · subst hb
    obtain rfl : a = 2 := by omega
    obtain rfl : c = 0 := by omega
    rw [gH_two, map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_smul, h_u, smul_zero]
  · rw [S.gH_eq_zero hab hb, LinearMap.zero_apply, map_zero]

/-- `g h = 0`. Kind: PROVED. -/
theorem gH_h (a b c : ℤ) (hab : b + 1 = a) (hbc : c + 1 = b) (x : X.X a) :
    S.gH b c hbc (R.h a b hab x) = 0 := by
  by_cases hc : c = 1
  · subst hc
    obtain rfl : b = 2 := by omega
    obtain rfl : a = 3 := by omega
    rw [gH_two]
    exact Finset.sum_eq_zero fun j _ => by rw [φ_h, zero_smul]
  · rw [S.gH_eq_zero hbc hc, LinearMap.zero_apply]

/-- `g g = 0`. Kind: PROVED. -/
theorem gH_gH (a b c : ℤ) (hab : b + 1 = a) (hbc : c + 1 = b) (x : X.X a) :
    S.gH b c hbc (S.gH a b hab x) = 0 := by
  by_cases hc : c = 1
  · rw [S.gH_eq_zero hab (by omega), LinearMap.zero_apply, map_zero]
  · rw [S.gH_eq_zero hbc hc, LinearMap.zero_apply]

/-- `g i = 0`. Kind: PROVED. -/
theorem gH_i (a b : ℤ) (hab : b + 1 = a) (y : Y.X a) : S.gH a b hab (R.i.f a a rfl y) = 0 := by
  by_cases hb : b = 1
  · subst hb
    obtain rfl : a = 2 := by omega
    rw [gH_two]
    exact Finset.sum_eq_zero fun j _ => by rw [φ_i, zero_smul]
  · rw [S.gH_eq_zero hab hb, LinearMap.zero_apply]

/-- `h ∘ (disk inclusion) = g ∘ (disk inclusion)`. Kind: PROVED. -/
theorem h_iDisk (a b : ℤ) (hab : b + 1 = a) (v : DiskIx k a → A) :
    R.h a b hab (S.iDisk a v) = S.gH a b hab (S.iDisk a v) := by
  rcases (show a = 1 ∨ a = 2 ∨ (a ≠ 1 ∧ a ≠ 2) by omega) with rfl | rfl | ⟨h1, h2⟩
  · obtain rfl : b = 0 := by omega
    rw [S.gH_eq_zero hab (by norm_num), LinearMap.zero_apply, iDisk_one, map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_smul, h_u, smul_zero]
  · obtain rfl : b = 1 := by omega
    rw [gH_two, iDisk_two, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, h_du, sum_φ_du]
  · rw [S.iDisk_eq_zero h1 h2, LinearMap.zero_apply, map_zero, map_zero]

/-- `p g = 0`. Kind: PROVED. -/
theorem p_gH (a b : ℤ) (hab : b + 1 = a) (x : X.X a) : R.p.f b b rfl (S.gH a b hab x) = 0 := by
  by_cases hb : b = 1
  · subst hb
    obtain rfl : a = 2 := by omega
    rw [gH_two, map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_smul, p_u, smul_zero]
  · rw [S.gH_eq_zero hab hb, LinearMap.zero_apply, map_zero]

/-- `(disk projection) ∘ h = (disk projection) ∘ g`. Kind: PROVED. -/
theorem bDisk_h (a b : ℤ) (hab : b + 1 = a) (x : X.X a) :
    S.bDisk b (R.h a b hab x) = S.bDisk b (S.gH a b hab x) := by
  rcases (show b = 1 ∨ b = 2 ∨ (b ≠ 1 ∧ b ≠ 2) by omega) with rfl | rfl | ⟨h1, h2⟩
  · obtain rfl : a = 2 := by omega
    funext l
    rw [bDisk_one, bDisk_one, φ_dh, gH_two]
    rw [map_sum]
    simp only [map_smul]
    change _ = S.φ l.1 (∑ j, S.φ j x • S.du j)
    rw [sum_φ_du]
  · obtain rfl : a = 3 := by omega
    funext l
    rw [bDisk_two, bDisk_two, φ_h, S.gH_eq_zero hab (by norm_num), LinearMap.zero_apply,
      map_zero]
  · rw [S.bDisk_eq_zero h1 h2]
    rfl

/-! ### The padded retract -/

/-- The inclusion of the padded model. Kind: definition. -/
def padI : GHom (padCx Y k) X where
  f n m h := castX X h ∘ₗ (R.i.f n n rfl ∘ₗ LinearMap.fst A (Y.X n) (DiskIx k n → A) +
    S.iDisk n ∘ₗ LinearMap.snd A (Y.X n) (DiskIx k n → A))
  comm i i₁ j j₁ hij h₁ h₂ hj x := by
    subst hij hj
    change R.i.f i₁ i₁ rfl (Y.d i i₁ h₁ x.1) + S.iDisk i₁ (diskD k i i₁ x.2) =
      X.d i i₁ h₂ (R.i.f i i rfl x.1 + S.iDisk i x.2)
    rw [map_add, R.i.comm i i₁ i i₁ rfl h₁ h₂ rfl, S.iDisk_d i i₁ h₂]

/-- The projection onto the padded model. Kind: definition. -/
def padP : GHom X (padCx Y k) where
  f n m h := castX (padCx Y k) h ∘ₗ (R.p.f n n rfl).prod (S.bDisk n)
  comm i i₁ j j₁ hij h₁ h₂ hj x := by
    subst hij hj
    change (R.p.f i₁ i₁ rfl (X.d i i₁ h₁ x), S.bDisk i₁ (X.d i i₁ h₁ x)) =
      (Y.d i i₁ h₂ (R.p.f i i rfl x), diskD k i i₁ (S.bDisk i x))
    rw [R.p.comm i i₁ i i₁ rfl h₁ h₂ rfl, S.bDisk_d i i₁ h₁]

/-- **The padded graded deformation retract** of `X` onto `padCx Y k` (tex 4391–4440,
5394–5420): inclusion `(y, v) ↦ i y + ∑ v_l e_l`, projection `x ↦ (p x, φ(…))`, homotopy
`h − g`. All five identities of `GRetract` hold. Kind: definition (PROVED identities). -/
def padRetract : GRetract X (padCx Y k) where
  i := S.padI
  p := S.padP
  h a b hab := R.h a b hab - S.gH a b hab
  p_i n y := by
    change (R.p.f n n rfl (R.i.f n n rfl y.1 + S.iDisk n y.2),
      S.bDisk n (R.i.f n n rfl y.1 + S.iDisk n y.2)) = y
    rw [map_add, map_add, R.p_i, S.p_iDisk, add_zero, S.bDisk_i, zero_add, S.bDisk_iDisk]
    rfl
  homotopy n x := by
    change x - (R.i.f n n rfl (R.p.f n n rfl x) + S.iDisk n (S.bDisk n x)) =
      X.d (n - 1) n _ ((R.h n (n - 1) (by omega) - S.gH n (n - 1) (by omega)) x) +
        (R.h (n + 1) n rfl - S.gH (n + 1) n rfl) (X.d n (n + 1) rfl x)
    rw [S.iDisk_bDisk (n - 1) n (n + 1) (by omega) rfl x, LinearMap.sub_apply,
      LinearMap.sub_apply, map_sub, sub_add_eq_sub_sub, R.homotopy n x]
    abel
  h_h a b c hab hbc x := by
    simp only [LinearMap.sub_apply, map_sub]
    rw [R.h_h, S.h_gH a b c hab hbc, S.gH_h a b c hab hbc, S.gH_gH a b c hab hbc]
    simp
  h_i a b hab y := by
    change (R.h a b hab - S.gH a b hab) (R.i.f a a rfl y.1 + S.iDisk a y.2) = 0
    rw [LinearMap.sub_apply, map_add, map_add, R.h_i, S.gH_i, S.h_iDisk]
    simp
  p_h a b hab x := by
    change (R.p.f b b rfl ((R.h a b hab - S.gH a b hab) x),
      S.bDisk b ((R.h a b hab - S.gH a b hab) x)) = 0
    rw [LinearMap.sub_apply, map_sub, map_sub, R.p_h, S.p_gH, S.bDisk_h, sub_self, sub_self]
    rfl

end DiskSupply

end ZInQ.Contrib.OneProof.Ms3Clearing
