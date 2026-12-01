import ZInQKernel.Contrib.OneProof.K16ActivePlaceErrorShape

/-! # Active error systems killed by a power of `2`

`ActiveErrorSystem Λ` (file `K16ActivePlaceErrorShape`) bundles an inverse system of
`Λ`-modules killed by `2`. This file generalizes it to systems killed by `2 ^ k`:

* `ActiveErrorSystemK Λ k`: fields `E`, `instAddCommGroup`, `instModule`, `p` and
  `two_pow_nsmul : ∀ n (z : E n), 2 ^ k • z = 0`;
* `ActiveErrorSystem.toK`: a system killed by `2` is killed by `2 ^ 1`, and
  `ActiveErrorSystemK.toActive` is the converse for `k = 1`;
* `ActiveErrorSystemK.mono`: raising the exponent;
* `ActiveErrorSystemK.pi` (common exponent), `ActiveErrorSystemK.piSup` (finite family, the
  exponent `Finset.univ.sup k`), `ActiveErrorSystemK.prod` (two systems, exponent `max`), with
  transitions `piTrans` / `prodTrans` of lane L3;
* `ActiveErrorSystemK.lim`: the inverse limit `seqLim p`, killed by `2 ^ k`
  (`ActiveErrorSystemK.lim_two_pow_nsmul`), and
  `ActiveErrorSystemK.lim_tensor_subsingleton`: `R ⊗_Λ lim = 0` for every `Λ`-algebra `R` in
  which `2` is a unit (`..._int` for `R ⊗_ℤ lim`).
-/

open TensorProduct ZInQ.Manuscript.RC.IwasawaLimit

noncomputable section

universe u v w

namespace ZInQ.Contrib.K16LocalCone

/-- `S ⊗_Λ W = 0` when `2 ^ k • W = 0` and `2` is a unit in the `Λ`-algebra `S`. -/
theorem subsingleton_tensor_of_two_pow_nsmul {Λ : Type u} [CommRing Λ] {S : Type v} [CommRing S]
    [Algebra Λ S] {W : Type w} [AddCommGroup W] [Module Λ W] (k : ℕ)
    (hW : ∀ x : W, 2 ^ k • x = 0) (h2 : IsUnit (2 : S)) : Subsingleton (S ⊗[Λ] W) := by
  have hW' : ∀ x : W, ((2 : Λ) ^ k) • x = 0 := by
    intro x
    have h := hW x
    rw [← Nat.cast_smul_eq_nsmul Λ] at h
    simpa using h
  obtain ⟨c, hc⟩ := h2.pow k
  refine ⟨fun x y => ?_⟩
  have hz : ∀ z : S ⊗[Λ] W, z = 0 := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul s x =>
      have hs : s = ((2 : Λ) ^ k) • (↑c⁻¹ * s) := by
        rw [Algebra.smul_def, map_pow, map_ofNat, ← hc, ← mul_assoc, Units.mul_inv, one_mul]
      rw [hs, TensorProduct.smul_tmul, hW', TensorProduct.tmul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]
  rw [hz x, hz y]

/-- An inverse system of `Λ`-modules killed by `2 ^ k`: the generalization of
`ActiveErrorSystem` (the case `k = 1`, see `ActiveErrorSystem.toK`). -/
structure ActiveErrorSystemK (Λ : Type) [CommRing Λ] (k : ℕ) where
  /-- the level-`n` module -/
  E : ℕ → Type
  /-- its group structure -/
  [instAddCommGroup : ∀ n, AddCommGroup (E n)]
  /-- its `Λ`-module structure -/
  [instModule : ∀ n, Module Λ (E n)]
  /-- the transition maps -/
  p : ∀ n, E (n + 1) →ₗ[Λ] E n
  /-- every level is killed by `2 ^ k` -/
  two_pow_nsmul : ∀ n (z : E n), 2 ^ k • z = 0

attribute [instance] ActiveErrorSystemK.instAddCommGroup ActiveErrorSystemK.instModule

namespace ActiveErrorSystem

variable {Λ : Type} [CommRing Λ]

/-- **A system killed by `2` is a system killed by `2 ^ 1`.** -/
def toK (S : ActiveErrorSystem Λ) : ActiveErrorSystemK Λ 1 where
  E := S.E
  p := S.p
  two_pow_nsmul n z := by
    rw [pow_one]
    exact S.two_nsmul n z

lemma toK_E (S : ActiveErrorSystem Λ) (n : ℕ) : S.toK.E n = S.E n := rfl

lemma toK_p (S : ActiveErrorSystem Λ) (n : ℕ) : S.toK.p n = S.p n := rfl

end ActiveErrorSystem

namespace ActiveErrorSystemK

variable {Λ : Type} [CommRing Λ]

/-- The converse of `ActiveErrorSystem.toK`: a system killed by `2 ^ 1` is killed by `2`. -/
def toActive (S : ActiveErrorSystemK Λ 1) : ActiveErrorSystem Λ where
  E := S.E
  p := S.p
  two_nsmul n z := by
    have h := S.two_pow_nsmul n z
    rwa [pow_one] at h

lemma toActive_toK (S : ActiveErrorSystem Λ) : S.toK.toActive = S := rfl

lemma toK_toActive (S : ActiveErrorSystemK Λ 1) : S.toActive.toK = S := rfl

/-- `2 ^ k • z = 0` implies `2 ^ k' • z = 0` for `k ≤ k'`. -/
lemma two_pow_nsmul_of_le {A : Type v} [AddCommGroup A] {k k' : ℕ} (hk : k ≤ k') {z : A}
    (hz : 2 ^ k • z = 0) : 2 ^ k' • z = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add, mul_nsmul, hz, nsmul_zero]

/-- Raising the exponent. -/
def mono {k k' : ℕ} (hk : k ≤ k') (S : ActiveErrorSystemK Λ k) : ActiveErrorSystemK Λ k' where
  E := S.E
  p := S.p
  two_pow_nsmul n z := two_pow_nsmul_of_le hk (S.two_pow_nsmul n z)

lemma mono_E {k k' : ℕ} (hk : k ≤ k') (S : ActiveErrorSystemK Λ k) (n : ℕ) :
    (S.mono hk).E n = S.E n := rfl

/-- **The product of a family of systems with a common exponent** (e.g. over the active
places), with the transitions `piTrans`. -/
def pi {k : ℕ} {ι : Type} (S : ι → ActiveErrorSystemK Λ k) : ActiveErrorSystemK Λ k where
  E n := ∀ q, (S q).E n
  instAddCommGroup _ := Pi.addCommGroup
  instModule _ := Pi.module _ _ _
  p := piTrans (P := fun q n => (S q).E n) fun q => (S q).p
  two_pow_nsmul n z := by
    funext q
    exact (S q).two_pow_nsmul n (z q)

lemma pi_E {k : ℕ} {ι : Type} (S : ι → ActiveErrorSystemK Λ k) (n : ℕ) :
    (pi S).E n = ∀ q, (S q).E n := rfl

lemma pi_p_apply {k : ℕ} {ι : Type} (S : ι → ActiveErrorSystemK Λ k) (n : ℕ)
    (z : (pi S).E (n + 1)) (q : ι) : (pi S).p n z q = (S q).p n (z q) := rfl

/-- **The product of a finite family of systems with exponents `k q`**, killed by
`2 ^ (Finset.univ.sup k)`. -/
def piSup {ι : Type} [Fintype ι] (k : ι → ℕ) (S : ∀ q, ActiveErrorSystemK Λ (k q)) :
    ActiveErrorSystemK Λ (Finset.univ.sup k) :=
  pi fun q => (S q).mono (Finset.le_sup (f := k) (Finset.mem_univ q))

lemma piSup_E {ι : Type} [Fintype ι] (k : ι → ℕ) (S : ∀ q, ActiveErrorSystemK Λ (k q))
    (n : ℕ) : (piSup k S).E n = ∀ q, (S q).E n := rfl

lemma piSup_p_apply {ι : Type} [Fintype ι] (k : ι → ℕ) (S : ∀ q, ActiveErrorSystemK Λ (k q))
    (n : ℕ) (z : (piSup k S).E (n + 1)) (q : ι) : (piSup k S).p n z q = (S q).p n (z q) := rfl

/-- **The product of two systems**, killed by `2 ^ max k₁ k₂`, with the transitions
`prodTrans`. -/
def prod {k₁ k₂ : ℕ} (S₁ : ActiveErrorSystemK Λ k₁) (S₂ : ActiveErrorSystemK Λ k₂) :
    ActiveErrorSystemK Λ (max k₁ k₂) where
  E n := S₁.E n × S₂.E n
  instAddCommGroup _ := Prod.instAddCommGroup
  instModule _ := Prod.instModule
  p := prodTrans S₁.p S₂.p
  two_pow_nsmul n z := Prod.ext (two_pow_nsmul_of_le (le_max_left k₁ k₂) (S₁.two_pow_nsmul n z.1))
    (two_pow_nsmul_of_le (le_max_right k₁ k₂) (S₂.two_pow_nsmul n z.2))

lemma prod_E {k₁ k₂ : ℕ} (S₁ : ActiveErrorSystemK Λ k₁) (S₂ : ActiveErrorSystemK Λ k₂)
    (n : ℕ) : (prod S₁ S₂).E n = (S₁.E n × S₂.E n) := rfl

lemma prod_p_apply {k₁ k₂ : ℕ} (S₁ : ActiveErrorSystemK Λ k₁) (S₂ : ActiveErrorSystemK Λ k₂)
    (n : ℕ) (z : (prod S₁ S₂).E (n + 1)) :
    (prod S₁ S₂).p n z = (S₁.p n z.1, S₂.p n z.2) := rfl

/-- The inverse limit `lim_n E n` (lane L3's `seqLim`). -/
abbrev lim {k : ℕ} (S : ActiveErrorSystemK Λ k) : Submodule Λ (∀ n, S.E n) :=
  seqLim S.p

/-- **The limit is killed by `2 ^ k`.** -/
theorem lim_two_pow_nsmul {k : ℕ} (S : ActiveErrorSystemK Λ k) (y : S.lim) : 2 ^ k • y = 0 := by
  apply Subtype.ext
  funext n
  change (2 ^ k • (y : ∀ n, S.E n)) n = 0
  rw [Pi.smul_apply, S.two_pow_nsmul]

/-- **`R ⊗_Λ lim = 0`** for every `Λ`-algebra `R` in which `2` is a unit. -/
theorem lim_tensor_subsingleton {k : ℕ} (S : ActiveErrorSystemK Λ k) {R : Type u} [CommRing R]
    [Algebra Λ R] (h2 : IsUnit (2 : R)) : Subsingleton (R ⊗[Λ] S.lim) :=
  subsingleton_tensor_of_two_pow_nsmul k (lim_two_pow_nsmul S) h2

/-- **`R ⊗_ℤ lim = 0`** for every commutative ring `R` in which `2` is a unit. -/
theorem lim_tensor_subsingleton_int {k : ℕ} (S : ActiveErrorSystemK Λ k) {R : Type u}
    [CommRing R] (h2 : IsUnit (2 : R)) : Subsingleton (R ⊗[ℤ] S.lim) :=
  subsingleton_tensor_of_two_pow_nsmul (Λ := ℤ) k (lim_two_pow_nsmul S) h2

/-- The limit of `toK` is the limit of the original system (definitionally). -/
lemma toK_lim (S : ActiveErrorSystem Λ) : S.toK.lim = seqLim S.p := rfl

end ActiveErrorSystemK

end ZInQ.Contrib.K16LocalCone
