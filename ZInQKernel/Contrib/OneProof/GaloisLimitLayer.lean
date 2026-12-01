import Mathlib
import ZInQKernel.Contrib.OneProof.TopDegreeDescentLimit

/-!
# The limit layer: sequential inverse limits, `ℤ_[2]`-modules, lengths

Algebraic facts about sequential inverse limits `invLim X t` (from the top-degree descent file,
reused here) and about `ℤ_[2]`-modules, used for the central length computation. Everything is
for `ℕ`-indexed systems `X n` of additive groups with transitions `t n : X (n+1) →+ X n`.

Main results:

* Exactness: `invLimMap_comp`, `invLimMap_id`; `invLim_exists_preimage` (König lifting for
  levelwise finite kernels); `invLimMap_injective`; `invLimMap_surjective_of_finite_ker`;
  `invLimMap_exact` / `invLimMap_exact'` (limits of levelwise exact sequences of finite groups
  are exact).
* Reindexing: `invLimShiftEquiv` (shift `n ↦ X (k + n)`), `invLimConstEquiv` (constant system),
  `invLimEquivOfBijective`, `invLimEquivOfBijectiveFrom` (eventually bijective transitions give
  `lim X ≃+ X N`), `bijective_of_card_eventually_const`, `invLimEquivOfCardEventuallyConst`.
* `ℤ_[2]`-structures: `twoPowModule` (via `PadicInt.toZModPow` and `AddCommGroup.zmodModule`),
  `smul_eq_nsmul_toZModPow`, `module_eq_of_two_pow_torsion` (uniqueness), `toLinearMap₂`
  (additive maps are linear), `invLimSubmodule`, `invLimModule`, `invLimLinearMap`,
  `invLim_two_adic_separated`.
* Length: `exists_card_eq_two_pow`, `length_eq_log_card`, `card_eq_two_pow_length`, additivity
  wrappers around `Module.length_eq_add_of_exact` and `Module.length_prod`.
* Finite generation: `finite_of_fg_of_twoPowTorsion`, `finite_torsion_of_finite`, closure
  under submodules, quotients and extensions, and the topological Nakayama lemma
  `fg_of_separated_of_fg_mod_two` / `fg_of_separated_of_finite_quotient`.
* Pontryagin duality into `Λ₂ = ℚ_[2] ⧸ ℤ_[2]`: `baer_Λ₂`, `exists_extension`, `dual`,
  `dualMap`, `dual_exact`, `dualMap_surjective_of_injective`, `dualMap_injective_of_surjective`,
  `natCard_dual`, `natCard_dual_of_two_pow_nsmul_eq_zero`.

Instance conventions: no global instances are declared. Level groups carry arbitrary
`Module ℤ_[2]` instances; on `2`-power torsion groups these are unique, so later files may supply
`twoPowModule` or any other. The structure on an inverse limit is the named `invLimModule ht`,
to be introduced with `letI`.
-/

universe u₁ u₂ u₃

namespace ZInQ.Contrib.GaloisPT

open CategoryTheory ZInQ.Contrib.TopDegreeDescent

section Exactness

variable {X : ℕ → Type u₁} [∀ n, AddCommGroup (X n)] {t : ∀ n, X (n + 1) →+ X n}
variable {Y : ℕ → Type u₂} [∀ n, AddCommGroup (Y n)] {u : ∀ n, Y (n + 1) →+ Y n}
variable {Z : ℕ → Type u₃} [∀ n, AddCommGroup (Z n)] {v : ∀ n, Z (n + 1) →+ Z n}

/-- The identity system map induces the identity on the inverse limit. -/
theorem invLimMap_id
    (h : ∀ n x, t n (AddMonoidHom.id (X (n + 1)) x) = AddMonoidHom.id (X n) (t n x)) :
    invLimMap (t := t) (u := t) (fun n => AddMonoidHom.id (X n)) h = AddMonoidHom.id _ :=
  AddMonoidHom.ext fun _ => rfl

/-- Compatibility of a levelwise composite of two compatible families. -/
theorem compat_comp (f : ∀ n, X n →+ Y n) (g : ∀ n, Y n →+ Z n)
    (hf : ∀ n x, u n (f (n + 1) x) = f n (t n x)) (hg : ∀ n y, v n (g (n + 1) y) = g n (u n y)) :
    ∀ n x, v n ((g (n + 1)).comp (f (n + 1)) x) = (g n).comp (f n) (t n x) := by
  intro n x
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hg, hf]

/-- Functoriality: the map induced by a levelwise composite is the composite of the induced
maps. -/
theorem invLimMap_comp (f : ∀ n, X n →+ Y n) (g : ∀ n, Y n →+ Z n)
    (hf : ∀ n x, u n (f (n + 1) x) = f n (t n x)) (hg : ∀ n y, v n (g (n + 1) y) = g n (u n y))
    (hgf : ∀ n x, v n ((g (n + 1)).comp (f (n + 1)) x) = (g n).comp (f n) (t n x)) :
    invLimMap (fun n => (g n).comp (f n)) hgf = (invLimMap g hg).comp (invLimMap f hf) :=
  AddMonoidHom.ext fun _ => rfl

/-- **Lifting compatible families (König).** Let `f n : X n →+ Y n` be a compatible family with
finite kernels, and `y` a compatible family with each `y n` in the image of `f n`. Then `y` is
the image of a compatible family: the fibres `f n ⁻¹ {y n}` are nonempty finite sets (cosets of
the finite kernels) forming an inverse system, which has a section. -/
theorem invLim_exists_preimage (f : ∀ n, X n →+ Y n)
    (hf : ∀ n x, u n (f (n + 1) x) = f n (t n x)) (hker : ∀ n, Finite (f n).ker)
    (y : invLim Y u) (hy : ∀ n, (y : ∀ n, Y n) n ∈ (f n).range) :
    ∃ x : invLim X t, invLimMap f hf x = y := by
  let F : ℕ → Type u₁ := fun n => {a : X n // f n a = (y : ∀ n, Y n) n}
  let φ : ∀ n, F (n + 1) → F n := fun n a =>
    ⟨t n a.1, by rw [← hf, a.2]; exact invLim_compat y n⟩
  let G : ℕᵒᵖ ⥤ Type u₁ := Functor.ofOpSequence (X := F) (fun n => TypeCat.ofHom (φ n))
  have hfinF : ∀ n, Finite (F n) := fun n => by
    obtain ⟨a₀, ha₀⟩ := hy n
    have := hker n
    refine Finite.of_injective (fun a : F n => (⟨a.1 - a₀, by
      rw [AddMonoidHom.mem_ker, map_sub, a.2, ha₀, sub_self]⟩ : (f n).ker)) ?_
    intro a b hab
    apply Subtype.ext
    have h := congrArg Subtype.val hab
    simpa using h
  have : ∀ j : ℕᵒᵖ, Finite (G.obj j) := fun j => by
    change Finite {a : X j.unop // f j.unop a = (y : ∀ n, Y n) j.unop}
    exact hfinF j.unop
  have : ∀ j : ℕᵒᵖ, Nonempty (G.obj j) := fun j => by
    change Nonempty {a : X j.unop // f j.unop a = (y : ∀ n, Y n) j.unop}
    obtain ⟨a, ha⟩ := hy j.unop
    exact ⟨⟨a, ha⟩⟩
  obtain ⟨σ, hσ⟩ := nonempty_sections_of_finite_inverse_system G
  refine ⟨⟨fun n => (σ (Opposite.op n)).1, fun n => ?_⟩, ?_⟩
  · have h := hσ (homOfLE (Nat.le_add_right n 1)).op
    rw [Functor.ofOpSequence_map_homOfLE_succ] at h
    exact congrArg Subtype.val h
  · apply Subtype.ext
    funext n
    exact (σ (Opposite.op n)).2

/-- Levelwise injective maps induce an injective map of inverse limits. -/
theorem invLimMap_injective (f : ∀ n, X n →+ Y n) (hf : ∀ n x, u n (f (n + 1) x) = f n (t n x))
    (hinj : ∀ n, Function.Injective (f n)) : Function.Injective (invLimMap f hf) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply Subtype.ext
  funext n
  have h : f n ((x : ∀ n, X n) n) = 0 := by
    simpa using congrArg (fun z : invLim Y u => (z : ∀ n, Y n) n) hx
  have h0 : (x : ∀ n, X n) n = 0 := hinj n (by rw [h, map_zero])
  simpa using h0

/-- Levelwise surjective maps with finite kernels induce a surjective map of inverse limits. -/
theorem invLimMap_surjective_of_finite_ker (f : ∀ n, X n →+ Y n)
    (hf : ∀ n x, u n (f (n + 1) x) = f n (t n x)) (hsurj : ∀ n, Function.Surjective (f n))
    (hker : ∀ n, Finite (f n).ker) : Function.Surjective (invLimMap f hf) := fun y =>
  invLim_exists_preimage f hf hker y fun n => hsurj n _

/-- **Exactness of inverse limits of finite systems.** If `X n →f Y n →g Z n` is exact at every
level (`ker (g n) = range (f n)`), the maps are compatible with the transitions, and every `X n` is
finite, then the induced sequence of inverse limits is exact. -/
theorem invLimMap_exact (f : ∀ n, X n →+ Y n) (g : ∀ n, Y n →+ Z n)
    (hf : ∀ n x, u n (f (n + 1) x) = f n (t n x)) (hg : ∀ n y, v n (g (n + 1) y) = g n (u n y))
    (hex : ∀ n, (g n).ker = (f n).range) (hfin : ∀ n, Finite (X n)) :
    (invLimMap g hg).ker = (invLimMap f hf).range := by
  ext y
  rw [invLimMap_ker, mem_levelKer, AddMonoidHom.mem_range]
  constructor
  · intro hy
    exact invLim_exists_preimage f hf (fun n => inferInstance) y fun n => by
      rw [← hex n]
      exact hy n
  · rintro ⟨x, rfl⟩ n
    have : f n ((x : ∀ n, X n) n) ∈ (g n).ker := by
      rw [hex n]
      exact ⟨_, rfl⟩
    simpa using this

/-- `invLimMap_exact` phrased with `Function.Exact`. -/
theorem invLimMap_exact' (f : ∀ n, X n →+ Y n) (g : ∀ n, Y n →+ Z n)
    (hf : ∀ n x, u n (f (n + 1) x) = f n (t n x)) (hg : ∀ n y, v n (g (n + 1) y) = g n (u n y))
    (hex : ∀ n, Function.Exact (f n) (g n)) (hfin : ∀ n, Finite (X n)) :
    Function.Exact (invLimMap f hf) (invLimMap g hg) :=
  AddMonoidHom.exact_iff.mpr
    (invLimMap_exact f g hf hg (fun n => AddMonoidHom.exact_iff.mp (hex n)) hfin)

end Exactness

section Reindex

variable (X : ℕ → Type u₁) [∀ n, AddCommGroup (X n)] (t : ∀ n, X (n + 1) →+ X n)

/-- Transport along an equality of indices. -/
def idxCast : ∀ {a b : ℕ}, a = b → (X a →+ X b)
  | a, _, rfl => AddMonoidHom.id (X a)

@[simp]
theorem idxCast_rfl (a : ℕ) : idxCast X (rfl : a = a) = AddMonoidHom.id (X a) :=
  rfl

variable {X t}

/-- Transporting a component of a compatible family along an index equality gives the
corresponding component. -/
theorem idxCast_invLim (x : invLim X t) {a b : ℕ} (h : a = b) :
    idxCast X h ((x : ∀ n, X n) a) = (x : ∀ n, X n) b := by
  subst h
  rfl

variable (X t)

/-- The composite transition map `X m → X n` for `n ≤ m`. -/
def downTo (n : ℕ) : ∀ m : ℕ, n ≤ m → (X m →+ X n)
  | 0, _ => idxCast X (by omega : 0 = n)
  | m + 1, _ => if h' : n ≤ m then (downTo n m h').comp (t m)
      else idxCast X (by omega : m + 1 = n)

variable {X t}

theorem downTo_succ_of_le {n m : ℕ} (h' : n ≤ m) (h : n ≤ m + 1) :
    downTo X t n (m + 1) h = (downTo X t n m h').comp (t m) := by
  simp only [downTo, h', dite_true]

theorem downTo_succ_of_not_le {n m : ℕ} (h' : ¬ n ≤ m) (h : n ≤ m + 1) :
    downTo X t n (m + 1) h = idxCast X (by omega : m + 1 = n) := by
  simp only [downTo, h', dite_false]

@[simp]
theorem downTo_self (n : ℕ) (h : n ≤ n) : downTo X t n n h = AddMonoidHom.id (X n) := by
  cases n with
  | zero => rfl
  | succ m => rw [downTo_succ_of_not_le (by omega)]; rfl

/-- Composite transitions applied to a compatible family. -/
theorem downTo_invLim (x : invLim X t) (n : ℕ) :
    ∀ m (h : n ≤ m), downTo X t n m h ((x : ∀ n, X n) m) = (x : ∀ n, X n) n
  | 0, _ => idxCast_invLim x _
  | m + 1, h => by
    by_cases h' : n ≤ m
    · rw [downTo_succ_of_le h', AddMonoidHom.comp_apply, invLim_compat x m,
        downTo_invLim x n m h']
    · rw [downTo_succ_of_not_le h']
      exact idxCast_invLim x _

/-- One more transition after a composite transition. -/
theorem t_downTo (n : ℕ) :
    ∀ m (h : n + 1 ≤ m) (y : X m), t n (downTo X t (n + 1) m h y) = downTo X t n m (by omega) y
  | 0, h, _ => absurd h (by omega)
  | m + 1, h, y => by
    rw [downTo_succ_of_le (show n ≤ m by omega)]
    by_cases h' : n + 1 ≤ m
    · rw [downTo_succ_of_le h', AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
        t_downTo n m h']
    · have hm : m = n := by omega
      subst hm
      rw [downTo_succ_of_not_le h', downTo_self]
      rfl

/-- The shifted system `n ↦ X (k + n)`. -/
abbrev shiftSys (X : ℕ → Type u₁) (k : ℕ) : ℕ → Type u₁ := fun n => X (k + n)

/-- Transition maps of the shifted system. -/
def shiftTrans (t : ∀ n, X (n + 1) →+ X n) (k : ℕ) :
    ∀ n, shiftSys X k (n + 1) →+ shiftSys X k n :=
  fun n => t (k + n)

/-- Composite transitions of the shifted system agree with those of the original system. -/
theorem downTo_shift (k i : ℕ) : ∀ j (h : k + i ≤ k + j) (h' : i ≤ j),
    downTo X t (k + i) (k + j) h = downTo (shiftSys X k) (shiftTrans t k) i j h'
  | 0, h, h' => by
    obtain rfl : i = 0 := by omega
    rw [downTo_self, downTo_self]
  | j + 1, h, h' => by
    by_cases hij : i ≤ j
    · have e1 := downTo_succ_of_le (X := X) (t := t) (n := k + i) (m := k + j) (by omega) h
      rw [downTo_succ_of_le (X := shiftSys X k) (t := shiftTrans t k) hij,
        ← downTo_shift k i j (by omega) hij]
      exact e1
    · obtain rfl : i = j + 1 := by omega
      rw [downTo_self, downTo_self]

/-- Restriction of a compatible family to the shifted system. -/
def toShift (k : ℕ) : invLim X t →+ invLim (shiftSys X k) (shiftTrans t k) where
  toFun x := ⟨fun n => (x : ∀ n, X n) (k + n), fun n => invLim_compat x (k + n)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Extension of a compatible family of the shifted system to the original system. -/
def fromShift (k : ℕ) : invLim (shiftSys X k) (shiftTrans t k) →+ invLim X t where
  toFun z := ⟨fun n => downTo X t n (k + n) (Nat.le_add_left n k) ((z : ∀ n, X (k + n)) n),
    fun n => by
      simp only
      rw [t_downTo]
      have e := DFunLike.congr_fun (downTo_succ_of_le (X := X) (t := t) (n := n) (m := k + n)
        (Nat.le_add_left n k) (by omega)) ((z : ∀ n, X (k + n)) (n + 1))
      refine e.trans ?_
      rw [AddMonoidHom.comp_apply]
      congr 1
      exact invLim_compat z n⟩
  map_zero' := by
    apply Subtype.ext
    funext n
    simp
  map_add' a b := by
    apply Subtype.ext
    funext n
    simp

/-- **Reindexing.** The inverse limit of the shifted system `n ↦ X (k + n)` is isomorphic to the
inverse limit of `X`. (The shift is written `k + n` so that the shifted transition maps are
definitionally `t (k + n)`.) -/
noncomputable def invLimShiftEquiv (k : ℕ) :
    invLim (shiftSys X k) (shiftTrans t k) ≃+ invLim X t where
  toFun := fromShift k
  invFun := toShift k
  left_inv z := by
    apply Subtype.ext
    funext i
    change downTo X t (k + i) (k + (k + i)) _ ((z : ∀ n, X (k + n)) (k + i)) = _
    rw [downTo_shift k i (k + i) _ (Nat.le_add_left i k)]
    exact downTo_invLim z i (k + i) _
  right_inv x := by
    apply Subtype.ext
    funext n
    exact downTo_invLim x n (k + n) _
  map_add' := (fromShift k).map_add

theorem invLimShiftEquiv_symm_apply (k : ℕ) (x : invLim X t) (n : ℕ) :
    (((invLimShiftEquiv k).symm x : invLim (shiftSys X k) (shiftTrans t k)) :
      ∀ n, X (k + n)) n = (x : ∀ n, X n) (k + n) :=
  rfl

/-- Composite transitions down to level `0` of a system with bijective transitions are
bijective. -/
theorem downTo_zero_bijective (hbij : ∀ n, Function.Bijective (t n)) :
    ∀ m, Function.Bijective (downTo X t 0 m (Nat.zero_le m))
  | 0 => by rw [downTo_self]; exact Function.bijective_id
  | m + 1 => by
    rw [downTo_succ_of_le (Nat.zero_le m)]
    exact (downTo_zero_bijective hbij m).comp (hbij m)

/-- Evaluation of a compatible family at level `N`. -/
def invLimEval (N : ℕ) : invLim X t →+ X N :=
  (Pi.evalAddMonoidHom X N).comp (invLim X t).subtype

@[simp]
theorem invLimEval_apply (N : ℕ) (x : invLim X t) : invLimEval N x = (x : ∀ n, X n) N :=
  rfl

/-- If all transition maps are bijective, evaluation at level `0` is bijective. -/
theorem invLimEval_zero_bijective (hbij : ∀ n, Function.Bijective (t n)) :
    Function.Bijective (invLimEval (t := t) 0) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    apply Subtype.ext
    funext n
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply]
    induction n with
    | zero => exact hx
    | succ n ih =>
      apply (hbij n).1
      rw [invLim_compat x n, ih, map_zero]
  · intro a
    let s : ∀ m, X m := fun m => Function.surjInv (downTo_zero_bijective hbij m).2 a
    have hs : ∀ m, downTo X t 0 m (Nat.zero_le m) (s m) = a := fun m =>
      Function.surjInv_eq (downTo_zero_bijective hbij m).2 a
    refine ⟨⟨s, fun n => ?_⟩, ?_⟩
    · apply (downTo_zero_bijective hbij n).1
      have e := DFunLike.congr_fun (downTo_succ_of_le (X := X) (t := t) (n := 0) (m := n)
        (Nat.zero_le n) (Nat.zero_le (n + 1))) (s (n + 1))
      rw [AddMonoidHom.comp_apply] at e
      rw [← e, hs, hs]
    · have := hs 0
      rw [downTo_self] at this
      exact this

/-- **Systems with bijective transitions.** If every transition map is bijective, the inverse
limit is isomorphic to `X 0` via evaluation. -/
noncomputable def invLimEquivOfBijective (hbij : ∀ n, Function.Bijective (t n)) :
    invLim X t ≃+ X 0 :=
  AddEquiv.ofBijective (invLimEval 0) (invLimEval_zero_bijective hbij)

theorem invLimEquivOfBijective_apply (hbij : ∀ n, Function.Bijective (t n)) (x : invLim X t) :
    invLimEquivOfBijective hbij x = (x : ∀ n, X n) 0 :=
  rfl

/-- **Eventually bijective systems.** If the transition maps `t n` are bijective for all `n ≥ N`,
the inverse limit is isomorphic to `X N` via evaluation at level `N`. -/
noncomputable def invLimEquivOfBijectiveFrom (N : ℕ)
    (hbij : ∀ n, N ≤ n → Function.Bijective (t n)) : invLim X t ≃+ X N :=
  (invLimShiftEquiv (t := t) N).symm.trans
    (invLimEquivOfBijective (X := shiftSys X N) (t := shiftTrans t N)
      (fun n => hbij (N + n) (Nat.le_add_right N n)))

theorem invLimEquivOfBijectiveFrom_apply (N : ℕ) (hbij : ∀ n, N ≤ n → Function.Bijective (t n))
    (x : invLim X t) : invLimEquivOfBijectiveFrom N hbij x = (x : ∀ n, X n) N :=
  rfl

/-- **Constant systems.** The inverse limit of the constant system with identity transitions is
the group itself, via evaluation at level `0`. -/
def invLimConstEquiv (A : Type u₁) [AddCommGroup A] :
    invLim (fun _ : ℕ => A) (fun _ => AddMonoidHom.id A) ≃+ A where
  toFun x := (x : ℕ → A) 0
  invFun a := ⟨fun _ => a, fun _ => rfl⟩
  left_inv x := by
    apply Subtype.ext
    funext n
    induction n with
    | zero => rfl
    | succ n ih => exact ih.trans (invLim_compat x n).symm
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- **Eventually constant cardinalities.** For a system of finite groups with surjective
transition maps, if `Nat.card (X n) = Nat.card (X N)` for all `n ≥ N`, then `t n` is bijective
for every `n ≥ N`. -/
theorem bijective_of_card_eventually_const (hsurj : ∀ n, Function.Surjective (t n))
    (hfin : ∀ n, Finite (X n)) (N : ℕ) (hcard : ∀ n, N ≤ n → Nat.card (X n) = Nat.card (X N)) :
    ∀ n, N ≤ n → Function.Bijective (t n) := fun n hn =>
  (hsurj n).bijective_of_nat_card_le (by rw [hcard n hn, hcard (n + 1) (by omega)])

/-- For a surjective system of finite groups whose cardinalities are constant from level `N` on,
the inverse limit is isomorphic to `X N`. -/
noncomputable def invLimEquivOfCardEventuallyConst (hsurj : ∀ n, Function.Surjective (t n))
    (hfin : ∀ n, Finite (X n)) (N : ℕ) (hcard : ∀ n, N ≤ n → Nat.card (X n) = Nat.card (X N)) :
    invLim X t ≃+ X N :=
  invLimEquivOfBijectiveFrom N (bijective_of_card_eventually_const hsurj hfin N hcard)

end Reindex

section TwoAdic

/-!
### `ℤ_[2]`-module structures on `2`-power torsion groups

Convention for later files: a level group `G` killed by `2 ^ n` may carry *any*
`Module ℤ_[2] G` instance; all such instances agree (`module_eq_of_two_pow_torsion`), and the
action is given by `r • x = (PadicInt.toZModPow n r).val • x` (`smul_eq_nsmul_toZModPow`). A
canonical choice is `twoPowModule G n h`, the composite of `AddCommGroup.zmodModule` (the
`ZMod (2 ^ n)`-module structure) with the reduction `PadicInt.toZModPow n`. Additive maps out of
`2`-power torsion groups are automatically `ℤ_[2]`-linear (`toLinearMap₂`).
-/

variable {G : Type u₁} [AddCommGroup G] {H : Type u₂} [AddCommGroup H]

/-- The `ℤ_[2]`-module structure on an additive group killed by `2 ^ n`: the `ZMod (2 ^ n)`-module
structure `AddCommGroup.zmodModule` pulled back along `PadicInt.toZModPow n : ℤ_[2] → ZMod (2^n)`.
This is a named definition, not a global instance. -/
noncomputable abbrev twoPowModule (G : Type u₁) [AddCommGroup G] (n : ℕ)
    (h : ∀ x : G, (2 ^ n : ℕ) • x = 0) : Module ℤ_[2] G :=
  letI : Module (ZMod (2 ^ n)) G := AddCommGroup.zmodModule h
  Module.compHom G (PadicInt.toZModPow (p := 2) n)

/-- **The `ℤ_[2]`-action on an element killed by `2 ^ n`.** For any `ℤ_[2]`-module structure, if
`2 ^ n • x = 0` then `r • x = m • x`, where `m` is the representative in `[0, 2 ^ n)` of the
reduction of `r` modulo `2 ^ n`. (Indeed `r - m ∈ 2 ^ n ℤ_[2]`.) -/
theorem smul_eq_nsmul_toZModPow [Module ℤ_[2] G] {n : ℕ} {x : G} (hx : (2 ^ n : ℕ) • x = 0)
    (r : ℤ_[2]) : r • x = (PadicInt.toZModPow (p := 2) n r).val • x := by
  have hmem : r - ((PadicInt.toZModPow (p := 2) n r).val : ℤ_[2]) ∈
      RingHom.ker (PadicInt.toZModPow (p := 2) n) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hmem
  obtain ⟨s, hs⟩ := hmem
  have hr : r = ((PadicInt.toZModPow (p := 2) n r).val : ℤ_[2]) + s * ((2 ^ n : ℕ) : ℤ_[2]) := by
    rw [mul_comm, Nat.cast_pow, ← hs]
    ring
  have hr' : r • x = (((PadicInt.toZModPow (p := 2) n r).val : ℤ_[2]) +
      s * ((2 ^ n : ℕ) : ℤ_[2])) • x := congrArg (· • x) hr
  rw [hr', add_smul, Nat.cast_smul_eq_nsmul, mul_smul, Nat.cast_smul_eq_nsmul, hx, smul_zero,
    add_zero]

/-- On a group killed by `2 ^ n`, the `ℤ_[2]`-action is through `ZMod (2 ^ n)`. -/
theorem smul_eq_nsmul_toZModPow_of_torsion [Module ℤ_[2] G] {n : ℕ}
    (h : ∀ x : G, (2 ^ n : ℕ) • x = 0) (r : ℤ_[2]) (x : G) :
    r • x = (PadicInt.toZModPow (p := 2) n r).val • x :=
  smul_eq_nsmul_toZModPow (h x) r

/-- **Uniqueness of the `ℤ_[2]`-module structure.** On an additive group killed by `2 ^ n`, any
two `ℤ_[2]`-module structures coincide. -/
theorem module_eq_of_two_pow_torsion {n : ℕ} (h : ∀ x : G, (2 ^ n : ℕ) • x = 0)
    (P Q : Module ℤ_[2] G) : P = Q :=
  Module.ext' P Q fun r x => by
    rw [@smul_eq_nsmul_toZModPow G _ P n x (h x) r, @smul_eq_nsmul_toZModPow G _ Q n x (h x) r]

/-- **Additive maps are `ℤ_[2]`-linear.** For arbitrary `ℤ_[2]`-module structures, an additive map
`f : G →+ H` commutes with the `ℤ_[2]`-action on every element killed by a power of `2`. -/
theorem map_smul_of_two_pow [Module ℤ_[2] G] [Module ℤ_[2] H] (f : G →+ H) {n : ℕ} {x : G}
    (hx : (2 ^ n : ℕ) • x = 0) (r : ℤ_[2]) : f (r • x) = r • f x := by
  have hfx : (2 ^ n : ℕ) • f x = 0 := by rw [← map_nsmul, hx, map_zero]
  rw [smul_eq_nsmul_toZModPow hx, map_nsmul, smul_eq_nsmul_toZModPow hfx]

/-- An additive map out of a group killed by `2 ^ n`, viewed as a `ℤ_[2]`-linear map (for any
`ℤ_[2]`-module structures on source and target). -/
def toLinearMap₂ [Module ℤ_[2] G] [Module ℤ_[2] H] (f : G →+ H) {n : ℕ}
    (h : ∀ x : G, (2 ^ n : ℕ) • x = 0) : G →ₗ[ℤ_[2]] H where
  toFun := f
  map_add' := f.map_add
  map_smul' r x := map_smul_of_two_pow f (h x) r

@[simp]
theorem toLinearMap₂_apply [Module ℤ_[2] G] [Module ℤ_[2] H] (f : G →+ H) {n : ℕ}
    (h : ∀ x : G, (2 ^ n : ℕ) • x = 0) (x : G) : toLinearMap₂ f h x = f x :=
  rfl

/-! ### The `ℤ_[2]`-module structure on an inverse limit -/

variable {X : ℕ → Type u₁} [∀ n, AddCommGroup (X n)] [∀ n, Module ℤ_[2] (X n)]
  {t : ∀ n, X (n + 1) →+ X n}
variable {Y : ℕ → Type u₂} [∀ n, AddCommGroup (Y n)] [∀ n, Module ℤ_[2] (Y n)]
  {u : ∀ n, Y (n + 1) →+ Y n}

/-- For a system of `2`-power torsion groups (`X n` killed by `2 ^ k n`), the transition maps are
`ℤ_[2]`-linear, whatever `ℤ_[2]`-module structures the levels carry. -/
theorem trans_smul_of_two_pow {k : ℕ → ℕ} (hX : ∀ n (x : X n), (2 ^ k n : ℕ) • x = 0) :
    ∀ n (r : ℤ_[2]) (x : X (n + 1)), t n (r • x) = r • t n x := fun n r x =>
  map_smul_of_two_pow (t n) (hX (n + 1) x) r

/-- With `ℤ_[2]`-linear transition maps, the inverse limit is closed under the `ℤ_[2]`-action on
the product. -/
theorem invLim_smul_mem (ht : ∀ n (r : ℤ_[2]) (x : X (n + 1)), t n (r • x) = r • t n x)
    (r : ℤ_[2]) {x : ∀ n, X n} (hx : x ∈ invLim X t) : r • x ∈ invLim X t := fun n => by
  change t n (r • x (n + 1)) = r • x n
  rw [ht, hx n]

/-- The inverse limit as a `ℤ_[2]`-submodule of the product `∀ n, X n`. -/
def invLimSubmodule (ht : ∀ n (r : ℤ_[2]) (x : X (n + 1)), t n (r • x) = r • t n x) :
    Submodule ℤ_[2] (∀ n, X n) :=
  { (invLim X t).toAddSubmonoid with
    smul_mem' := fun r _ hx => invLim_smul_mem ht r hx }

theorem invLimSubmodule_toAddSubgroup
    (ht : ∀ n (r : ℤ_[2]) (x : X (n + 1)), t n (r • x) = r • t n x) :
    (invLimSubmodule ht).toAddSubgroup = invLim X t :=
  rfl

/-- The `ℤ_[2]`-module structure on the inverse limit, acting componentwise (a named definition,
not a global instance). It is determined by the level structures `∀ n, Module ℤ_[2] (X n)` and
needs only that the transitions are `ℤ_[2]`-linear (automatic for `2`-power torsion levels, see
`trans_smul_of_two_pow`). -/
@[instance_reducible]
noncomputable def invLimModule (ht : ∀ n (r : ℤ_[2]) (x : X (n + 1)), t n (r • x) = r • t n x) :
    Module ℤ_[2] (invLim X t) where
  smul r x := ⟨r • (x : ∀ n, X n), invLim_smul_mem ht r x.2⟩
  one_smul _ := Subtype.ext (one_smul _ _)
  mul_smul r s x := Subtype.ext (mul_smul r s (x : ∀ n, X n))
  smul_zero r := Subtype.ext (smul_zero r)
  smul_add r x y := Subtype.ext (smul_add r (x : ∀ n, X n) y)
  add_smul r s x := Subtype.ext (add_smul r s (x : ∀ n, X n))
  zero_smul x := Subtype.ext (zero_smul _ (x : ∀ n, X n))

theorem invLimModule_smul_coe (ht : ∀ n (r : ℤ_[2]) (x : X (n + 1)), t n (r • x) = r • t n x)
    (r : ℤ_[2]) (x : invLim X t) (n : ℕ) :
    ((@HSMul.hSMul ℤ_[2] (invLim X t) (invLim X t)
      (@instHSMul _ _ (invLimModule ht).toSMul) r x : invLim X t) : ∀ n, X n) n =
      r • (x : ∀ n, X n) n :=
  rfl

/-- The map of inverse limits induced by a compatible family of `ℤ_[2]`-linear maps is
`ℤ_[2]`-linear for the structures `invLimModule`. -/
theorem invLimMap_smul (ht : ∀ n (r : ℤ_[2]) (x : X (n + 1)), t n (r • x) = r • t n x)
    (hu : ∀ n (r : ℤ_[2]) (y : Y (n + 1)), u n (r • y) = r • u n y)
    (s : ∀ n, X n →+ Y n) (hs : ∀ n x, u n (s (n + 1) x) = s n (t n x))
    (hsl : ∀ n (r : ℤ_[2]) (x : X n), s n (r • x) = r • s n x) (r : ℤ_[2]) (x : invLim X t) :
    letI := invLimModule ht
    letI := invLimModule hu
    invLimMap s hs (r • x) = r • invLimMap s hs x := by
  apply Subtype.ext
  funext n
  exact hsl n r _

/-- The induced map of inverse limits as a `ℤ_[2]`-linear map. -/
def invLimLinearMap (ht : ∀ n (r : ℤ_[2]) (x : X (n + 1)), t n (r • x) = r • t n x)
    (hu : ∀ n (r : ℤ_[2]) (y : Y (n + 1)), u n (r • y) = r • u n y)
    (s : ∀ n, X n →+ Y n) (hs : ∀ n x, u n (s (n + 1) x) = s n (t n x))
    (hsl : ∀ n (r : ℤ_[2]) (x : X n), s n (r • x) = r • s n x) :
    letI := invLimModule ht
    letI := invLimModule hu
    invLim X t →ₗ[ℤ_[2]] invLim Y u :=
  letI := invLimModule ht
  letI := invLimModule hu
  { toFun := invLimMap s hs
    map_add' := (invLimMap s hs).map_add
    map_smul' := invLimMap_smul ht hu s hs hsl }

/-- **The inverse limit of `2`-power torsion groups is `2`-adically separated.** If `X n` is killed
by `2 ^ k n`, an element of the inverse limit divisible by every power of `2` (for the structure
`invLimModule`) is zero: its `n`-th component is divisible by `2 ^ k n`. -/
theorem invLim_two_adic_separated
    (ht : ∀ n (r : ℤ_[2]) (x : X (n + 1)), t n (r • x) = r • t n x)
    {k : ℕ → ℕ} (hX : ∀ n (x : X n), (2 ^ k n : ℕ) • x = 0) :
    letI := invLimModule ht
    ∀ x : invLim X t, (∀ m : ℕ, ∃ y : invLim X t, x = (2 ^ m : ℤ_[2]) • y) → x = 0 := by
  intro x hx
  apply Subtype.ext
  funext n
  obtain ⟨y, rfl⟩ := hx (k n)
  change ((2 : ℤ_[2]) ^ k n) • (y : ∀ n, X n) n = 0
  rw [show ((2 : ℤ_[2]) ^ k n) = ((2 ^ k n : ℕ) : ℤ_[2]) by push_cast; ring,
    Nat.cast_smul_eq_nsmul, hX]

end TwoAdic

section Length

variable {B : Type u₁} [AddCommGroup B] [Module ℤ_[2] B]

/-- An odd natural number is a unit of `ℤ_[2]`. -/
theorem isUnit_natCast_of_odd {p : ℕ} (hp : ¬ 2 ∣ p) : IsUnit (p : ℤ_[2]) := by
  by_contra h
  have h' : (p : ℤ_[2]) ∈ nonunits ℤ_[2] := h
  rw [PadicInt.mem_nonunits, PadicInt.norm_lt_one_iff_dvd] at h'
  obtain ⟨c, hc⟩ := h'
  have h2 := congrArg (PadicInt.toZMod (p := 2)) hc
  rw [map_natCast, map_mul, map_natCast, ZMod.natCast_self, zero_mul] at h2
  exact hp (Fin.natCast_eq_zero.mp h2)

/-- A `ℤ_[2]`-module has no nonzero elements of odd order. -/
theorem eq_zero_of_odd_nsmul_eq_zero {p : ℕ} (hp : ¬ 2 ∣ p) {x : B} (hx : p • x = 0) : x = 0 := by
  obtain ⟨w, hw⟩ := isUnit_natCast_of_odd hp
  have : ((w⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) • ((p : ℤ_[2]) • x) = x := by
    rw [← hw, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  rw [← this, Nat.cast_smul_eq_nsmul, hx, smul_zero]

/-- A module whose underlying set has exactly two elements is simple. -/
theorem isSimpleModule_of_card_eq_two {R : Type u₂} {M : Type u₃} [Ring R] [AddCommGroup M]
    [Module R M] (h : Nat.card M = 2) : IsSimpleModule R M := by
  classical
  have : Finite M := Nat.finite_of_card_ne_zero (by omega)
  have : Nontrivial M := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  rw [isSimpleModule_iff]
  refine { eq_bot_or_eq_top := fun S => ?_ }
  by_cases hS : ∃ y ∈ S, y ≠ 0
  · right
    obtain ⟨y, hyS, hy0⟩ := hS
    rw [eq_top_iff]
    intro z _
    obtain ⟨w, -, hw⟩ := (Nat.card_eq_two_iff' (0 : M)).mp h
    by_cases hz : z = 0
    · rw [hz]; exact S.zero_mem
    · rw [hw z hz, ← hw y hy0]
      exact hyS
  · left
    simp only [not_exists, not_and, not_not] at hS
    rw [eq_bot_iff]
    intro z hz
    exact (Submodule.mem_bot R).mpr (hS z hz)

/-- The submodule generated by an element of additive order `2` has exactly two elements. -/
theorem card_span_eq_two {x : B} (hx : addOrderOf x = 2) :
    Nat.card (Submodule.span ℤ_[2] {x}) = 2 := by
  have h2x : (2 ^ 1 : ℕ) • x = 0 := by rw [pow_one, ← hx]; exact addOrderOf_nsmul_eq_zero x
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [addOrderOf_zero] at hx
    omega
  rw [Nat.card_eq_two_iff' (0 : Submodule.span ℤ_[2] {x})]
  refine ⟨⟨x, Submodule.mem_span_singleton_self x⟩, fun h => hx0 (congrArg Subtype.val h), ?_⟩
  rintro ⟨y, hy⟩ hy0
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
  apply Subtype.ext
  change r • x = x
  rw [smul_eq_nsmul_toZModPow h2x r]
  have hlt : (PadicInt.toZModPow (p := 2) 1 r).val < 2 := ZMod.val_lt _
  interval_cases hv : (PadicInt.toZModPow (p := 2) 1 r).val
  · exfalso
    apply hy0
    apply Subtype.ext
    change r • x = 0
    rw [smul_eq_nsmul_toZModPow h2x r, hv, zero_smul]
  · exact one_smul ℕ x

/-- **Length of finite `ℤ_[2]`-modules, combined form.** A finite `ℤ_[2]`-module of order `N`
has `N = 2 ^ k` and length `k`. Induction on `N`: a nontrivial such module has an element of
order `2` (odd primes cannot divide `N`, being units of `ℤ_[2]`), which spans a simple submodule
of order `2`; length is additive along `0 → span → B → B/span → 0`. -/
theorem card_and_length_aux : ∀ (N : ℕ) (B : Type u₁) [AddCommGroup B] [Module ℤ_[2] B]
    [Finite B], Nat.card B = N → ∃ k : ℕ, N = 2 ^ k ∧ Module.length ℤ_[2] B = k := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro B _ _ _ hN
    by_cases h1 : N = 1
    · subst h1
      have : Subsingleton B := (Nat.card_eq_one_iff_unique.mp hN).1
      exact ⟨0, rfl, by rw [Module.length_eq_zero]; rfl⟩
    · obtain ⟨p, hp, hpN⟩ := Nat.exists_prime_and_dvd h1
      have : Fact p.Prime := ⟨hp⟩
      obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' p (hN ▸ hpN)
      have hp2 : p = 2 := by
        by_contra hne
        have hodd : ¬ 2 ∣ p := fun h2 =>
          hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2).symm
        have hx0 : x = 0 := eq_zero_of_odd_nsmul_eq_zero hodd (hx ▸ addOrderOf_nsmul_eq_zero x)
        rw [hx0, addOrderOf_zero] at hx
        exact hp.one_lt.ne hx
      subst hp2
      set S := Submodule.span ℤ_[2] {x}
      have hS : Nat.card S = 2 := card_span_eq_two hx
      have hcard := Submodule.card_eq_card_quotient_mul_card S
      rw [hS, hN] at hcard
      have hQ : Nat.card (B ⧸ S) < N := by
        have hpos : 0 < N := by
          rw [← hN]; exact Nat.card_pos
        omega
      have : Finite (B ⧸ S) := Finite.of_surjective S.mkQ (Submodule.mkQ_surjective S)
      obtain ⟨k, hk, hlen⟩ := ih _ hQ (B ⧸ S) rfl
      have hlenB := Module.length_eq_add_of_exact S.subtype S.mkQ (Submodule.subtype_injective S)
        (Submodule.mkQ_surjective S) (LinearMap.exact_subtype_mkQ S)
      have : IsSimpleModule ℤ_[2] S := isSimpleModule_of_card_eq_two hS
      rw [Module.length_eq_one ℤ_[2] S, hlen] at hlenB
      refine ⟨k + 1, ?_, ?_⟩
      · rw [hcard, hk, pow_succ, mul_comm]
      · rw [hlenB]
        push_cast
        ring

/-- **Finite `ℤ_[2]`-modules are `2`-groups.** -/
theorem exists_card_eq_two_pow [Finite B] : ∃ k : ℕ, Nat.card B = 2 ^ k := by
  obtain ⟨k, hk, -⟩ := card_and_length_aux (Nat.card B) B rfl
  exact ⟨k, hk⟩

/-- **Length = log₂ of the order.** For a finite additive group `B` with any `ℤ_[2]`-module
structure, `Module.length ℤ_[2] B = log₂ (Nat.card B)`. -/
theorem length_eq_log_card [Finite B] :
    Module.length ℤ_[2] B = (Nat.log 2 (Nat.card B) : ℕ∞) := by
  obtain ⟨k, hk, hlen⟩ := card_and_length_aux (Nat.card B) B rfl
  rw [hlen, hk, Nat.log_pow (by norm_num)]

/-- The order of a finite `ℤ_[2]`-module is `2 ^ length`. -/
theorem card_eq_two_pow_length [Finite B] {k : ℕ} (hk : Module.length ℤ_[2] B = k) :
    Nat.card B = 2 ^ k := by
  obtain ⟨j, hj, hlen⟩ := card_and_length_aux (Nat.card B) B rfl
  rw [hk] at hlen
  rw [hj, Nat.cast_inj.mp hlen]

/-- Additivity of length along a submodule and its quotient (`Module.length_eq_add_of_exact`). -/
theorem length_eq_length_submodule_add_quotient (S : Submodule ℤ_[2] B) :
    Module.length ℤ_[2] B = Module.length ℤ_[2] S + Module.length ℤ_[2] (B ⧸ S) :=
  Module.length_eq_add_of_exact S.subtype S.mkQ (Submodule.subtype_injective S)
    (Submodule.mkQ_surjective S) (LinearMap.exact_subtype_mkQ S)

/-- Additivity of length on products (`Module.length_prod`). -/
theorem length_prod_eq (C : Type u₂) [AddCommGroup C] [Module ℤ_[2] C] :
    Module.length ℤ_[2] (B × C) = Module.length ℤ_[2] B + Module.length ℤ_[2] C :=
  Module.length_prod ℤ_[2] B C

/-- Additivity of length on short exact sequences of `ℤ_[2]`-modules
(`Module.length_eq_add_of_exact`). -/
theorem length_eq_add_of_exact₂ {A : Type u₂} {C : Type u₃} [AddCommGroup A] [Module ℤ_[2] A]
    [AddCommGroup C] [Module ℤ_[2] C] (f : A →ₗ[ℤ_[2]] B) (g : B →ₗ[ℤ_[2]] C)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g) :
    Module.length ℤ_[2] B = Module.length ℤ_[2] A + Module.length ℤ_[2] C :=
  Module.length_eq_add_of_exact f g hf hg hfg

end Length

section FiniteGeneration

/-!
### Finite generation over `ℤ_[2]`

* a finitely generated `ℤ_[2]`-module all of whose elements are killed by powers of `2` is
  finite;
* every torsion element is killed by a power of `2`, and the torsion submodule of a finitely
  generated module is finite;
* finite generation passes to submodules and quotients, and finiteness and finite generation
  pass to extensions;
* the topological Nakayama lemma: a `2`-adically separated module whose reduction modulo `2`
  is generated by finitely many elements is generated by those elements. Only the completeness
  of `ℤ_[2]` is used, not that of the module.
-/

variable {X : Type u₁} [AddCommGroup X] [Module ℤ_[2] X]

/-- In a finitely generated `ℤ_[2]`-module in which every element is killed by some power
of `2`, a single power `2 ^ v` kills every element. -/
theorem exists_pow_smul_eq_zero_of_fg [Module.Finite ℤ_[2] X]
    (h : ∀ x : X, ∃ n : ℕ, (2 ^ n : ℕ) • x = 0) :
    ∃ v : ℕ, ∀ x : X, (2 ^ v : ℕ) • x = 0 := by
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := ℤ_[2]) (M := X)
  choose n hn using h
  refine ⟨S.sup n, fun x => ?_⟩
  have hle : Submodule.span ℤ_[2] (S : Set X) ≤
      LinearMap.ker ((2 ^ S.sup n : ℕ) • LinearMap.id : X →ₗ[ℤ_[2]] X) := by
    rw [Submodule.span_le]
    intro s hs
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := n) hs)
    rw [hk, pow_add, mul_comm, mul_smul, hn s, smul_zero]
  have hx : x ∈ Submodule.span ℤ_[2] (S : Set X) := by rw [hS]; exact Submodule.mem_top
  have h' := LinearMap.mem_ker.1 (hle hx)
  rwa [LinearMap.smul_apply, LinearMap.id_apply] at h'

/-- A finitely generated `ℤ_[2]`-module in which every element is killed by a power of `2`
is finite. Proof: with a finite generating set `S` and a uniform exponent `v`, the map
`(S → ZMod (2 ^ v)) → X`, `c ↦ ∑ s, (c s).val • s`, is surjective. -/
theorem finite_of_fg_of_twoPowTorsion [Module.Finite ℤ_[2] X]
    (h : ∀ x : X, ∃ n : ℕ, (2 ^ n : ℕ) • x = 0) : Finite X := by
  obtain ⟨v, hv⟩ := exists_pow_smul_eq_zero_of_fg h
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := ℤ_[2]) (M := X)
  let φ : (S → ZMod (2 ^ v)) → X := fun c => ∑ s : S, (c s).val • (s : X)
  refine Finite.of_surjective φ ?_
  intro x
  have hx : x ∈ Submodule.span ℤ_[2] (S : Set X) := by rw [hS]; exact Submodule.mem_top
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 hx
  refine ⟨fun s => PadicInt.toZModPow v (f s), ?_⟩
  rw [← hf, ← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [smul_eq_nsmul_toZModPow_of_torsion hv]

/-- Every element of the torsion submodule of a `ℤ_[2]`-module is killed by a power of `2`:
a nonzero `a : ℤ_[2]` is a unit times `2 ^ valuation a`. -/
theorem isTwoPow_of_mem_torsion {x : X} (hx : x ∈ Submodule.torsion ℤ_[2] X) :
    ∃ v : ℕ, (2 ^ v : ℕ) • x = 0 := by
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x).1 hx
  have ha0 : (a : ℤ_[2]) ≠ 0 := nonZeroDivisors.coe_ne_zero a
  refine ⟨(a : ℤ_[2]).valuation, ?_⟩
  have hspec := PadicInt.unitCoeff_spec ha0
  have h1 : ((PadicInt.unitCoeff ha0 : ℤ_[2])) •
      ((2 ^ (a : ℤ_[2]).valuation : ℕ) • x) = 0 := by
    rw [← Nat.cast_smul_eq_nsmul ℤ_[2], smul_smul, Nat.cast_pow, ← hspec]
    exact ha
  exact ((PadicInt.unitCoeff ha0).isUnit.smul_eq_zero).1 h1

/-- The torsion submodule of a finitely generated `ℤ_[2]`-module is finite. -/
theorem finite_torsion_of_finite [Module.Finite ℤ_[2] X] :
    Finite (Submodule.torsion ℤ_[2] X) := by
  have : IsNoetherian ℤ_[2] X := isNoetherian_of_isNoetherianRing_of_finite ℤ_[2] X
  apply finite_of_fg_of_twoPowTorsion
  intro x
  obtain ⟨v, hv⟩ := isTwoPow_of_mem_torsion x.2
  exact ⟨v, Subtype.ext (by simpa using hv)⟩

/-- A submodule of a finitely generated `ℤ_[2]`-module is finitely generated
(`ℤ_[2]` is Noetherian). -/
theorem fg_submodule [Module.Finite ℤ_[2] X] (N : Submodule ℤ_[2] X) :
    Module.Finite ℤ_[2] N := by
  have : IsNoetherian ℤ_[2] X := isNoetherian_of_isNoetherianRing_of_finite ℤ_[2] X
  infer_instance

/-- A quotient of a finitely generated `ℤ_[2]`-module is finitely generated. -/
theorem fg_quotient [Module.Finite ℤ_[2] X] (N : Submodule ℤ_[2] X) :
    Module.Finite ℤ_[2] (X ⧸ N) :=
  inferInstance

section Extensions

variable {A : Type u₂} {C : Type u₃} [AddCommGroup A] [Module ℤ_[2] A]
  [AddCommGroup C] [Module ℤ_[2] C]

/-- Finiteness is closed under extensions: if `A → B → C` is exact at `B` with `B → C`
surjective, and `A`, `C` are finite, then `B` is finite. -/
theorem finite_of_exact (f : A →ₗ[ℤ_[2]] X) (g : X →ₗ[ℤ_[2]] C)
    (hg : Function.Surjective g) (hfg : Function.Exact f g) [Finite A] [Finite C] :
    Finite X := by
  have hmem : ∀ b : X, b - Function.surjInv hg (g b) ∈ Set.range f := fun b => by
    rw [← hfg, map_sub, Function.surjInv_eq hg, sub_self]
  choose a ha using hmem
  refine Finite.of_injective (fun b => (g b, a b)) ?_
  intro b b' hbb
  simp only [Prod.mk.injEq] at hbb
  have hb := ha b
  have hb' := ha b'
  rw [hbb.1, hbb.2] at hb
  calc b = (b - Function.surjInv hg (g b')) + Function.surjInv hg (g b') := by abel
    _ = b' := by rw [← hb, hb']; abel

/-- Finiteness is closed under extensions, with exactness stated as `range f = ker g`. -/
theorem finite_of_range_eq_ker (f : A →ₗ[ℤ_[2]] X) (g : X →ₗ[ℤ_[2]] C)
    (hg : Function.Surjective g) (hfg : LinearMap.range f = LinearMap.ker g)
    [Finite A] [Finite C] : Finite X :=
  finite_of_exact f g hg (LinearMap.exact_iff.2 hfg.symm)

/-- Finite generation over `ℤ_[2]` is closed under extensions: if `range f = ker g` and
`A`, `C` are finitely generated, then so is the middle term. -/
theorem fg_of_range_eq_ker [Module.Finite ℤ_[2] A] [Module.Finite ℤ_[2] C]
    (f : A →ₗ[ℤ_[2]] X) (g : X →ₗ[ℤ_[2]] C) (hfg : LinearMap.range f = LinearMap.ker g) :
    Module.Finite ℤ_[2] X := by
  have : IsNoetherian ℤ_[2] A := isNoetherian_of_isNoetherianRing_of_finite ℤ_[2] A
  have : IsNoetherian ℤ_[2] C := isNoetherian_of_isNoetherianRing_of_finite ℤ_[2] C
  have : IsNoetherian ℤ_[2] X := isNoetherian_of_range_eq_ker f g hfg
  infer_instance

end Extensions

open scoped Pointwise

/-- Completeness of `ℤ_[2]`: a sequence with `f n - f m ∈ (2 ^ m)` for `m ≤ n` has a limit
`L` with `f n - L ∈ (2 ^ n)` for all `n`. -/
theorem exists_lim_of_two_adic_cauchy (f : ℕ → ℤ_[2])
    (hf : ∀ m n : ℕ, m ≤ n → f n - f m ∈ Ideal.span {(2 : ℤ_[2]) ^ m}) :
    ∃ L : ℤ_[2], ∀ n : ℕ, f n - L ∈ Ideal.span {(2 : ℤ_[2]) ^ n} := by
  have key : ∀ n : ℕ, ((IsLocalRing.maximalIdeal ℤ_[2]) ^ n • ⊤ : Submodule ℤ_[2] ℤ_[2]) =
      Ideal.span {(2 : ℤ_[2]) ^ n} := by
    intro n
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top]
    norm_num
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := IsLocalRing.maximalIdeal ℤ_[2]) inferInstance
    (f := f) (fun {m n} hmn => by
      rw [SModEq.sub_mem, key, ← neg_sub, Submodule.neg_mem_iff]
      exact hf m n hmn)
  exact ⟨L, fun n => by have := hL n; rwa [SModEq.sub_mem, key] at this⟩

/-- **Topological Nakayama lemma over `ℤ_[2]`, family form.** Let `X` be `2`-adically
separated (`⋂ₙ 2 ^ n X = 0`) and let `e : ι → X` be a finite family whose image generates
`X / 2X`, i.e. every `x` is `∑ i, f i • e i + 2 • y`. Then the `e i` generate `X`.

Iterating the decomposition gives `x = ∑ i, P_N i • e i + 2 ^ N • y_N` with
`P_N i = ∑_{k<N} 2 ^ k a_k i`; the `P_N i` converge in `ℤ_[2]` to `c i` with
`P_N i - c i ∈ (2 ^ N)`, so `x - ∑ i, c i • e i ∈ 2 ^ N X` for all `N`, hence vanishes. -/
theorem span_range_eq_top_of_separated {ι : Type u₂} [Fintype ι] (e : ι → X)
    (hsep : ∀ x : X, (∀ n : ℕ, ∃ y : X, x = (2 ^ n : ℤ_[2]) • y) → x = 0)
    (hS : ∀ x : X, ∃ f : ι → ℤ_[2], ∃ y : X, x = ∑ i, f i • e i + (2 : ℤ_[2]) • y) :
    Submodule.span ℤ_[2] (Set.range e) = ⊤ := by
  choose a r hr using hS
  refine eq_top_iff.2 fun x _ => ?_
  let y : ℕ → X := fun k => r^[k] x
  have hy : ∀ k, y (k + 1) = r (y k) := fun k => Function.iterate_succ_apply' r k x
  let P : ℕ → ι → ℤ_[2] := fun N i => ∑ k ∈ Finset.range N, (2 : ℤ_[2]) ^ k * a (y k) i
  have key1 : ∀ N : ℕ, x = ∑ i, P N i • e i + (2 : ℤ_[2]) ^ N • y N := by
    intro N
    induction N with
    | zero => simp [P, y]
    | succ N ih =>
      have h1 := hr (y N)
      rw [← hy N] at h1
      calc x = ∑ i, P N i • e i + (2 : ℤ_[2]) ^ N • y N := ih
        _ = ∑ i, P N i • e i + (2 : ℤ_[2]) ^ N •
            (∑ i, a (y N) i • e i + (2 : ℤ_[2]) • y (N + 1)) := by rw [← h1]
        _ = ∑ i, P (N + 1) i • e i + (2 : ℤ_[2]) ^ (N + 1) • y (N + 1) := by
          simp only [P, Finset.sum_range_succ, add_smul, Finset.sum_add_distrib, smul_add,
            Finset.smul_sum, smul_smul, pow_succ]
          abel
  have hcauchy : ∀ i, ∀ m n : ℕ, m ≤ n →
      P n i - P m i ∈ Ideal.span {(2 : ℤ_[2]) ^ m} := by
    intro i m n hmn
    simp only [P]
    rw [← Finset.sum_Ico_eq_sub _ hmn]
    refine Ideal.sum_mem _ fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton.2 (pow_dvd_pow 2 hk.1))
  choose c hc using fun i => exists_lim_of_two_adic_cauchy (fun N => P N i) (hcauchy i)
  have hzero : x - ∑ i, c i • e i = 0 := by
    apply hsep
    intro N
    have ht : ∀ i, ∃ t : ℤ_[2], P N i - c i = (2 : ℤ_[2]) ^ N * t := fun i =>
      Ideal.mem_span_singleton.1 (hc i N)
    choose t ht using ht
    refine ⟨∑ i, t i • e i + y N, ?_⟩
    calc x - ∑ i, c i • e i = ∑ i, (P N i - c i) • e i + (2 : ℤ_[2]) ^ N • y N := by
          nth_rewrite 1 [key1 N]
          simp only [sub_smul, Finset.sum_sub_distrib]
          abel
      _ = _ := by simp only [ht, mul_smul, smul_add, Finset.smul_sum]
  rw [sub_eq_zero] at hzero
  rw [hzero]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Topological Nakayama lemma over `ℤ_[2]`, family form with conclusion
`Module.Finite`. -/
theorem fg_of_separated_of_family {ι : Type u₂} [Fintype ι] (e : ι → X)
    (hsep : ∀ x : X, (∀ n : ℕ, ∃ y : X, x = (2 ^ n : ℤ_[2]) • y) → x = 0)
    (hS : ∀ x : X, ∃ f : ι → ℤ_[2], ∃ y : X, x = ∑ i, f i • e i + (2 : ℤ_[2]) • y) :
    Module.Finite ℤ_[2] X :=
  ⟨Submodule.fg_def.2 ⟨_, Set.finite_range e, span_range_eq_top_of_separated e hsep hS⟩⟩

/-- Topological Nakayama lemma over `ℤ_[2]`, finset form: if `X` is `2`-adically separated
and every `x` is `∑ s ∈ S, f s • s + 2 • y`, then `S` spans `X`. -/
theorem span_eq_top_of_separated_of_mod_two (S : Finset X)
    (hsep : ∀ x : X, (∀ n : ℕ, ∃ y : X, x = (2 ^ n : ℤ_[2]) • y) → x = 0)
    (hS : ∀ x : X, ∃ f : X → ℤ_[2], ∃ y : X, x = ∑ s ∈ S, f s • s + (2 : ℤ_[2]) • y) :
    Submodule.span ℤ_[2] (S : Set X) = ⊤ := by
  have hrange : Set.range (fun s : S => (s : X)) = (S : Set X) := by
    ext z; simp
  rw [← hrange]
  refine span_range_eq_top_of_separated (fun s : S => (s : X)) hsep fun x => ?_
  obtain ⟨f, y, hxy⟩ := hS x
  exact ⟨fun s => f s, y, by rw [hxy, ← Finset.sum_coe_sort S]⟩

/-- **Topological Nakayama lemma over `ℤ_[2]`.** A `2`-adically separated module `X` such that
`X / 2X` is generated by the image of a finset `S` is finitely generated. -/
theorem fg_of_separated_of_fg_mod_two (S : Finset X)
    (hsep : ∀ x : X, (∀ n : ℕ, ∃ y : X, x = (2 ^ n : ℤ_[2]) • y) → x = 0)
    (hS : ∀ x : X, ∃ f : X → ℤ_[2], ∃ y : X, x = ∑ s ∈ S, f s • s + (2 : ℤ_[2]) • y) :
    Module.Finite ℤ_[2] X :=
  ⟨⟨S, span_eq_top_of_separated_of_mod_two S hsep hS⟩⟩

/-- Mathlib's `IsHausdorff (2)` condition implies the explicit separation condition
`(∀ n, x ∈ 2 ^ n X) → x = 0`. -/
theorem separated_of_isHausdorff [IsHausdorff (Ideal.span {(2 : ℤ_[2])}) X] :
    ∀ x : X, (∀ n : ℕ, ∃ y : X, x = (2 ^ n : ℤ_[2]) • y) → x = 0 := by
  intro x hx
  refine IsHausdorff.haus' (I := Ideal.span {(2 : ℤ_[2])}) x fun n => ?_
  rw [SModEq.sub_mem, sub_zero, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
  obtain ⟨y, hy⟩ := hx n
  rw [hy]
  exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top

/-- Topological Nakayama lemma over `ℤ_[2]`, `IsHausdorff` form. -/
theorem fg_of_isHausdorff_of_fg_mod_two [IsHausdorff (Ideal.span {(2 : ℤ_[2])}) X]
    (S : Finset X)
    (hS : ∀ x : X, ∃ f : X → ℤ_[2], ∃ y : X, x = ∑ s ∈ S, f s • s + (2 : ℤ_[2]) • y) :
    Module.Finite ℤ_[2] X :=
  fg_of_separated_of_fg_mod_two S (separated_of_isHausdorff (X := X)) hS

/-- Topological Nakayama lemma over `ℤ_[2]`, quotient form: if `X` is `2`-adically
separated and `X / 2X` is finitely generated, then `X` is finitely generated. -/
theorem fg_of_separated_of_fg_quotient
    (hsep : ∀ x : X, (∀ n : ℕ, ∃ y : X, x = (2 ^ n : ℤ_[2]) • y) → x = 0)
    (hQ : Module.Finite ℤ_[2] (X ⧸ ((2 : ℤ_[2]) • ⊤ : Submodule ℤ_[2] X))) :
    Module.Finite ℤ_[2] X := by
  set N : Submodule ℤ_[2] X := (2 : ℤ_[2]) • ⊤
  obtain ⟨T, hT⟩ := hQ.fg_top
  let e : T → X := fun t => Function.surjInv N.mkQ_surjective (t : X ⧸ N)
  have he : ∀ t : T, N.mkQ (e t) = t := fun t => Function.surjInv_eq N.mkQ_surjective _
  refine fg_of_separated_of_family e hsep fun x => ?_
  have hx : N.mkQ x ∈ Submodule.span ℤ_[2] (T : Set (X ⧸ N)) := by
    rw [hT]; exact Submodule.mem_top
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 hx
  have hmk : N.mkQ (x - ∑ t : T, f t • e t) = 0 := by
    rw [map_sub, map_sum]
    simp only [map_smul, he]
    rw [Finset.sum_coe_sort T (fun t => f t • t), hf, sub_self]
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmk
  have hmem : x - ∑ t : T, f t • e t ∈ ((2 : ℤ_[2]) • ⊤ : Submodule ℤ_[2] X) := hmk
  rw [Submodule.mem_smul_pointwise_iff_exists] at hmem
  obtain ⟨y, -, hy⟩ := hmem
  exact ⟨fun t => f t, y, by rw [hy]; abel⟩

/-- Quotient form with the ideal `(2) • ⊤` in place of the pointwise `2 • ⊤`. -/
theorem fg_of_separated_of_fg_quotient_ideal
    (hsep : ∀ x : X, (∀ n : ℕ, ∃ y : X, x = (2 ^ n : ℤ_[2]) • y) → x = 0)
    (hQ : Module.Finite ℤ_[2]
      (X ⧸ (Ideal.span {(2 : ℤ_[2])} • ⊤ : Submodule ℤ_[2] X))) :
    Module.Finite ℤ_[2] X := by
  rw [Submodule.ideal_span_singleton_smul] at hQ
  exact fg_of_separated_of_fg_quotient hsep hQ

/-- Quotient form with finiteness of `X / 2X` as hypothesis. -/
theorem fg_of_separated_of_finite_quotient
    (hsep : ∀ x : X, (∀ n : ℕ, ∃ y : X, x = (2 ^ n : ℤ_[2]) • y) → x = 0)
    (hQ : Finite (X ⧸ ((2 : ℤ_[2]) • ⊤ : Submodule ℤ_[2] X))) :
    Module.Finite ℤ_[2] X :=
  fg_of_separated_of_fg_quotient hsep (Module.Finite.of_finite)

/-- Quotient form, `IsHausdorff` version: if `X` is `(2)`-adically Hausdorff and `X / 2X`
is finitely generated, then `X` is finitely generated. -/
theorem fg_of_isHausdorff_of_fg_quotient [IsHausdorff (Ideal.span {(2 : ℤ_[2])}) X]
    (hQ : Module.Finite ℤ_[2] (X ⧸ ((2 : ℤ_[2]) • ⊤ : Submodule ℤ_[2] X))) :
    Module.Finite ℤ_[2] X :=
  fg_of_separated_of_fg_quotient (separated_of_isHausdorff (X := X)) hQ

end FiniteGeneration

section PontryaginDual

/-!
### Pontryagin duals with values in `Λ₂ = ℚ₂ / ℤ₂`

Let `Λ₂ = ℚ₂ / ℤ₂`, where `ℤ₂ ⊆ ℚ₂` is the closed unit ball. For an abelian group `B` we put
`B^∨ = Hom(B, Λ₂)`, a `ℤ₂`-module through the codomain, and `f^∨ = (· ∘ f)` for a homomorphism
`f : A → B`.

* `Λ₂` is a divisible abelian group, hence satisfies Baer's criterion over `ℤ`, so every
  homomorphism from a subgroup into `Λ₂` extends (`exists_extension`).
* Duality is exact: injections go to surjections, surjections to injections, and an exact
  sequence `A → B → C` (in the sense `ker g = im f`) dualizes to an exact sequence
  `C^∨ → B^∨ → A^∨`. No finiteness hypothesis is needed.
* `Λ₂[2] = {0, 1/2}` has two elements, so a group of order `2` has a dual of order `2`.
* For a finite abelian group `B` killed by some `2ⁿ` (equivalently, of `2`-power order),
  `|B^∨| = |B|`.
-/

/-- The ring `ℤ₂`, realized as the closed unit ball `{x ∈ ℚ₂ : ‖x‖ ≤ 1}` of `ℚ₂`, regarded as a
`ℤ₂`-submodule of `ℚ₂`; it is exactly the image of `ℤ₂ → ℚ₂` (`intSubmodule₂_eq_range`). -/
def intSubmodule₂ : Submodule ℤ_[2] ℚ_[2] where
  carrier := {x | ‖x‖ ≤ 1}
  add_mem' {a b} ha hb := (Padic.nonarchimedean a b).trans (max_le ha hb)
  zero_mem' := by simp
  smul_mem' z x hx := by
    change ‖z • x‖ ≤ 1
    rw [Algebra.smul_def, PadicInt.algebraMap_apply, norm_mul]
    exact (mul_le_mul z.2 hx (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- `x ∈ ℤ₂ ⊆ ℚ₂` if and only if `‖x‖ ≤ 1`. -/
theorem mem_intSubmodule₂ {x : ℚ_[2]} : x ∈ intSubmodule₂ ↔ ‖x‖ ≤ 1 := Iff.rfl

/-- Every element of `ℤ₂` lies in `intSubmodule₂`. -/
theorem coe_mem_intSubmodule₂ (z : ℤ_[2]) : (z : ℚ_[2]) ∈ intSubmodule₂ := z.2

/-- `intSubmodule₂` is the image of the structure map `ℤ_[2] → ℚ_[2]`. -/
theorem intSubmodule₂_eq_range :
    intSubmodule₂ = LinearMap.range (Algebra.linearMap ℤ_[2] ℚ_[2]) := by
  ext x
  constructor
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩
  · rintro ⟨z, rfl⟩
    exact z.2

/-- The `ℤ₂`-module `Λ₂ = ℚ₂ / ℤ₂`. -/
abbrev Λ₂ : Type := ℚ_[2] ⧸ intSubmodule₂

/-- `Λ₂` is divisible: it is a quotient of the divisible group `ℚ₂`. -/
@[instance_reducible]
noncomputable def divisibleByΛ₂ : DivisibleBy Λ₂ ℤ :=
  (Submodule.mkQ_surjective intSubmodule₂).divisibleBy (Submodule.mkQ intSubmodule₂)
    fun a n => map_zsmul (Submodule.mkQ intSubmodule₂) n a

/-- Baer's criterion holds for the `ℤ`-module `Λ₂`; in particular `Λ₂` is an injective abelian
group. -/
theorem baer_Λ₂ : Module.Baer ℤ Λ₂ :=
  letI := divisibleByΛ₂
  Module.Baer.of_divisible Λ₂

/-- `Λ₂` is an injective `ℤ`-module. -/
theorem injective_Λ₂ : Module.Injective ℤ Λ₂ := baer_Λ₂.injective

/-- Extension property of `Λ₂` (additive form): if `f : M → N` is an injective homomorphism of
abelian groups, every homomorphism `g : M → Λ₂` is of the form `h ∘ f` for some `h : N → Λ₂`. -/
theorem exists_extension {M : Type u₁} {N : Type u₂} [AddCommGroup M] [AddCommGroup N]
    (f : M →+ N) (hf : Function.Injective f) (g : M →+ Λ₂) : ∃ h : N →+ Λ₂, h.comp f = g :=
  baer_Λ₂.extension_property_addMonoidHom f hf g

/-- The Pontryagin dual `B^∨ = Hom(B, Λ₂)`; it is a `ℤ₂`-module through the codomain. -/
abbrev dual (B : Type u₁) [AddCommGroup B] : Type u₁ := B →+ Λ₂

variable {A : Type u₁} {B : Type u₂} {C : Type u₃} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup C]

/-- The dual `f^∨ : B^∨ → A^∨`, `φ ↦ φ ∘ f`, of a homomorphism `f : A → B`. -/
noncomputable def dualMap (f : A →+ B) : dual B →+ dual A where
  toFun φ := φ.comp f
  map_zero' := rfl
  map_add' _ _ := rfl

/-- `f^∨(φ)(a) = φ(f(a))`. -/
@[simp]
theorem dualMap_apply (f : A →+ B) (φ : dual B) (a : A) : dualMap f φ a = φ (f a) := rfl

/-- `f^∨` is `ℤ₂`-linear: `f^∨(r • φ) = r • f^∨(φ)`. -/
theorem dualMap_smul (f : A →+ B) (r : ℤ_[2]) (φ : dual B) :
    dualMap f (r • φ) = r • dualMap f φ := rfl

/-- `id^∨ = id`. -/
theorem dualMap_id : dualMap (AddMonoidHom.id A) = AddMonoidHom.id (dual A) :=
  AddMonoidHom.ext fun _ => AddMonoidHom.ext fun _ => rfl

/-- `(g ∘ f)^∨ = f^∨ ∘ g^∨`. -/
theorem dualMap_comp (f : A →+ B) (g : B →+ C) :
    dualMap (g.comp f) = (dualMap f).comp (dualMap g) :=
  AddMonoidHom.ext fun _ => AddMonoidHom.ext fun _ => rfl

/-- If `f` is injective then `f^∨` is surjective (injectivity of `Λ₂`). -/
theorem dualMap_surjective_of_injective {f : A →+ B} (hf : Function.Injective f) :
    Function.Surjective (dualMap f) := fun φ =>
  let ⟨h, hh⟩ := exists_extension f hf φ
  ⟨h, hh⟩

/-- If `g` is surjective then `g^∨` is injective. -/
theorem dualMap_injective_of_surjective {g : B →+ C} (hg : Function.Surjective g) :
    Function.Injective (dualMap g) := by
  intro φ ψ h
  ext c
  obtain ⟨b, rfl⟩ := hg c
  exact DFunLike.congr_fun h b

/-- **Exactness of duality.** If `A →f B →g C` is exact at `B`, in the sense `ker g = im f`, then
`C^∨ →g^∨ B^∨ →f^∨ A^∨` is exact at `B^∨`, i.e. `ker f^∨ = im g^∨`. -/
theorem dual_exact {f : A →+ B} {g : B →+ C} (hfg : g.ker = f.range) :
    (dualMap f).ker = (dualMap g).range := by
  ext φ
  constructor
  · intro hφ
    rw [AddMonoidHom.mem_ker] at hφ
    have hle : g.ker ≤ φ.ker := by
      rw [hfg]
      rintro _ ⟨a, rfl⟩
      exact DFunLike.congr_fun hφ a
    let φ' : g.range →+ Λ₂ := (QuotientAddGroup.lift g.ker φ hle).comp
      (QuotientAddGroup.quotientKerEquivRange g).symm.toAddMonoidHom
    obtain ⟨ψ, hψ⟩ := exists_extension g.range.subtype Subtype.val_injective φ'
    refine ⟨ψ, ?_⟩
    ext b
    have key := DFunLike.congr_fun hψ ⟨g b, b, rfl⟩
    have hsymm : (QuotientAddGroup.quotientKerEquivRange g).symm ⟨g b, b, rfl⟩ =
        (b : B ⧸ g.ker) := by
      rw [AddEquiv.symm_apply_eq]
      rfl
    change ψ (g b) = φ b
    change ψ (g b) = QuotientAddGroup.lift g.ker φ hle
      ((QuotientAddGroup.quotientKerEquivRange g).symm ⟨g b, b, rfl⟩) at key
    rw [key, hsymm]
    rfl
  · rintro ⟨ψ, rfl⟩
    rw [AddMonoidHom.mem_ker]
    ext a
    have h : f a ∈ g.ker := hfg ▸ ⟨a, rfl⟩
    rw [AddMonoidHom.mem_ker] at h
    change ψ (g (f a)) = 0
    rw [h, map_zero]

/-- Exactness of duality, stated with `Function.Exact`: if `A →f B →g C` is exact then so is
`C^∨ →g^∨ B^∨ →f^∨ A^∨`. -/
theorem dual_exact' {f : A →+ B} {g : B →+ C} (h : Function.Exact f g) :
    Function.Exact (dualMap g) (dualMap f) := by
  rw [AddMonoidHom.exact_iff] at h ⊢
  exact dual_exact h

/-- For a short exact sequence `0 → A → B → C → 0`, `|B^∨| = |C^∨| · |A^∨|` (as natural-number
cardinalities). -/
theorem natCard_dual_eq_mul {f : A →+ B} {g : B →+ C} (hf : Function.Injective f)
    (hg : Function.Surjective g) (hfg : g.ker = f.range) :
    Nat.card (dual B) = Nat.card (dual C) * Nat.card (dual A) := by
  have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (dualMap f).ker
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective _
      (dualMap_surjective_of_injective hf)).toEquiv, dual_exact hfg,
    ← Nat.card_congr ((dualMap g).ofInjective (dualMap_injective_of_surjective hg)).toEquiv]
    at h1
  rw [h1, mul_comm]

/-- An isomorphism `e : A ≅ B` induces an isomorphism of duals `A^∨ ≅ B^∨`, `φ ↦ φ ∘ e⁻¹`. -/
noncomputable def dualCongr (e : A ≃+ B) : dual A ≃+ dual B where
  toFun := dualMap e.symm.toAddMonoidHom
  invFun := dualMap e.toAddMonoidHom
  left_inv φ := AddMonoidHom.ext fun a => by simp
  right_inv φ := AddMonoidHom.ext fun b => by simp
  map_add' := map_add _

/-- `‖1/2‖ = 2` in `ℚ₂`. -/
theorem norm_two_inv : ‖(2⁻¹ : ℚ_[2])‖ = 2 := by
  have h := Padic.norm_p (p := 2)
  rw [norm_inv]
  push_cast at h
  rw [h]
  norm_num

/-- The class `[1/2] ∈ Λ₂`. -/
noncomputable def half₂ : Λ₂ := Submodule.Quotient.mk (2⁻¹ : ℚ_[2])

/-- `[1/2] ≠ 0` in `Λ₂`, since `1/2 ∉ ℤ₂`. -/
theorem half₂_ne_zero : half₂ ≠ 0 := by
  intro h
  rw [half₂, Submodule.Quotient.mk_eq_zero, mem_intSubmodule₂, norm_two_inv] at h
  norm_num at h

/-- The `2`-torsion of `Λ₂`: `2x = 0` if and only if `x = 0` or `x = [1/2]`. -/
theorem two_nsmul_eq_zero_iff (x : Λ₂) : 2 • x = 0 ↔ x = 0 ∨ x = half₂ := by
  obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective intSubmodule₂ x
  constructor
  · intro h
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, mem_intSubmodule₂] at h
    obtain ⟨n, hn, hz⟩ := PadicInt.exists_mem_range (⟨2 • q, h⟩ : ℤ_[2])
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hz
    obtain ⟨w, hw⟩ := hz
    have hw' := congrArg (fun t : ℤ_[2] => (t : ℚ_[2])) hw
    simp only [PadicInt.coe_natCast, PadicInt.coe_mul] at hw'
    have hq : q = (n : ℚ_[2]) * 2⁻¹ + (w : ℚ_[2]) := by
      change 2 • q - (n : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) * w at hw'
      rw [two_nsmul] at hw'
      push_cast at hw'
      linear_combination (1 / 2 : ℚ_[2]) * hw'
    interval_cases n
    · left
      rw [Submodule.Quotient.mk_eq_zero, mem_intSubmodule₂, hq]
      simpa using w.2
    · right
      rw [half₂, Submodule.Quotient.eq, mem_intSubmodule₂, hq]
      simpa using w.2
  · rintro (h | h)
    · rw [h, smul_zero]
    · rw [h, half₂, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
        mem_intSubmodule₂, two_nsmul]
      norm_num

/-- `Λ₂[2] = {0, [1/2]}` has exactly two elements. -/
theorem natCard_twoTorsion : Nat.card {a : Λ₂ // 2 • a = 0} = 2 := by
  have h2 := Set.ncard_pair half₂_ne_zero.symm
  rw [← Nat.card_coe_set_eq] at h2
  refine (Nat.card_congr ?_).trans h2
  exact Equiv.subtypeEquivRight fun a => by
    rw [two_nsmul_eq_zero_iff]
    simp

/-- `(ℤ/2)^∨ ≅ Λ₂[2]`, `φ ↦ φ(1)`. -/
noncomputable def dualZModTwoEquiv : dual (ZMod 2) ≃ {a : Λ₂ // 2 • a = 0} :=
  (ZMod.lift 2).symm.trans <| Equiv.subtypeEquiv (zmultiplesHom Λ₂).symm fun f => by
    change f ((2 : ℕ) : ℤ) = 0 ↔ 2 • f 1 = 0
    rw [← map_nsmul, nsmul_one]

/-- A group of order `2` has a dual of order `2`. -/
theorem natCard_dual_of_natCard_eq_two {C : Type u₁} [AddCommGroup C] (hC : Nat.card C = 2) :
    Nat.card (dual C) = 2 := by
  have hcyc : IsAddCyclic C := isAddCyclic_of_prime_card hC
  let e : ZMod 2 ≃+ C :=
    (ZMod.ringEquivCongr hC.symm).toAddEquiv.trans (zmodAddCyclicAddEquiv hcyc)
  rw [← Nat.card_congr (dualCongr e).toEquiv, Nat.card_congr dualZModTwoEquiv,
    natCard_twoTorsion]

/-- Auxiliary induction on the order: a finite abelian group `B` of order `m` killed by `2ⁿ`
satisfies `|B^∨| = |B|`. -/
theorem natCard_dual_aux (n : ℕ) : ∀ (m : ℕ) (B : Type u₁) [AddCommGroup B] [Finite B],
    Nat.card B = m → (∀ x : B, 2 ^ n • x = 0) → Nat.card (dual B) = Nat.card B := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro B _ _ hm hB
  by_cases h1 : Nat.card B = 1
  · have : Subsingleton B := (Nat.card_eq_one_iff_unique.mp h1).1
    rw [h1]
    exact Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun φ ψ => AddMonoidHom.ext fun b => by rw [Subsingleton.elim b 0, map_zero, map_zero]⟩,
        ⟨0⟩⟩
  · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h1
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' p hpd
    have hp2 : p = 2 := by
      have hdvd : p ∣ 2 ^ n := hx ▸ addOrderOf_dvd_of_nsmul_eq_zero (hB x)
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd)
    subst hp2
    have hH : Nat.card (AddSubgroup.zmultiples x) = 2 := by rw [Nat.card_zmultiples, hx]
    have hcard := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
      (AddSubgroup.zmultiples x)
    rw [hH] at hcard
    have hQpos : 0 < Nat.card (B ⧸ AddSubgroup.zmultiples x) := Nat.card_pos
    have hQ := ih (Nat.card (B ⧸ AddSubgroup.zmultiples x)) (by omega)
      (B ⧸ AddSubgroup.zmultiples x) rfl (fun q => QuotientAddGroup.induction_on q fun b => by
        rw [← QuotientAddGroup.mk_nsmul, hB b, QuotientAddGroup.mk_zero])
    have hseq := natCard_dual_eq_mul (f := (AddSubgroup.zmultiples x).subtype)
      (g := QuotientAddGroup.mk' (AddSubgroup.zmultiples x)) Subtype.val_injective
      (QuotientAddGroup.mk'_surjective _)
      (by rw [QuotientAddGroup.ker_mk', AddSubgroup.range_subtype])
    rw [hseq, hQ, natCard_dual_of_natCard_eq_two hH, hcard]

/-- **Order of the dual.** A finite abelian group `B` killed by `2ⁿ` satisfies `|B^∨| = |B|`. -/
theorem natCard_dual_of_two_pow_nsmul_eq_zero {B : Type u₁} [AddCommGroup B] [Finite B] (n : ℕ)
    (hB : ∀ x : B, 2 ^ n • x = 0) : Nat.card (dual B) = Nat.card B :=
  natCard_dual_aux n _ B rfl hB

/-- A finite abelian group killed by `2ⁿ` has order a power of `2`. -/
theorem exists_natCard_eq_two_pow {B : Type u₁} [AddCommGroup B] [Finite B] (n : ℕ)
    (hB : ∀ x : B, 2 ^ n • x = 0) : ∃ k : ℕ, Nat.card B = 2 ^ k := by
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne'
    fun {p} hp hpd => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' p hpd
  have hdvd : p ∣ 2 ^ n := hx ▸ addOrderOf_dvd_of_nsmul_eq_zero (hB x)
  exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd)

/-- **Order of the dual.** A group of order `2ᵏ` satisfies `|B^∨| = |B|`. -/
theorem natCard_dual {B : Type u₁} [AddCommGroup B] {k : ℕ} (hB : Nat.card B = 2 ^ k) :
    Nat.card (dual B) = Nat.card B := by
  have : Finite B := Nat.finite_of_card_ne_zero (by rw [hB]; positivity)
  exact natCard_dual_of_two_pow_nsmul_eq_zero k fun x => hB ▸ card_nsmul_eq_zero'

/-- The dual of a group of order `2ᵏ` is finite. -/
theorem finite_dual {B : Type u₁} [AddCommGroup B] {k : ℕ} (hB : Nat.card B = 2 ^ k) :
    Finite (dual B) :=
  Nat.finite_of_card_ne_zero (by rw [natCard_dual hB, hB]; positivity)

/-- The dual of a finite group killed by `2ⁿ` is finite. -/
theorem finite_dual_of_two_pow_nsmul_eq_zero {B : Type u₁} [AddCommGroup B] [Finite B] (n : ℕ)
    (hB : ∀ x : B, 2 ^ n • x = 0) : Finite (dual B) :=
  Nat.finite_of_card_ne_zero (by
    rw [natCard_dual_of_two_pow_nsmul_eq_zero n hB]
    exact Nat.card_pos.ne')

end PontryaginDual

end ZInQ.Contrib.GaloisPT
