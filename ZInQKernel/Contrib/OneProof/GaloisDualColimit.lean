import ZInQKernel.Contrib.OneProof.GaloisSelmerLevels
import ZInQKernel.Contrib.OneProof.GaloisTorsionH1

/-! # Limits of duals of a direct system with a finite colimit

Let `B n` be finite abelian groups killed by `2^{k n}`, with homomorphisms
`s n : B n → B (n+1)`. The duals `(B n)^∨ = Hom(B n, Λ₂)`, `Λ₂ = ℚ₂/ℤ₂`, with the dual
transitions `(s n)^∨` form an inverse system of finite groups of `2`-power exponent
(`dualSys`).

Suppose `T` is a finite abelian group with maps `φ n : B n → T`, `φ (n+1) ∘ s n = φ n`, such that
(a) every `c : T` is some `φ n x`, and (b) `φ n x = 0` implies that some iterate
`s^{(j)} x = s (n+j-1) (⋯ (s n x))` vanishes. Then `T` is the colimit `colim B n`, and

`lim (B n)^∨ ≅ (colim B n)^∨ ≅ T^∨`

(`dualSysEquiv`): `ψ ∈ T^∨` goes to the family `(ψ ∘ φ n)_n`. Injectivity is (a). For
surjectivity, the images `φ n (B n)` form an increasing chain exhausting the finite group `T`,
so `φ N` is onto for some `N`; a compatible family `(χ n)` vanishes on `ker φ N` by (b) (`χ N x
= χ (N+j) (s^{(j)} x)`), so `χ N = ψ ∘ φ N` for a unique `ψ`, and the same argument at the levels
`N + j` and the compatibility of the iterates give `χ n = ψ ∘ φ n` for every `n`.

Since `T` is a quotient of `B N`, it is killed by `2^{k N}`, and `#T^∨ = #T` because `Λ₂`
contains all `2`-power roots (`natCard_dual_of_two_pow_nsmul_eq_zero`). Hence the limit is finite
of order `#T` and its `ℤ_[2]`-length is `log₂ #T` (`dualSys_finite_card`, `dualSys_flen`).

The specialization to the Selmer system `n ↦ (Sel_n)^∨` (`GSTower.sysSd`) is
`GSTower.sysSd_finite_flen`.
-/

open ZInQ.Contrib.TopDegreeDescent

noncomputable section

namespace ZInQ.Contrib.GaloisPT

section DualColimit

variable {B : ℕ → Type} [∀ n, AddCommGroup (B n)] (s : ∀ n, B n →+ B (n + 1))

/-- The iterate `s^{(j)} : B n → B (n + j)`, `s^{(0)} = id`, `s^{(j+1)} = s (n + j) ∘ s^{(j)}`. -/
def sIter (n : ℕ) : ∀ j : ℕ, B n →+ B (n + j)
  | 0 => AddMonoidHom.id (B n)
  | j + 1 => (s (n + j)).comp (sIter n j)

lemma sIter_zero (n : ℕ) (x : B n) : sIter s n 0 x = x := rfl

lemma sIter_succ (n j : ℕ) (x : B n) : sIter s n (j + 1) x = s (n + j) (sIter s n j x) := rfl

/-- The inverse system of duals `n ↦ (B n)^∨ = Hom(B n, Λ₂)` with transitions `(s n)^∨`, for
finite `B n` killed by `2^{k n}`. -/
def dualSys (k : ℕ → ℕ) (hk : ∀ n (x : B n), (2 ^ k n : ℕ) • x = 0)
    (hfin : ∀ n, Finite (B n)) : FinSys where
  X n := dual (B n)
  t n := dualMap (s n)
  k := k
  hk n := dual_kill (hk n)
  fin n := by
    have := hfin n
    exact finite_dual_of_kill (hk n)

variable (k : ℕ → ℕ) (hk : ∀ n (x : B n), (2 ^ k n : ℕ) • x = 0) (hfin : ∀ n, Finite (B n))

/-- The `n`-th component `χ n ∈ (B n)^∨` of an element of `lim (B n)^∨`. -/
def dualComp (χ : (dualSys s k hk hfin).L) (n : ℕ) : dual (B n) := χ.1 n

/-- A compatible family of characters is compatible with the iterates:
`χ (n + j) (s^{(j)} x) = χ n x`. -/
lemma dualSys_compat_iter (χ : (dualSys s k hk hfin).L) (n : ℕ) :
    ∀ (j : ℕ) (x : B n),
      dualComp s k hk hfin χ (n + j) (sIter s n j x) = dualComp s k hk hfin χ n x
  | 0, _ => rfl
  | j + 1, x => by
    have h : dualMap (s (n + j)) (dualComp s k hk hfin χ (n + j + 1)) =
        dualComp s k hk hfin χ (n + j) := invLim_compat χ (n + j)
    calc dualComp s k hk hfin χ (n + (j + 1)) (sIter s n (j + 1) x)
        = dualMap (s (n + j)) (dualComp s k hk hfin χ (n + j + 1)) (sIter s n j x) := rfl
      _ = dualComp s k hk hfin χ (n + j) (sIter s n j x) := by rw [h]
      _ = dualComp s k hk hfin χ n x := dualSys_compat_iter χ n j x

variable {T : Type} [AddCommGroup T] (φ : ∀ n, B n →+ T)
  (hφ : ∀ n x, φ (n + 1) (s n x) = φ n x)

include hφ in
/-- `φ (n + j) ∘ s^{(j)} = φ n`. -/
lemma phi_sIter (n : ℕ) : ∀ (j : ℕ) (x : B n), φ (n + j) (sIter s n j x) = φ n x
  | 0, _ => rfl
  | j + 1, x => by
    exact (hφ (n + j) (sIter s n j x)).trans (phi_sIter n j x)

include hφ in
/-- The images `φ n (B n) ⊆ T` increase with `n`. -/
lemma phi_range_mono {n m : ℕ} (h : n ≤ m) (x : B n) : ∃ y : B m, φ m y = φ n x := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨sIter s n j x, phi_sIter s φ hφ n j x⟩

include hφ in
/-- For finite `T` exhausted by the images of the `φ n`, some `φ N` is onto. -/
lemma exists_phi_surjective [Finite T] (hsurj : ∀ c : T, ∃ n, ∃ x : B n, φ n x = c) :
    ∃ N, Function.Surjective (φ N) := by
  classical
  have := Fintype.ofFinite T
  choose lev pre hpre using hsurj
  refine ⟨Finset.univ.sup lev, fun c => ?_⟩
  obtain ⟨y, hy⟩ := phi_range_mono s φ hφ (Finset.le_sup (Finset.mem_univ c)) (pre c)
  exact ⟨y, hy.trans (hpre c)⟩

/-- The map `T^∨ → lim (B n)^∨`, `ψ ↦ (ψ ∘ φ n)_n`. -/
def dualColimMap : dual T →+ (dualSys s k hk hfin).L where
  toFun ψ := ⟨fun n => ψ.comp (φ n), fun n => AddMonoidHom.ext fun x => by
    change ψ (φ (n + 1) (s n x)) = ψ (φ n x)
    rw [hφ]⟩
  map_zero' := rfl
  map_add' _ _ := rfl

lemma dualColimMap_apply (ψ : dual T) (n : ℕ) (x : B n) :
    dualComp s k hk hfin (dualColimMap s k hk hfin φ hφ ψ) n x =
      ψ (φ n x) := rfl

include hφ in
/-- Injectivity of `T^∨ → lim (B n)^∨`: a character vanishing on every image `φ n (B n)` is
zero, since these images exhaust `T`. -/
lemma dualColimMap_injective (hsurj : ∀ c : T, ∃ n, ∃ x : B n, φ n x = c) :
    Function.Injective (dualColimMap s k hk hfin φ hφ) := by
  rw [injective_iff_map_eq_zero]
  intro ψ hψ
  ext c
  obtain ⟨n, x, rfl⟩ := hsurj c
  have h := congrArg (fun z : (dualSys s k hk hfin).L => dualComp s k hk hfin z n x) hψ
  exact h

/-- A compatible family of characters vanishes on `ker φ n`, by hypothesis (b). -/
lemma dualSys_vanish_ker
    (hker : ∀ n (x : B n), φ n x = 0 → ∃ j, sIter s n j x = 0)
    (χ : (dualSys s k hk hfin).L) (n : ℕ) (x : B n) (hx : φ n x = 0) :
    dualComp s k hk hfin χ n x = 0 := by
  obtain ⟨j, hj⟩ := hker n x hx
  rw [← dualSys_compat_iter s k hk hfin χ n j x, hj, map_zero]

include hφ in
/-- Surjectivity of `T^∨ → lim (B n)^∨`. -/
lemma dualColimMap_surjective [Finite T] (hsurj : ∀ c : T, ∃ n, ∃ x : B n, φ n x = c)
    (hker : ∀ n (x : B n), φ n x = 0 → ∃ j, sIter s n j x = 0) :
    Function.Surjective (dualColimMap s k hk hfin φ hφ) := by
  intro χ
  obtain ⟨N, hN⟩ := exists_phi_surjective s φ hφ hsurj
  let χN : B N →+ Λ₂ := dualComp s k hk hfin χ N
  have hle : (φ N).ker ≤ χN.ker := fun x hx =>
    dualSys_vanish_ker s k hk hfin φ hker χ N x hx
  let ψ : dual T := (AddMonoidHom.liftOfSurjective (φ N) hN) ⟨χN, hle⟩
  have hψN : ∀ x : B N, ψ (φ N x) = χN x := fun x =>
    AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨χN, hle⟩ x
  -- the levels `N + j`
  have hhigh : ∀ (j : ℕ) (y : B (N + j)),
      ψ (φ (N + j) y) = dualComp s k hk hfin χ (N + j) y := by
    intro j y
    obtain ⟨x, hx⟩ := hN (φ (N + j) y)
    have h0 : φ (N + j) (y - sIter s N j x) = 0 := by
      rw [map_sub, phi_sIter s φ hφ N j x, hx, sub_self]
    have h1 := dualSys_vanish_ker s k hk hfin φ hker χ (N + j) _ h0
    rw [map_sub, sub_eq_zero, dualSys_compat_iter s k hk hfin χ N j x] at h1
    rw [h1, ← hx, hψN]
  refine ⟨ψ, ?_⟩
  apply Subtype.ext
  funext n
  apply AddMonoidHom.ext
  intro y
  change ψ (φ n y) = dualComp s k hk hfin χ n y
  have e1 := phi_sIter s φ hφ n N y
  have e2 := dualSys_compat_iter s k hk hfin χ n N y
  obtain ⟨j, hj⟩ : ∃ j, n + N = N + j := ⟨n, Nat.add_comm n N⟩
  have key : ∀ (M : ℕ) (hM : M = N + j) (z : B M),
      ψ (φ M z) = dualComp s k hk hfin χ M z := by
    intro M hM z
    subst hM
    exact hhigh j z
  rw [← e1, ← e2]
  exact key (n + N) hj _

/-- **Duality of limit and colimit.** `T^∨ ≅ lim (B n)^∨`, `ψ ↦ (ψ ∘ φ n)_n`, for a finite
group `T` which is the colimit of the `B n` along the `φ n` (hypotheses (a) and (b)). -/
def dualSysEquiv [Finite T] (hsurj : ∀ c : T, ∃ n, ∃ x : B n, φ n x = c)
    (hker : ∀ n (x : B n), φ n x = 0 → ∃ j, sIter s n j x = 0) :
    dual T ≃+ (dualSys s k hk hfin).L :=
  AddEquiv.ofBijective (dualColimMap s k hk hfin φ hφ)
    ⟨dualColimMap_injective s k hk hfin φ hφ hsurj,
      dualColimMap_surjective s k hk hfin φ hφ hsurj hker⟩

include hφ hk in
/-- `T` is killed by a power of `2`: it is a quotient of some `B N`. -/
lemma exists_two_pow_kill [Finite T] (hsurj : ∀ c : T, ∃ n, ∃ x : B n, φ n x = c) :
    ∃ e : ℕ, ∀ c : T, (2 ^ e : ℕ) • c = 0 := by
  obtain ⟨N, hN⟩ := exists_phi_surjective s φ hφ hsurj
  refine ⟨k N, fun c => ?_⟩
  obtain ⟨x, rfl⟩ := hN c
  rw [← map_nsmul, hk N x, map_zero]

include hφ in
/-- **The limit of the dual system.** `lim (B n)^∨` is finite of order `#T`. -/
theorem dualSys_finite_card [Finite T] (hsurj : ∀ c : T, ∃ n, ∃ x : B n, φ n x = c)
    (hker : ∀ n (x : B n), φ n x = 0 → ∃ j, sIter s n j x = 0) :
    Finite (dualSys s k hk hfin).L ∧ Nat.card (dualSys s k hk hfin).L = Nat.card T := by
  obtain ⟨e, he⟩ := exists_two_pow_kill s k hk φ hφ hsurj
  have hfd : Finite (dual T) := finite_dual_of_kill he
  have eqv := dualSysEquiv s k hk hfin φ hφ hsurj hker
  refine ⟨Finite.of_equiv _ eqv.toEquiv, ?_⟩
  rw [← Nat.card_congr eqv.toEquiv]
  exact natCard_dual_of_two_pow_nsmul_eq_zero e he

include hφ in
/-- **Length of the limit of the dual system.** `flen (lim (B n)^∨) = log₂ #T`. -/
theorem dualSys_flen [Finite T] (hsurj : ∀ c : T, ∃ n, ∃ x : B n, φ n x = c)
    (hker : ∀ n (x : B n), φ n x = 0 → ∃ j, sIter s n j x = 0) :
    Finite (dualSys s k hk hfin).L ∧
      flen (dualSys s k hk hfin).L = Nat.log 2 (Nat.card T) := by
  obtain ⟨hf, hc⟩ := dualSys_finite_card s k hk hfin φ hφ hsurj hker
  refine ⟨hf, ?_⟩
  rw [flen_eq_log, hc]

end DualColimit

namespace GSTower

open ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre

variable {D : GSData} (T : GSTower D) (h1 : D.FiniteCohGS)
  (μfin : ∀ k : ℕ, Finite {x : D.μ.obj.V // (2 ^ k : ℕ) • x = 0}) (LC : T.LocalConds)

/-- The Selmer dual system `n ↦ (Sel_n)^∨` is the dual system of `n ↦ Sel_n` along `selMap`. -/
lemma sysSd_eq_dualSys :
    T.sysSd h1 μfin LC = dualSys (selMap LC) T.k
      (fun n y => Subtype.ext (T.ext_kill_AD n 1 y.1))
      (fun n => by
        have := h1 _ (T.AD_isFinTwo μfin n) 1
        infer_instance) := rfl

/-- **The Selmer dual system.** If a finite group `T'` with maps `φ n : Sel_n → T'`,
`φ (n+1) ∘ selMap n = φ n`, is the colimit of the Selmer groups (every element is some `φ n x`,
and `φ n x = 0` forces an iterate of the transitions to kill `x`), then `lim (Sel_n)^∨ ≅ T'^∨` is
finite and its `ℤ_[2]`-length is `log₂ #T'`. -/
theorem sysSd_finite_flen {T' : Type} [AddCommGroup T'] [Finite T']
    (φ : ∀ n, Sel LC n →+ T') (hφ : ∀ n x, φ (n + 1) (selMap LC n x) = φ n x)
    (hsurj : ∀ c : T', ∃ n, ∃ x : Sel LC n, φ n x = c)
    (hker : ∀ n (x : Sel LC n), φ n x = 0 → ∃ j, sIter (selMap LC) n j x = 0) :
    Finite (T.sysSd h1 μfin LC).L ∧ flen (T.sysSd h1 μfin LC).L = Nat.log 2 (Nat.card T') := by
  rw [sysSd_eq_dualSys T h1 μfin LC]
  exact dualSys_flen (selMap LC) T.k _ _ φ hφ hsurj hker

end GSTower

end ZInQ.Contrib.GaloisPT
