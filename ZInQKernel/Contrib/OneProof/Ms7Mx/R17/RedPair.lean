import ZInQKernel.Contrib.RC53Assist.IntegralDuality.ReductionDetection

/-!
# Reduction of a perfect pairing of free `ℤ₂`-modules modulo two

A reduction of a `ℤ₂`-module `M` to a `ℤ/2`-module `A` is an additive surjection `π : M → A`,
semilinear along `ℤ₂ → ℤ/2`, whose kernel is `2M`. For finite free modules a basis reduces to a
basis, and a perfect pairing `β : M × M' → T` into a module of rank one reduces to a perfect
pairing `β̄ : A × A' → T̄` with `β̄(π m, π' m') = π_T(β(m, m'))`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R17.RedPair

/-- `π : M → A` is a reduction modulo two. -/
structure IsRed {M A : Type*} [AddCommGroup M] [Module ℤ_[2] M] [AddCommGroup A]
    [Module (ZMod 2) A] (π : M →+ A) : Prop where
  surj : Function.Surjective π
  smul : ∀ (r : ℤ_[2]) (m : M), π (r • m) = PadicInt.toZMod r • π m
  ker : ∀ m, π m = 0 → ∃ w, m = (2 : ℤ_[2]) • w

variable {M A : Type*} [AddCommGroup M] [Module ℤ_[2] M] [AddCommGroup A] [Module (ZMod 2) A]

theorem toZMod_two : PadicInt.toZMod (2 : ℤ_[2]) = 0 := by
  rw [map_ofNat]; rfl

theorem IsRed.two_smul {π : M →+ A} (h : IsRed π) (w : M) : π ((2 : ℤ_[2]) • w) = 0 := by
  rw [h.smul, toZMod_two, zero_smul]

theorem IsRed.eq_iff {π : M →+ A} (h : IsRed π) (m₁ m₂ : M) :
    π m₁ = π m₂ ↔ ∃ w, m₁ = m₂ + (2 : ℤ_[2]) • w := by
  constructor
  · intro e
    obtain ⟨w, hw⟩ := h.ker (m₁ - m₂) (by rw [map_sub, e, sub_self])
    exact ⟨w, by rw [← hw]; abel⟩
  · rintro ⟨w, rfl⟩
    rw [map_add, h.two_smul, add_zero]

/-- `π` as a semilinear map. -/
def IsRed.toSemilinear {π : M →+ A} (h : IsRed π) : M →ₛₗ[PadicInt.toZMod (p := 2)] A where
  toFun := π
  map_add' := map_add π
  map_smul' r m := h.smul r m

/-- **A basis reduces to a basis.** -/
theorem IsRed.linearIndependent {π : M →+ A} (h : IsRed π) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℤ_[2] M) : LinearIndependent (ZMod 2) (fun i => π (b i)) := by
  rw [Fintype.linearIndependent_iff]
  intro x hx i
  have hs : ∀ j, ∃ c : ℤ_[2], PadicInt.toZMod c = x j :=
    fun j => ZInQ.Contrib.RC53Assist.IntegralDuality.toZMod_two_surjective (x j)
  choose c hc using hs
  have h0 : π (∑ j, c j • b j) = 0 := by
    rw [map_sum]
    simp only [h.smul, hc]
    exact hx
  obtain ⟨w, hw⟩ := h.ker _ h0
  have hci : c i = 2 * b.repr w i := by
    have := congrArg (fun v => b.repr v i) hw
    simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul,
      Finset.sum_apply'] at this
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)] at this
    simpa using this
  rw [← hc i, hci, map_mul, toZMod_two, zero_mul]

theorem IsRed.span {π : M →+ A} (h : IsRed π) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℤ_[2] M) : ⊤ ≤ Submodule.span (ZMod 2) (Set.range fun i => π (b i)) := by
  intro a _
  obtain ⟨m, rfl⟩ := h.surj a
  rw [← b.sum_repr m, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [h.smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The reduced basis. -/
def IsRed.basis {π : M →+ A} (h : IsRed π) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℤ_[2] M) : Module.Basis ι (ZMod 2) A :=
  Module.Basis.mk (h.linearIndependent b) (h.span b)

theorem IsRed.finrank_eq {π : M →+ A} (h : IsRed π) [Module.Free ℤ_[2] M]
    [Module.Finite ℤ_[2] M] : Module.finrank (ZMod 2) A = Module.finrank ℤ_[2] M := by
  let b := Module.Free.chooseBasis ℤ_[2] M
  rw [Module.finrank_eq_card_basis (h.basis b), Module.finrank_eq_card_basis b]

theorem IsRed.finite {π : M →+ A} (h : IsRed π) [Module.Free ℤ_[2] M]
    [Module.Finite ℤ_[2] M] : Module.Finite (ZMod 2) A :=
  Module.Finite.of_basis (h.basis (Module.Free.chooseBasis ℤ_[2] M))

section Pair

variable {M' T A' TT : Type*} [AddCommGroup M'] [Module ℤ_[2] M'] [AddCommGroup T] [Module ℤ_[2] T]
  [AddCommGroup A'] [Module (ZMod 2) A'] [AddCommGroup TT] [Module (ZMod 2) TT]
  {π : M →+ A} {π' : M' →+ A'} {πT : T →+ TT}
  (h : IsRed π) (h' : IsRed π') (hT : IsRed πT) (β : M →ₗ[ℤ_[2]] M' →ₗ[ℤ_[2]] T)

include h h' hT in
theorem pair_wd (m₁ m₂ : M) (m₁' m₂' : M') (e : π m₁ = π m₂) (e' : π' m₁' = π' m₂') :
    πT (β m₁ m₁') = πT (β m₂ m₂') := by
  obtain ⟨w, rfl⟩ := (h.eq_iff _ _).mp e
  obtain ⟨w', rfl⟩ := (h'.eq_iff _ _).mp e'
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hT.two_smul,
    add_zero]

/-- **The reduced pairing** `β̄(π m, π' m') = π_T(β(m, m'))`. -/
def redPair : A →ₗ[ZMod 2] A' →ₗ[ZMod 2] TT :=
  LinearMap.mk₂ (ZMod 2)
    (fun a a' => πT (β (Function.surjInv h.surj a) (Function.surjInv h'.surj a')))
    (fun a₁ a₂ a' => by
      rw [← map_add πT, ← LinearMap.add_apply, ← map_add β]
      refine pair_wd h h' hT β _ _ _ _ ?_ rfl
      rw [map_add, Function.surjInv_eq h.surj, Function.surjInv_eq h.surj,
        Function.surjInv_eq h.surj])
    (fun c a a' => by
      obtain ⟨r, rfl⟩ := ZInQ.Contrib.RC53Assist.IntegralDuality.toZMod_two_surjective c
      rw [← hT.smul, ← LinearMap.smul_apply, ← map_smul β]
      refine pair_wd h h' hT β _ _ _ _ ?_ rfl
      rw [h.smul, Function.surjInv_eq h.surj, Function.surjInv_eq h.surj])
    (fun a a₁' a₂' => by
      rw [← map_add πT, ← map_add (β _)]
      refine pair_wd h h' hT β _ _ _ _ rfl ?_
      rw [map_add, Function.surjInv_eq h'.surj, Function.surjInv_eq h'.surj,
        Function.surjInv_eq h'.surj])
    (fun c a a' => by
      obtain ⟨r, rfl⟩ := ZInQ.Contrib.RC53Assist.IntegralDuality.toZMod_two_surjective c
      rw [← hT.smul, ← map_smul (β _)]
      refine pair_wd h h' hT β _ _ _ _ rfl ?_
      rw [h'.smul, Function.surjInv_eq h'.surj, Function.surjInv_eq h'.surj])

theorem redPair_apply (m : M) (m' : M') : redPair h h' hT β (π m) (π' m') = πT (β m m') :=
  pair_wd h h' hT β _ _ _ _ (Function.surjInv_eq h.surj _) (Function.surjInv_eq h'.surj _)

theorem redPair_injective [Module.Free ℤ_[2] M'] [Module.Finite ℤ_[2] M'] [Module.Free ℤ_[2] T]
    (hb : Function.Bijective β) : Function.Injective (redPair h h' hT β) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  obtain ⟨m, rfl⟩ := h.surj a
  have hw : ∀ m' : M', ∃ w, β m m' = (2 : ℤ_[2]) • w := fun m' =>
    hT.ker _ (by rw [← redPair_apply h h' hT β, ha, LinearMap.zero_apply])
  let b := Module.Free.chooseBasis ℤ_[2] M'
  choose w hw' using fun j => hw (b j)
  let t : M' →ₗ[ℤ_[2]] T := b.constr ℤ_[2] w
  have ht : β m = (2 : ℤ_[2]) • t := by
    refine b.ext fun j => ?_
    rw [LinearMap.smul_apply, b.constr_basis, hw']
  obtain ⟨m₀, hm₀⟩ := hb.2 t
  have : β m = β ((2 : ℤ_[2]) • m₀) := by rw [ht, map_smul, hm₀]
  rw [hb.1 this, h.two_smul]

theorem redPair_bijective [Module.Free ℤ_[2] M] [Module.Finite ℤ_[2] M]
    [Module.Free ℤ_[2] M'] [Module.Finite ℤ_[2] M'] [Module.Free ℤ_[2] T] [Module.Finite ℤ_[2] T]
    (hb : Function.Bijective β) : Function.Bijective (redPair h h' hT β) := by
  have := h.finite
  have := h'.finite
  have := hT.finite
  have hdim : Module.finrank (ZMod 2) A = Module.finrank (ZMod 2) (A' →ₗ[ZMod 2] TT) := by
    rw [Module.finrank_linearMap, h.finrank_eq, h'.finrank_eq, hT.finrank_eq,
      (LinearEquiv.ofBijective β hb).finrank_eq, Module.finrank_linearMap]
  have hinj := redPair_injective h h' hT β hb
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

theorem redPair_flip : (redPair h h' hT β).flip = redPair h' h hT β.flip := by
  refine LinearMap.ext fun a' => LinearMap.ext fun a => ?_
  obtain ⟨m, rfl⟩ := h.surj a
  obtain ⟨m', rfl⟩ := h'.surj a'
  rw [LinearMap.flip_apply, redPair_apply, redPair_apply, LinearMap.flip_apply]

end Pair

end ZInQ.Contrib.OneProof.Ms7Mx.R17.RedPair
