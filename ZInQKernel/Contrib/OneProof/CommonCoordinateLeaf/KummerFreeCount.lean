import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.KummerFreeCore
import ZInQKernel.Contrib.RC53Assist.ResidualBounds.StageBounds

/-!
# The residual Kummer count from the local count

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-local-kummer` (tex 3413–3468) and the residual
local count of Lemma `ex:limits-residual-bound` (tex 4551–4556: "the derived condition has residual
dimensions `(2, 2 + d_w)` in degrees zero and one").

For the extended Kummer condition `U = [C⁰_cont(G_F, M) → kummerZ' ⊔ B¹]` with `M` free of rank two
over a local ring `k`, the degree-one term is free on a basis indexed by a `ℤ/m`-basis of
`Y = {R ∈ B(F̄) : m R ∈ B(F)} / B(F)` (`exists_basis_kumTerm`), so the residual complex is
`[k² → k^{rank Y}]` and `h¹ − h⁰ = rank Y − 2` (`residual_count_of_bases`, from `twoTerm_count`).
With rational `2`-torsion, `Y/2Y ≅ B(F)/2B(F)` (`card_Yq_quot`), and for free `Y`,
`#Y/2Y = 2^{rank Y}` (`card_quot_dbl`). Hence **`residual_kummer_count`**: the local count
`#B(F)/2B(F) = 2^{2+d}` gives `h¹ = h⁰ + d`. `twoTorsion_rational` (PROVED) gives rational
`2`-torsion for a split cubic.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.CommonCoordinateLeaf.KummerFree

open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.SelmerComplex WeierstrassCurve
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx)
open ZInQ.Contrib.RC53Assist.ResidualBounds (homologySubquotEquiv)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (gcxBaseChange)
open ZInQ.Manuscript.RC.Limits (subquotientOf)

section Quot2

variable {P : Type} [AddCommGroup P] (H : AddSubgroup P) (m : ℕ)

/-! ### `Y / 2Y = H / 2H` -/

/-- `2A`, the doubles of an additive group. Kind: definition. -/
abbrev dbl (A : Type) [AddCommGroup A] : AddSubgroup A := (nsmulAddMonoidHom (α := A) 2).range

/-- The map `R ↦ m R` from the division points of `H` to `H / 2H` (tex 3415–3417). Kind: definition. -/
def toHq : divSubgroup H m →+ H ⧸ dbl H :=
  (QuotientAddGroup.mk' _).comp
    { toFun := fun R => ⟨m • (R : P), R.2⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun R R' => Subtype.ext (by simp) }

/-- The value of `toHq`. Kind: PROVED. -/
theorem toHq_apply (R : divSubgroup H m) :
    toHq H m R = QuotientAddGroup.mk (⟨m • (R : P), R.2⟩ : H) := rfl

/-- The kernel of `toHq`. Kind: PROVED. -/
theorem toHq_eq_zero_iff (R : divSubgroup H m) :
    toHq H m R = 0 ↔ ∃ h : H, 2 • (h : P) = m • (R : P) := by
  rw [toHq_apply, QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨h, congrArg Subtype.val hh⟩
  · rintro ⟨h, hh⟩
    exact ⟨h, Subtype.ext hh⟩

variable {H m}

/-- `toHq` on `Y = {R : m R ∈ H} / H`, for `m` even. Kind: definition. -/
def toHqY (hm : 2 ∣ m) : Yq H m →+ H ⧸ dbl H :=
  QuotientAddGroup.lift _ (toHq H m) (fun R hR => by
    rw [AddSubgroup.mem_addSubgroupOf] at hR
    obtain ⟨c, rfl⟩ := hm
    rw [AddMonoidHom.mem_ker, toHq_eq_zero_iff]
    refine ⟨⟨c • (R : P), ?_⟩, ?_⟩
    · exact H.nsmul_mem hR c
    · change 2 • c • (R : P) = (2 * c) • (R : P)
      rw [mul_nsmul, smul_comm])

/-- `toHq` on `Y / 2Y`. Kind: definition. -/
def toHqY2 (hm : 2 ∣ m) : Yq H m ⧸ dbl (Yq H m) →+ H ⧸ dbl H :=
  QuotientAddGroup.lift _ (toHqY (H := H) hm) (fun y hy => by
    obtain ⟨z, rfl⟩ := hy
    change toHqY (H := H) hm (2 • z) = 0
    rw [map_nsmul]
    generalize toHqY (H := H) hm z = q
    obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective q
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact ⟨w, rfl⟩)

/-- `Y / 2Y → H / 2H` is onto (the ambient group is divisible). Kind: PROVED. -/
theorem toHqY2_surjective (hm : m ≠ 0) (hm2 : 2 ∣ m)
    (hdiv : ∀ n : ℕ, n ≠ 0 → ∀ x : P, ∃ y : P, n • y = x) :
    Function.Surjective (toHqY2 (H := H) hm2) := by
  intro q
  obtain ⟨h, rfl⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨R, hR⟩ := hdiv m hm (h : P)
  have hRm : R ∈ divSubgroup H m := by rw [mem_divSubgroup, hR]; exact h.2
  refine ⟨QuotientAddGroup.mk (QuotientAddGroup.mk (⟨R, hRm⟩ : divSubgroup H m)), ?_⟩
  change toHq H m ⟨R, hRm⟩ = _
  rw [toHq_apply]
  congr 1
  exact Subtype.ext hR

/-- `Y / 2Y → H / 2H` is injective when the ambient `2`-torsion lies in `H`: `m R = 2h`, `m Q = h`,
`R − 2Q = 2t` with `m t` of order two. Kind: PROVED. -/
theorem toHqY2_injective (hm : m ≠ 0) (hm2 : 2 ∣ m)
    (hdiv : ∀ n : ℕ, n ≠ 0 → ∀ x : P, ∃ y : P, n • y = x)
    (h2 : ∀ x : P, 2 • x = 0 → x ∈ H) :
    Function.Injective (toHqY2 (H := H) hm2) := by
  rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro q hq
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨R, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [AddMonoidHom.mem_ker] at hq
  change toHq H m R = 0 at hq
  rw [toHq_eq_zero_iff] at hq
  obtain ⟨h, hh⟩ := hq
  obtain ⟨Q, hQ⟩ := hdiv m hm (h : P)
  have hQm : Q ∈ divSubgroup H m := by rw [mem_divSubgroup, hQ]; exact h.2
  obtain ⟨t', ht'⟩ := hdiv 2 two_ne_zero ((R : P) - 2 • Q)
  have hmt : m • ((R : P) - 2 • Q) = 0 := by
    rw [nsmul_sub, ← hh, smul_comm, hQ, sub_self]
  have ht'm : t' ∈ divSubgroup H m := by
    rw [mem_divSubgroup]
    apply h2
    rw [smul_comm, ht', hmt]
  rw [AddSubgroup.mem_bot, QuotientAddGroup.eq_zero_iff]
  refine ⟨QuotientAddGroup.mk (⟨Q, hQm⟩ + ⟨t', ht'm⟩), ?_⟩
  change 2 • (QuotientAddGroup.mk (⟨Q, hQm⟩ + ⟨t', ht'm⟩ : divSubgroup H m) : Yq H m) = _
  rw [← QuotientAddGroup.mk_nsmul]
  congr 1
  apply Subtype.ext
  change 2 • (Q + t') = (R : P)
  rw [nsmul_add, ht']
  abel

/-- **`#Y / 2Y = #H / 2H`** for a divisible ambient group whose `2`-torsion lies in `H`
(for `H = B(F)`: `Y/2Y ≅ B(F)/2B(F)`, tex 3415–3418). Kind: PROVED. -/
theorem card_Yq_quot (hm : m ≠ 0) (hm2 : 2 ∣ m)
    (hdiv : ∀ n : ℕ, n ≠ 0 → ∀ x : P, ∃ y : P, n • y = x)
    (h2 : ∀ x : P, 2 • x = 0 → x ∈ H) :
    Nat.card (Yq H m ⧸ dbl (Yq H m)) = Nat.card (H ⧸ dbl H) :=
  Nat.card_congr (Equiv.ofBijective _ ⟨toHqY2_injective hm hm2 hdiv h2,
    toHqY2_surjective hm hm2 hdiv⟩)


/-! ### `V / 2V` for a free `ℤ/m`-module -/

section FreeQuot

variable {m : ℕ} [NeZero m] {V : Type} [AddCommGroup V] [Module (ZMod m) V] {β : Type}

/-- Reduction modulo `2` of the coordinates in a basis of a `ℤ/m`-module. Kind: definition. -/
def redMap (b : Module.Basis β (ZMod m) V) (hm : 2 ∣ m) : V →+ (β →₀ ZMod 2) :=
  (Finsupp.mapRange.addMonoidHom (ZMod.castHom hm (ZMod 2)).toAddMonoidHom).comp
    b.repr.toLinearMap.toAddMonoidHom

omit [NeZero m] in
/-- The value of `redMap`. Kind: PROVED. -/
theorem redMap_apply (b : Module.Basis β (ZMod m) V) (hm : 2 ∣ m) (v : V) (i : β) :
    redMap b hm v i = ZMod.castHom hm (ZMod 2) (b.repr v i) := rfl

omit [NeZero m] in
/-- `redMap` is onto. Kind: PROVED. -/
theorem redMap_surjective (b : Module.Basis β (ZMod m) V) (hm : 2 ∣ m) :
    Function.Surjective (redMap b hm) := by
  intro f
  refine ⟨b.repr.symm (f.mapRange (fun x => ((x.val : ℕ) : ZMod m)) (by simp)), ?_⟩
  ext i
  rw [redMap_apply, LinearEquiv.apply_symm_apply, Finsupp.mapRange_apply, map_natCast,
    ZMod.natCast_zmod_val]

/-- An element of `ℤ/m` vanishing in `ℤ/2` has even representative. Kind: PROVED. -/
theorem two_dvd_val_of_cast {c : ZMod m} (hm : 2 ∣ m) (hc : ZMod.castHom hm (ZMod 2) c = 0) :
    2 ∣ c.val := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val] at hc
  exact (ZMod.natCast_eq_zero_iff c.val 2).1 hc

/-- The kernel of `redMap` is `2V`. Kind: PROVED. -/
theorem redMap_ker (b : Module.Basis β (ZMod m) V) (hm : 2 ∣ m) :
    (redMap b hm).ker = dbl V := by
  ext v
  rw [AddMonoidHom.mem_ker]
  constructor
  · intro hv
    have hd : ∀ i, 2 ∣ (b.repr v i).val := fun i =>
      two_dvd_val_of_cast hm (by rw [← redMap_apply, hv]; rfl)
    refine ⟨b.repr.symm ((b.repr v).mapRange (fun c => ((c.val / 2 : ℕ) : ZMod m)) (by simp)), ?_⟩
    apply b.repr.injective
    ext i
    change b.repr (2 • _) i = _
    rw [map_nsmul, Finsupp.smul_apply, LinearEquiv.apply_symm_apply, Finsupp.mapRange_apply,
      nsmul_eq_mul, Nat.cast_ofNat, ← Nat.cast_ofNat (R := ZMod m), ← Nat.cast_mul,
      Nat.mul_div_cancel' (hd i), ZMod.natCast_zmod_val]
  · rintro ⟨w, rfl⟩
    ext i
    change redMap b hm (2 • w) i = 0
    rw [redMap_apply, map_nsmul, Finsupp.smul_apply, nsmul_eq_mul, map_mul, map_natCast]
    change (2 : ZMod 2) * _ = 0
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]

/-- **`V / 2V ≅ (ℤ/2)^{(β)}`** for a free `ℤ/m`-module with basis indexed by `β`. Kind: PROVED. -/
theorem card_quot_dbl (b : Module.Basis β (ZMod m) V) (hm : 2 ∣ m) :
    Nat.card (V ⧸ dbl V) = Nat.card (β →₀ ZMod 2) := by
  rw [← redMap_ker b hm]
  exact Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective _
    (redMap_surjective b hm)).toEquiv

/-- `#(ℤ/2)^{(β)} = 2^r` forces `β` finite with `r` elements. Kind: PROVED. -/
theorem card_index_of_card {r : ℕ} (hc : Nat.card (β →₀ ZMod 2) = 2 ^ r) :
    Finite β ∧ Nat.card β = r := by
  by_cases hβ : Finite β
  · refine ⟨hβ, ?_⟩
    have : Fintype β := Fintype.ofFinite β
    rw [Nat.card_congr Finsupp.equivFunOnFinite, Nat.card_fun, Nat.card_zmod] at hc
    exact Nat.pow_right_injective (le_refl 2) hc
  · have : Infinite β := not_finite_iff_infinite.mp hβ
    have : Infinite (β →₀ ZMod 2) := Finsupp.infinite_of_left
    rw [Nat.card_eq_zero_of_infinite] at hc
    exact absurd hc.symm (pow_ne_zero _ two_ne_zero)

end FreeQuot

end Quot2

section KummerBasis

variable {F : Type} [Field F] [CharZero F] [DecidableEq F] {B : WeierstrassCurve F} [B.IsElliptic]
  {m : ℕ} [NeZero m]
  {k : Type} [CommRing k] {M : Type} [AddCommGroup M] [Module k M]
  [DistribMulAction (Field.absoluteGaloisGroup F) M]
  [SMulCommClass (Field.absoluteGaloisGroup F) k M] [TopologicalSpace M] [DiscreteTopology M]
  [ContinuousSMul (Field.absoluteGaloisGroup F) M]

/-- **A basis of the Kummer term indexed by any `ℤ/m`-basis of `Y`** (tex 3413–3438, 4409–4414):
the proof of `free_kumTerm`, keeping the index set. Kind: PROVED. -/
theorem exists_basis_kumTerm (ι : TorsAlg F B m →+ M)
    (hι : ∀ (σ : Field.absoluteGaloisGroup F) (t : TorsAlg F B m), ι (σ • t) = σ • ι t)
    (hspan : Submodule.span k (Set.range ι) = ⊤)
    {J : Type} (f : J → (k →+ ZMod m)) (Λ : J → (M →+ TorsAlg F B m))
    (hΛ : ∀ j (a : k) (t : TorsAlg F B m), Λ j (a • ι t) = (f j a).val • t)
    (hsep : ∀ a : k, (∀ j, f j a = 0) → a = 0)
    {β : Type} (bY : Module.Basis β (ZMod m) (Yq (basePt F B).range m)) :
    Nonempty (Module.Basis β k (kumTerm k M ι)) := by
  classical
  choose Rb hRb using fun b => QuotientAddGroup.mk_surjective (bY b)
  let c := fun b => phi (k := k) ι (Rb b)
  have hYspan : ∀ y, phibar (k := k) ι y ∈ Submodule.span k (Set.range c) := by
    intro y
    have hy : y ∈ Submodule.span (ZMod m) (Set.range bY) := by rw [bY.span_eq]; trivial
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      rw [← hRb b]
      exact Submodule.subset_span ⟨b, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul r x _ hx =>
      rw [zmod_smul_eq, map_nsmul]
      exact nsmul_mem hx _
  have hphi : ∀ R, phi (k := k) ι R ∈ Submodule.span k (Set.range c) :=
    fun R => hYspan (QuotientAddGroup.mk R)
  have hle1 : Submodule.span k (Set.range c) ≤ kumTerm k M ι :=
    Submodule.span_le.2 (by rintro _ ⟨b, rfl⟩; exact phi_mem ι hι (Rb b))
  have hle2 : kumTerm k M ι ≤ Submodule.span k (Set.range c) := by
    refine sup_le ?_ ?_
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨⟨a, P⟩, rfl⟩
      change kummerCocycleIn ι a P ∈ _
      rw [kummerCocycleIn_eq_smul, kummerCocycleIn_one_eq]
      exact Submodule.smul_mem _ a (hphi _)
    · intro x hx
      obtain ⟨c0, rfl⟩ := (mem_contB1_iff x).1 hx
      clear hx
      obtain ⟨y, rfl⟩ : ∃ y, c0 = constCochain y := ⟨_, eq_constCochain c0⟩
      have hf : y ∈ Submodule.span k (Set.range ι) := by rw [hspan]; trivial
      induction hf using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨t, rfl⟩ := hx
        rw [contD_const_eq ι hι]
        exact hphi _
      | zero => rw [constCochain_zero, map_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [constCochain_add, map_add]; exact add_mem hx hy
      | smul a x _ hx => rw [constCochain_smul, map_smul]; exact Submodule.smul_mem _ a hx
  have hli : LinearIndependent k c := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    apply hsep
    intro j
    let X : divSub F B m := ∑ b ∈ s, (f j (g b)).val • Rb b
    have hX : (X : PtAlg F B) = ∑ b ∈ s, (f j (g b)).val • (Rb b : PtAlg F B) := by
      simp only [X, AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_nsmul]
    have hfix : ∀ σ : Field.absoluteGaloisGroup F, σ • (X : PtAlg F B) = X := by
      intro σ
      have h1 : ∑ b ∈ s, g b • ι (delta σ (Rb b)) = 0 := by
        have := congrArg (evalAt k M σ) hg
        rw [map_sum, map_zero] at this
        refine Eq.trans ?_ this
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [map_smul]
        rfl
      have h2 : ∑ b ∈ s, (f j (g b)).val • delta σ (Rb b) = 0 := by
        have := congrArg (Λ j) h1
        rw [map_sum, map_zero] at this
        refine Eq.trans ?_ this
        exact Finset.sum_congr rfl fun b _ => (hΛ j _ _).symm
      have h3 : ∑ b ∈ s, (f j (g b)).val • (σ • (Rb b : PtAlg F B) - Rb b) = 0 := by
        have := congrArg Subtype.val h2
        simpa only [AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_nsmul, coe_delta,
          ZeroMemClass.coe_zero] using this
      rw [← sub_eq_zero, hX, Finset.smul_sum, ← Finset.sum_sub_distrib, ← h3]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [smul_comm, nsmul_sub]
    obtain ⟨P, hP⟩ := exists_basePt_of_fixed hfix
    have hrel : ∑ b ∈ s, (f j (g b)) • bY b = 0 := by
      have h0 : (QuotientAddGroup.mk X : Yq (basePt F B).range m) = 0 :=
        (mk_eq_zero_iff _ _ X).2 ⟨P, hP⟩
      rw [← h0]
      simp only [X, QuotientAddGroup.mk_sum, QuotientAddGroup.mk_nsmul, hRb, zmod_smul_eq]
    exact linearIndependent_iff'.1 bY.linearIndependent s (fun b => f j (g b)) hrel i hi
  have heq : Submodule.span k (Set.range c) = kumTerm k M ι := le_antisymm hle1 hle2
  exact ⟨(Module.Basis.span hli).map (LinearEquiv.ofEq _ _ heq)⟩


end KummerBasis

section TwoTerm

variable {R : Type} [Field R]

/-- **A complex concentrated in degrees `0, 1`** (tex 4551–4556) with finite-dimensional terms has
`h¹ + dim X⁰ = h⁰ + dim X¹`. Kind: PROVED. -/
theorem twoTerm_count (C : GCx R) (hlo : Subsingleton (C.X (0 - 1)))
    (hhi : Subsingleton (C.X (1 + 1))) [Module.Finite R (C.X 0)] [Module.Finite R (C.X 1)] :
    Module.finrank R (C.toCC.homology 1) + Module.finrank R (C.X 0) =
      Module.finrank R (C.toCC.homology 0) + Module.finrank R (C.X 1) := by
  rw [(homologySubquotEquiv C 1).finrank_eq, (homologySubquotEquiv C 0).finrank_eq]
  -- degree zero
  have h0 : Module.finrank R (subquotientOf (C.d (0 - 1) 0 (by omega)) (C.d 0 (0 + 1) rfl)) +
      Module.finrank R ((LinearMap.range (C.d (0 - 1) 0 (by omega))).comap
        (LinearMap.ker (C.d 0 (0 + 1) rfl)).subtype) =
      Module.finrank R (LinearMap.ker (C.d 0 (0 + 1) rfl)) :=
    Submodule.finrank_quotient_add_finrank _
  have hz : Module.finrank R ((LinearMap.range (C.d (0 - 1) 0 (by omega))).comap
      (LinearMap.ker (C.d 0 (0 + 1) rfl)).subtype) = 0 := by
    have : Subsingleton ((LinearMap.range (C.d (0 - 1) 0 (by omega))).comap
        (LinearMap.ker (C.d 0 (0 + 1) rfl)).subtype) := by
      refine ⟨fun x y => ?_⟩
      have hx := x.2
      have hy := y.2
      rw [Submodule.mem_comap] at hx hy
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact Subtype.ext (Subtype.ext (ha.symm.trans ((congrArg _ (Subsingleton.elim a b)).trans hb)))
    exact Module.finrank_zero_of_subsingleton
  -- degree one
  have h1 : Module.finrank R (subquotientOf (C.d (1 - 1) 1 (by omega)) (C.d 1 (1 + 1) rfl)) +
      Module.finrank R ((LinearMap.range (C.d (1 - 1) 1 (by omega))).comap
        (LinearMap.ker (C.d 1 (1 + 1) rfl)).subtype) =
      Module.finrank R (LinearMap.ker (C.d 1 (1 + 1) rfl)) :=
    Submodule.finrank_quotient_add_finrank _
  have hker : LinearMap.ker (C.d 1 (1 + 1) rfl) = ⊤ := by
    rw [eq_top_iff]; intro x _; rw [LinearMap.mem_ker]; exact Subsingleton.elim _ _
  have hk1 : Module.finrank R (LinearMap.ker (C.d 1 (1 + 1) rfl)) = Module.finrank R (C.X 1) := by
    rw [hker, finrank_top]
  have hle : LinearMap.range (C.d (1 - 1) 1 (by omega)) ≤ LinearMap.ker (C.d 1 (1 + 1) rfl) := by
    rw [hker]; exact le_top
  have hr : Module.finrank R ((LinearMap.range (C.d (1 - 1) 1 (by omega))).comap
      (LinearMap.ker (C.d 1 (1 + 1) rfl)).subtype) =
      Module.finrank R (LinearMap.range (C.d 0 (0 + 1) rfl)) :=
    (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  have rn : Module.finrank R (LinearMap.range (C.d 0 (0 + 1) rfl)) +
      Module.finrank R (LinearMap.ker (C.d 0 (0 + 1) rfl)) = Module.finrank R (C.X 0) :=
    LinearMap.finrank_range_add_finrank_ker (C.d 0 (0 + 1) rfl)
  omega

end TwoTerm

section Residual

open IsLocalRing TensorProduct

/-- A tensor product with a zero module is zero. Kind: PROVED. -/
theorem subsingleton_tensor {A N : Type} [CommRing A] {Bk : Type} [CommRing Bk] [Algebra A Bk]
    [AddCommGroup N] [Module A N] [Subsingleton N] : Subsingleton (Bk ⊗[A] N) := by
  refine ⟨fun x y => ?_⟩
  have h : ∀ z : Bk ⊗[A] N, z = 0 := fun z => by
    induction z using TensorProduct.inductionOn with
    | tmul a n => rw [Subsingleton.elim n 0, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  rw [h x, h y]

variable {F : Type} [Field F] [CharZero F] [DecidableEq F] {B : WeierstrassCurve F} [B.IsElliptic]
  {m : ℕ} [NeZero m]
  {k : Type} [CommRing k] {M : Type} [AddCommGroup M] [Module k M]
  [DistribMulAction (Field.absoluteGaloisGroup F) M]
  [SMulCommClass (Field.absoluteGaloisGroup F) k M] [TopologicalSpace M] [DiscreteTopology M]
  [ContinuousSMul (Field.absoluteGaloisGroup F) M]

variable (k M) in
/-- Continuous `0`-cochains are the constants. Kind: definition. -/
def constEquiv : contCochain k (Field.absoluteGaloisGroup F) M 0 ≃ₗ[k] M where
  toFun c := cfun c default
  invFun := constCochain
  left_inv c := (eq_constCochain c).symm
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The residual count of the extended Kummer condition**: with `M` free of rank two and the
Kummer term free with a finite basis indexed by `β`, `h¹ + 2 = h⁰ + #β` for the residual complex
(tex 4551–4556). Kind: PROVED. -/
theorem residual_count_of_bases [IsLocalRing k] (ι : TorsAlg F B m →+ M)
    (hι : ∀ (σ : Field.absoluteGaloisGroup F) (t : TorsAlg F B m), ι (σ • t) = σ • ι t)
    (b0 : Module.Basis (Fin 2) k M) {β : Type} [Finite β]
    (b1 : Module.Basis β k (kumTerm k M ι)) :
    Module.finrank (ResidueField k)
        ((gcxBaseChange (ResidueField k) (kummerConditionIn k ι hι)).toCC.homology 1) + 2 =
      Module.finrank (ResidueField k)
        ((gcxBaseChange (ResidueField k) (kummerConditionIn k ι hι)).toCC.homology 0) +
        Nat.card β := by
  have : Fintype β := Fintype.ofFinite β
  let U := kummerConditionIn k ι hι
  let e0 : U.X 0 ≃ₗ[k] M :=
    (Submodule.topEquiv : ↥(⊤ : Submodule k (contCochain k (Field.absoluteGaloisGroup F) M 0))
      ≃ₗ[k] _).trans (constEquiv k M)
  let c0 : Module.Basis (Fin 2) (ResidueField k) ((gcxBaseChange (ResidueField k) U).X 0) :=
    Algebra.TensorProduct.basis (ResidueField k) (b0.map e0.symm)
  let c1 : Module.Basis β (ResidueField k) ((gcxBaseChange (ResidueField k) U).X 1) :=
    Algebra.TensorProduct.basis (ResidueField k) (show Module.Basis β k (U.X 1) from b1)
  have : Module.Finite (ResidueField k) ((gcxBaseChange (ResidueField k) U).X 0) :=
    Module.Finite.of_basis c0
  have : Module.Finite (ResidueField k) ((gcxBaseChange (ResidueField k) U).X 1) :=
    Module.Finite.of_basis c1
  have hlo : Subsingleton ((gcxBaseChange (ResidueField k) U).X (0 - 1)) := by
    have : Subsingleton (U.X (0 - 1)) := by
      change Subsingleton PUnit
      infer_instance
    exact subsingleton_tensor (A := k) (N := U.X (0 - 1))
  have hhi : Subsingleton ((gcxBaseChange (ResidueField k) U).X (1 + 1)) := by
    have : Subsingleton (U.X (1 + 1)) := by
      change Subsingleton ↥(⊥ : Submodule k (contCochain k (Field.absoluteGaloisGroup F) M 2))
      infer_instance
    exact subsingleton_tensor (A := k) (N := U.X (1 + 1))
  have h := twoTerm_count (gcxBaseChange (ResidueField k) U) hlo hhi
  rw [Module.finrank_eq_card_basis c0, Module.finrank_eq_card_basis c1, Fintype.card_fin] at h
  rw [Nat.card_eq_fintype_card]
  exact h

end Residual

section Assemble

/-- `#A/2A` is invariant under isomorphism. Kind: PROVED. -/
theorem card_quot_dbl_congr {A A' : Type} [AddCommGroup A] [AddCommGroup A'] (e : A ≃+ A') :
    Nat.card (A ⧸ dbl A) = Nat.card (A' ⧸ dbl A') := by
  refine Nat.card_congr (QuotientAddGroup.congr (dbl A) (dbl A') e ?_).toEquiv
  ext y
  constructor
  · rintro ⟨x, ⟨z, rfl⟩, rfl⟩
    exact ⟨e z, by simp⟩
  · rintro ⟨w, rfl⟩
    exact ⟨2 • e.symm w, ⟨e.symm w, rfl⟩, by simp⟩

variable {F : Type} [Field F] [CharZero F] [DecidableEq F] {B : WeierstrassCurve F} [B.IsElliptic]
  {m : ℕ} [NeZero m]
  {k : Type} [CommRing k] {M : Type} [AddCommGroup M] [Module k M]
  [DistribMulAction (Field.absoluteGaloisGroup F) M]
  [SMulCommClass (Field.absoluteGaloisGroup F) k M] [TopologicalSpace M] [DiscreteTopology M]
  [ContinuousSMul (Field.absoluteGaloisGroup F) M]

/-- **The Kummer term has a basis of `2 + d` elements**, given the local count
`#B(F)/2B(F) = 2^{2+d}` and rational `2`-torsion (tex 3415–3418, 4551–4556): `Y` is free over `ℤ/m`,
`Y/2Y ≅ B(F)/2B(F)`. Kind: PROVED. -/
theorem exists_basis_kumTerm_card [IsLocalRing (ZMod m)] (hm2 : 2 ∣ m)
    (h2 : ∀ x : PtAlg F B, 2 • x = 0 → x ∈ (basePt F B).range) {d : ℕ}
    (hcount : Nat.card (B.toAffine.Point ⧸ dbl B.toAffine.Point) = 2 ^ (2 + d))
    (ι : TorsAlg F B m →+ M)
    (hι : ∀ (σ : Field.absoluteGaloisGroup F) (t : TorsAlg F B m), ι (σ • t) = σ • ι t)
    (hspan : Submodule.span k (Set.range ι) = ⊤)
    {J : Type} (f : J → (k →+ ZMod m)) (Λ : J → (M →+ TorsAlg F B m))
    (hΛ : ∀ j (a : k) (t : TorsAlg F B m), Λ j (a • ι t) = (f j a).val • t)
    (hsep : ∀ a : k, (∀ j, f j a = 0) → a = 0) :
    ∃ (β : Type), Finite β ∧ Nat.card β = 2 + d ∧ Nonempty (Module.Basis β k (kumTerm k M ι)) := by
  have hdiv : ∀ n : ℕ, n ≠ 0 → ∀ x : PtAlg F B, ∃ y : PtAlg F B, n • y = x := fun n hn x =>
    have : NeZero n := ⟨hn⟩
    exists_nsmul_eq n x
  have := free_Yq (H := (basePt F B).range) (m := m) hdiv
  let bY := Module.Free.chooseBasis (ZMod m) (Yq (basePt F B).range m)
  have hc : Nat.card (Module.Free.ChooseBasisIndex (ZMod m) (Yq (basePt F B).range m) →₀ ZMod 2) =
      2 ^ (2 + d) := by
    rw [← card_quot_dbl bY hm2, card_Yq_quot (NeZero.ne m) hm2 hdiv h2,
      card_quot_dbl_congr (AddMonoidHom.ofInjective (f := basePt F B) basePt_injective).symm, hcount]
  obtain ⟨hfin, hcard⟩ := card_index_of_card hc
  exact ⟨_, hfin, hcard, exists_basis_kumTerm ι hι hspan f Λ hΛ hsep bY⟩

/-- **The residual Kummer count from the local count**: `h¹ = h⁰ + d` for the residual extended
Kummer condition, when `M` is free of rank two over the local ring `k`, `#B(F)/2B(F) = 2^{2+d}` and
the `2`-torsion is rational (tex 4551–4556). Kind: PROVED. -/
theorem residual_kummer_count [IsLocalRing k] [IsLocalRing (ZMod m)] (hm2 : 2 ∣ m)
    (h2 : ∀ x : PtAlg F B, 2 • x = 0 → x ∈ (basePt F B).range) {d : ℕ}
    (hcount : Nat.card (B.toAffine.Point ⧸ dbl B.toAffine.Point) = 2 ^ (2 + d))
    (ι : TorsAlg F B m →+ M)
    (hι : ∀ (σ : Field.absoluteGaloisGroup F) (t : TorsAlg F B m), ι (σ • t) = σ • ι t)
    (hspan : Submodule.span k (Set.range ι) = ⊤)
    {J : Type} (f : J → (k →+ ZMod m)) (Λ : J → (M →+ TorsAlg F B m))
    (hΛ : ∀ j (a : k) (t : TorsAlg F B m), Λ j (a • ι t) = (f j a).val • t)
    (hsep : ∀ a : k, (∀ j, f j a = 0) → a = 0) (b0 : Module.Basis (Fin 2) k M) :
    Module.finrank (IsLocalRing.ResidueField k)
        ((gcxBaseChange (IsLocalRing.ResidueField k) (kummerConditionIn k ι hι)).toCC.homology 1) =
      Module.finrank (IsLocalRing.ResidueField k)
        ((gcxBaseChange (IsLocalRing.ResidueField k) (kummerConditionIn k ι hι)).toCC.homology 0) +
        d := by
  obtain ⟨β, hfin, hcard, ⟨b1⟩⟩ := exists_basis_kumTerm_card hm2 h2 hcount ι hι hspan f Λ hΛ hsep
  have h := residual_count_of_bases ι hι b0 b1
  omega

end Assemble

section TwoTorsion

/-- **Rational `2`-torsion of a curve `y² = (x − r₁)(x − r₂)(x − r₃)`** over a field of characteristic
zero (tex 1765–1767, 2836–2838): a point of order two of `B(F̄)` has `y = 0` and `x = r_i`, so it is
fixed by `G_F` and lies in `B(F)`. Kind: PROVED. -/
theorem twoTorsion_rational {F : Type} [Field F] [CharZero F] [DecidableEq F]
    (B : WeierstrassCurve F) (h1 : B.a₁ = 0) (h3 : B.a₃ = 0) (r₁ r₂ r₃ : F)
    (h2 : B.a₂ = -(r₁ + r₂ + r₃)) (h4 : B.a₄ = r₁ * r₂ + r₁ * r₃ + r₂ * r₃)
    (h6 : B.a₆ = -(r₁ * r₂ * r₃))
    (x : PtAlg F B) (hx : 2 • x = 0) : x ∈ (basePt F B).range := by
  classical
  apply exists_basePt_of_fixed
  intro σ
  obtain ⟨x, rfl⟩ := (ptEquiv F B).surjective x
  rcases x with _ | ⟨X, Y, h⟩
  · rw [smul_ptEquiv]
    rfl
  · have hneg : (Affine.Point.some X Y h : (B.baseChange (AlgebraicClosure F)).toAffine.Point) =
        -Affine.Point.some X Y h := by
      have h2 : (Affine.Point.some X Y h : (B.baseChange (AlgebraicClosure F)).toAffine.Point) +
          Affine.Point.some X Y h = 0 := by
        rw [← two_nsmul]
        exact (ptEquiv F B).injective (by rw [map_nsmul, hx, map_zero])
      exact eq_neg_of_add_eq_zero_left h2
    rw [Affine.Point.neg_some] at hneg
    have hY : Y = (B.baseChange (AlgebraicClosure F)).toAffine.negY X Y := by
      simp only [Affine.Point.some.injEq] at hneg
      exact hneg.2
    have ha1 : (B.baseChange (AlgebraicClosure F)).a₁ = 0 := by
      simp [WeierstrassCurve.baseChange, WeierstrassCurve.map, h1]
    have ha3 : (B.baseChange (AlgebraicClosure F)).a₃ = 0 := by
      simp [WeierstrassCurve.baseChange, WeierstrassCurve.map, h3]
    have hY0 : Y = 0 := by
      rw [Affine.negY, ha1, ha3] at hY
      have : (2 : AlgebraicClosure F) * Y = 0 := by linear_combination hY
      rcases mul_eq_zero.1 this with h2 | h2
      · exact absurd h2 two_ne_zero
      · exact h2
    have heq := h.1
    rw [Affine.equation_iff, hY0, ha1, ha3] at heq
    have hroot : (X - algebraMap F _ r₁) * (X - algebraMap F _ r₂) * (X - algebraMap F _ r₃) = 0 := by
      have e2 : (B.baseChange (AlgebraicClosure F)).a₂ = algebraMap F _ B.a₂ := rfl
      have e4 : (B.baseChange (AlgebraicClosure F)).a₄ = algebraMap F _ B.a₄ := rfl
      have e6 : (B.baseChange (AlgebraicClosure F)).a₆ = algebraMap F _ B.a₆ := rfl
      rw [e2, e4, e6, h2, h4, h6] at heq
      simp only [map_neg, map_add, map_mul] at heq
      linear_combination -heq
    have hfix : ∀ r : F, σ.toAlgHom (algebraMap F _ r) = algebraMap F _ r := fun r =>
      σ.toAlgHom.commutes r
    have hX : σ.toAlgHom X = X := by
      rcases mul_eq_zero.1 hroot with h12 | h3'
      · rcases mul_eq_zero.1 h12 with h1' | h2'
        · rw [sub_eq_zero.1 h1', hfix]
        · rw [sub_eq_zero.1 h2', hfix]
      · rw [sub_eq_zero.1 h3', hfix]
    rw [smul_ptEquiv, Affine.Point.map_some]
    congr 1
    simp only [Affine.Point.some.injEq]
    exact ⟨hX, by rw [hY0, map_zero]⟩

end TwoTorsion

end ZInQ.Contrib.OneProof.CommonCoordinateLeaf.KummerFree
