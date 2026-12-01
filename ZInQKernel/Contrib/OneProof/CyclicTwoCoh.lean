import ZInQKernel.Contrib.OneProof.FiniteGroupCohFinite

/-! # Size bounds for the cohomology of a group of order two

Let `H` be a discrete group of order `2` (e.g. `Gal(ℂ/ℝ) = ℂ ≃ₐ[ℝ] ℂ`), with
non-identity element `c`, and let `A` be a discrete `H`-module whose underlying group is
finite. Write `A[2] = {a ∈ A | 2 a = 0}`. We prove, in the form
`Ext^q_{DiscMod H}(ℤ, A)`,

* `|H⁰(H, A)| ≤ |A|` (`ext_zero_card_le`; any `H`);
* `|H^q(H, A)| ≤ |A[2]|` for every `q ≥ 1` (`ext_succ_card_le_two_torsion`), in particular
  for `q = 1` and `q = 2` (`ext_one_card_le_two_torsion`, `ext_two_card_le_two_torsion`);
  the same in derived-functor form (`groupCoh_card_le_two_torsion`) and at the real place
  (`complexAut_ext_card_le_two_torsion`, `complexAut_groupCoh_card_le_two_torsion`).

**Method.** Let `0 → A → Map(H, A) → C → 0` be the coinduced sequence (`coindSeq A`,
`a ↦ (h ↦ h • a)`).

1. *The cokernel is `A` as an abelian group* (`coindCokerEquiv`). For `a ∈ A` let
   `δ_a : H → A` be `δ_a(1) = 0`, `δ_a(c) = a`. The map `a ↦ [δ_a]` is an isomorphism
   `A ≅ C` of abelian groups: if `δ_a = (h ↦ h • b)` then `b = δ_a(1) = 0` and
   `a = c • b = 0`; and every `m ∈ Map(H, A)` equals `(h ↦ h • m(1)) + δ_{m(c) - c • m(1)}`.
   (As an `H`-module `C` is `A` twisted by the sign, but only the group structure is used.)
2. *Counting* (`card_le_two_torsion_of_surjective`). If `B` is a finite abelian group and
   `B ↠ X` is a surjective homomorphism onto a group killed by `2`, then
   `|X| ≤ [B : 2B] = |B[2]|`, since kernel and cokernel of multiplication by `2` on a finite
   abelian group have the same size (`index_range_two_nsmul`).
3. *Degree one.* `Map(H, A)` is acyclic (`ext_coindDisc_eq_zero`), so the connecting map
   `H⁰(C) → H¹(A)` is surjective; `H¹(A)` is killed by `|H| = 2`
   (`ext_nsmul_card_eq_zero`), and `H⁰(C) = C^H ↪ C`. Hence
   `|H¹(A)| ≤ |H⁰(C)[2]| ≤ |C[2]| = |A[2]|`.
4. *Higher degree.* Again by acyclicity, `H^q(C) → H^{q+1}(A)` is surjective, so
   `|H^{q+1}(A)| ≤ |H^q(C)| ≤ |C[2]| = |A[2]|` by induction (`C` is finite).

In terms of the classical formulas `H¹(C₂, A) ≅ ker(1 + c) / im(1 - c)` and
`H²(C₂, A) ≅ A^H / im(1 + c)` (Serre, *Local Fields*, VIII §4; Cassels–Fröhlich, IV §8),
both groups are subquotients of `A` killed by `2`; the explicit formulas themselves are not
formalized here.
-/

universe w' u v₁ v₂ v₃

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.ProcyclicCohomology ZInQ.Contrib.TopDegreeDescent

noncomputable section

namespace ZInQ.Contrib.GaloisPT

section TwoTorsion

variable {B : Type v₁} {X : Type v₂} {V : Type v₃} [AddCommGroup B] [AddCommGroup X]
  [AddCommGroup V]

/-- **Kernel and cokernel of `2` have equal size**: for a finite abelian group `B`,
`[B : 2B] = |B[2]|` (first isomorphism theorem for `b ↦ 2 b` and Lagrange). -/
theorem index_range_two_nsmul [Finite B] :
    (nsmulAddMonoidHom (α := B) 2).range.index = Nat.card {b : B // 2 • b = 0} := by
  set f := nsmulAddMonoidHom (α := B) 2
  have h1 := AddSubgroup.card_mul_index f.range
  have h2 := AddSubgroup.card_mul_index f.ker
  have h3 : f.ker.index = Nat.card f.range := by
    rw [AddSubgroup.index]
    exact Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv
  have h4 : Nat.card f.ker = Nat.card {b : B // 2 • b = 0} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun b => by rw [AddMonoidHom.mem_ker]; rfl)
  have hpos : 0 < Nat.card f.range := Nat.card_pos
  rw [← h4]
  rw [h3, ← h1] at h2
  exact Nat.eq_of_mul_eq_mul_left hpos (by rw [← h2, mul_comm])

/-- **A quotient killed by `2` is at most the `2`-torsion**: if `B` is finite abelian and
`φ : B ↠ X` is surjective with `2 X = 0`, then `|X| ≤ |B[2]|` (`X` is a quotient of
`B / 2B`, and `[B : 2B] = |B[2]|`). -/
theorem card_le_two_torsion_of_surjective [Finite B] (φ : B →+ X)
    (hφ : Function.Surjective φ) (h2 : ∀ x : X, 2 • x = 0) :
    Nat.card X ≤ Nat.card {b : B // 2 • b = 0} := by
  have hX : Nat.card X = φ.ker.index := by
    rw [AddSubgroup.index]
    exact (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ).toEquiv).symm
  have hle : (nsmulAddMonoidHom (α := B) 2).range ≤ φ.ker := by
    rintro _ ⟨b, rfl⟩
    rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, map_nsmul, h2]
  rw [hX, ← index_range_two_nsmul]
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite)
    (AddSubgroup.index_dvd_of_le hle)

/-- An injective homomorphism `B ↪ V` embeds `B[2]` into `V[2]`. -/
theorem card_two_torsion_le_of_injective [Finite V] (ψ : B →+ V)
    (hψ : Function.Injective ψ) :
    Nat.card {b : B // 2 • b = 0} ≤ Nat.card {v : V // 2 • v = 0} :=
  Nat.card_le_card_of_injective (fun b => ⟨ψ b.1, by rw [← map_nsmul, b.2, map_zero]⟩)
    (fun _ _ h => Subtype.ext (hψ (congrArg Subtype.val h)))

/-- Isomorphic groups have `2`-torsion subgroups of the same size. -/
theorem card_two_torsion_congr (e : B ≃+ V) :
    Nat.card {b : B // 2 • b = 0} = Nat.card {v : V // 2 • v = 0} :=
  Nat.card_congr (e.toEquiv.subtypeEquiv fun b => by
    show 2 • b = 0 ↔ 2 • e b = 0
    exact ⟨fun h => by rw [← map_nsmul, h, map_zero],
      fun h => e.injective (by rw [map_nsmul, h, map_zero])⟩)

end TwoTorsion

section OrderTwo

variable {H : Type u} [Group H]

/-- A group of order `2` has a non-identity element. -/
lemma exists_ne_one_of_card_eq_two (hH : Nat.card H = 2) : ∃ c : H, c ≠ 1 := by
  obtain ⟨y, hy, _⟩ := (Nat.card_eq_two_iff' (1 : H)).1 hH
  exact ⟨y, hy⟩

/-- In a group of order `2` any two non-identity elements coincide. -/
lemma eq_of_ne_one_of_card_eq_two (hH : Nat.card H = 2) {c h : H} (hc : c ≠ 1)
    (hh : h ≠ 1) : h = c := by
  obtain ⟨y, _, hy⟩ := (Nat.card_eq_two_iff' (1 : H)).1 hH
  rw [hy h hh, hy c hc]

end OrderTwo

section Coker

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [DiscreteTopology H]

open Classical in
/-- `δ_a ∈ Map(H, A)`: the function with `δ_a(1) = 0` and `δ_a(h) = a` for `h ≠ 1`. -/
def coindDelta (A : DiscMod H) : A.obj.V →+ (coindSeq A).X₂.obj.V where
  toFun a := coindDiscMk A.obj.V (fun h => if h = 1 then 0 else a)
  map_zero' := Subtype.ext (funext fun _ => ite_self (0 : A.obj.V))
  map_add' a b := Subtype.ext (funext fun h => by
    change (if h = 1 then (0 : A.obj.V) else a + b) =
      (if h = 1 then (0 : A.obj.V) else a) + (if h = 1 then (0 : A.obj.V) else b)
    split_ifs <;> simp)

open Classical in
lemma coindDelta_apply (A : DiscMod H) (a : A.obj.V) (h : H) :
    (coindDelta A a).1 h = if h = 1 then 0 else a := rfl

/-- The map `A → C = Map(H, A) / A`, `a ↦ [δ_a]`. -/
def coindCokerMap (A : DiscMod H) : A.obj.V →+ (coindSeq A).X₃.obj.V :=
  ((coindSeq A).g.hom.hom.hom).comp (coindDelta A)

open Classical in
/-- **For `|H| = 2` the cokernel of `A ↪ Map(H, A)` is isomorphic to `A`** as an abelian
group, via `a ↦ [δ_a]`. -/
theorem coindCokerMap_bijective (hH : Nat.card H = 2) (A : DiscMod H) :
    Function.Bijective (coindCokerMap A) := by
  obtain ⟨c, hc⟩ := exists_ne_one_of_card_eq_two hH
  have hS := coindSeq_shortExact A
  have := hS.epi_g
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, fun y => ?_⟩
  · obtain ⟨b, hb⟩ := discMod_exact_apply hS.exact _ ha
    have h1 := congrFun (congrArg Subtype.val hb) 1
    have h2 := congrFun (congrArg Subtype.val hb) c
    change (A.obj.ρ 1).asHom.hom b = (if (1 : H) = 1 then 0 else a) at h1
    change (A.obj.ρ c).asHom.hom b = (if c = 1 then 0 else a) at h2
    simp only [reduceIte] at h1
    simp only [hc, reduceIte] at h2
    simp only [Action.ρ_one, End.one_asHom] at h1
    have hb0 : b = 0 := h1
    rw [hb0, map_zero] at h2
    exact h2.symm
  · obtain ⟨m, rfl⟩ := discMod_surjective_of_epi (coindSeq A).g y
    let x : A.obj.V := m.1 1
    have hm : m = (coindSeq A).f.hom.hom.hom x +
        coindDelta A (m.1 c - (A.obj.ρ c).asHom.hom x) := by
      apply Subtype.ext
      funext h
      change m.1 h = (A.obj.ρ h).asHom.hom x +
        (if h = 1 then 0 else m.1 c - (A.obj.ρ c).asHom.hom x)
      by_cases hh : h = 1
      · subst hh
        simp only [reduceIte, add_zero]
        simp only [Action.ρ_one, End.one_asHom]
        rfl
      · simp only [hh, reduceIte]
        rw [eq_of_ne_one_of_card_eq_two hH hc hh]
        abel
    refine ⟨m.1 c - (A.obj.ρ c).asHom.hom x, ?_⟩
    change (coindSeq A).g.hom.hom.hom (coindDelta A _) = (coindSeq A).g.hom.hom.hom m
    conv_rhs => rw [hm]
    rw [map_add, discMod_comp_apply, zero_add]

/-- The isomorphism `A ≃ C` of abelian groups (`|H| = 2`). -/
def coindCokerEquiv (hH : Nat.card H = 2) (A : DiscMod H) :
    A.obj.V ≃+ (coindSeq A).X₃.obj.V :=
  AddEquiv.ofBijective (coindCokerMap A) (coindCokerMap_bijective hH A)

end Coker

section Bounds

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- The injective homomorphism `H⁰(H, M) = Hom(ℤ, M) ↪ M`, `φ ↦ φ(1)`. -/
def extZeroEval [HasExt.{w'} (DiscMod H)] (M : DiscMod H) :
    Ext.{w'} (trivialZDisc H) M 0 →+ M.obj.V :=
  (invariants M.obj ⊤).subtype.comp
    ((homTrivialEquivInvariants (G := H) (show DiscreteGMod H from M)).toAddMonoidHom.comp
      (Ext.addEquiv₀ (X := trivialZDisc H) (Y := M)).toAddMonoidHom)

lemma extZeroEval_injective [HasExt.{w'} (DiscMod H)] (M : DiscMod H) :
    Function.Injective (extZeroEval M) :=
  Subtype.val_injective.comp
    ((homTrivialEquivInvariants (G := H) (show DiscreteGMod H from M)).injective.comp
      (Ext.addEquiv₀ (X := trivialZDisc H) (Y := M)).injective)

/-- **`|H⁰(H, A)| ≤ |A|`** for a discrete `H`-module `A` with finite underlying group. -/
theorem ext_zero_card_le [HasExt.{w'} (DiscMod H)] (A : DiscMod H) (hA : Finite A.obj.V) :
    Nat.card (Ext.{w'} (trivialZDisc H) A 0) ≤ Nat.card A.obj.V :=
  Nat.card_le_card_of_injective _ (extZeroEval_injective A)

variable [DiscreteTopology H] [Finite H]

omit [DiscreteTopology H] in
/-- The cokernel `C` of `A ↪ Map(H, A)` is finite when `A` is. -/
lemma coindSeq_X₃_finite (A : DiscMod H) (hA : Finite A.obj.V) :
    Finite (coindSeq A).X₃.obj.V := by
  have := (coindSeq_shortExact A).epi_g
  have : Finite (coindSeq A).X₂.obj.V := coindDisc_finite (H := H) A.obj.V hA
  exact Finite.of_surjective _ (discMod_surjective_of_epi (coindSeq A).g)

/-- **`|H^{q}(H, A)| ≤ |A[2]|` for every `q ≥ 1`**, for a discrete group `H` of order `2`
and a discrete `H`-module `A` with finite underlying group. Degree one: `H⁰(C) ↠ H¹(A)`,
`H¹(A)` is killed by `2`, and `H⁰(C) ↪ C ≅ A`. Degree `q + 1`: `H^q(C) ↠ H^{q+1}(A)` and
induction, with `C ≅ A` as groups. -/
theorem ext_succ_card_le_two_torsion [HasExt.{w'} (DiscMod H)] (hH : Nat.card H = 2)
    (k : ℕ) : ∀ (A : DiscMod H), Finite A.obj.V →
      Nat.card (Ext.{w'} (trivialZDisc H) A (k + 1)) ≤ Nat.card {a : A.obj.V // 2 • a = 0} := by
  induction k with
  | zero =>
    intro A hA
    have hS := coindSeq_shortExact A
    have hC := coindSeq_X₃_finite A hA
    have := ext_zero_finite (H := H) (coindSeq A).X₃ hC
    have hsurj : Function.Surjective
        (Ext.postcomp hS.extClass (trivialZDisc H) (zero_add 1)) := fun x =>
      Ext.covariant_sequence_exact₁ (trivialZDisc H) hS x
        (ext_coindDisc_eq_zero (H := H) 0 A.obj.V _) (zero_add 1)
    have h2 : ∀ x : Ext.{w'} (trivialZDisc H) A (0 + 1), 2 • x = 0 := by
      rw [← hH]
      exact ext_nsmul_card_eq_zero 0 A
    calc Nat.card (Ext.{w'} (trivialZDisc H) A (0 + 1))
        ≤ Nat.card {b : Ext.{w'} (trivialZDisc H) (coindSeq A).X₃ 0 // 2 • b = 0} :=
          card_le_two_torsion_of_surjective _ hsurj h2
      _ ≤ Nat.card {v : (coindSeq A).X₃.obj.V // 2 • v = 0} :=
          card_two_torsion_le_of_injective _ (extZeroEval_injective _)
      _ = Nat.card {a : A.obj.V // 2 • a = 0} :=
          (card_two_torsion_congr (coindCokerEquiv hH A)).symm
  | succ k ih =>
    intro A hA
    have hS := coindSeq_shortExact A
    have hC := coindSeq_X₃_finite A hA
    have := ext_finite (H := H) (k + 1) (coindSeq A).X₃ hC
    have hsurj : Function.Surjective
        (fun x₃ : Ext.{w'} (trivialZDisc H) (coindSeq A).X₃ (k + 1) =>
          x₃.comp hS.extClass (rfl : k + 1 + 1 = k + 2)) := fun x =>
      Ext.covariant_sequence_exact₁ (trivialZDisc H) hS x
        (ext_coindDisc_eq_zero (H := H) (k + 1) A.obj.V _) rfl
    calc Nat.card (Ext.{w'} (trivialZDisc H) A (k + 1 + 1))
        ≤ Nat.card (Ext.{w'} (trivialZDisc H) (coindSeq A).X₃ (k + 1)) :=
          Nat.card_le_card_of_surjective _ hsurj
      _ ≤ Nat.card {v : (coindSeq A).X₃.obj.V // 2 • v = 0} := ih _ hC
      _ = Nat.card {a : A.obj.V // 2 • a = 0} :=
          (card_two_torsion_congr (coindCokerEquiv hH A)).symm

/-- **`|H¹(H, A)| ≤ |A[2]|`** for `|H| = 2` and finite `A`. -/
theorem ext_one_card_le_two_torsion [HasExt.{w'} (DiscMod H)] (hH : Nat.card H = 2)
    (A : DiscMod H) (hA : Finite A.obj.V) :
    Nat.card (Ext.{w'} (trivialZDisc H) A 1) ≤ Nat.card {a : A.obj.V // 2 • a = 0} :=
  ext_succ_card_le_two_torsion hH 0 A hA

/-- **`|H²(H, A)| ≤ |A[2]|`** for `|H| = 2` and finite `A`. -/
theorem ext_two_card_le_two_torsion [HasExt.{w'} (DiscMod H)] (hH : Nat.card H = 2)
    (A : DiscMod H) (hA : Finite A.obj.V) :
    Nat.card (Ext.{w'} (trivialZDisc H) A 2) ≤ Nat.card {a : A.obj.V // 2 • a = 0} :=
  ext_succ_card_le_two_torsion hH 1 A hA

/-- Derived-functor form: `|H^q(H, A)| ≤ |A[2]|` for `q ≥ 1`, `|H| = 2`, finite `A`. -/
theorem groupCoh_card_le_two_torsion [HasDerivedCategory.{w'} AddCommGrpCat.{u}]
    (hH : Nat.card H = 2) (A : DiscMod H) (hA : Finite A.obj.V) (q : ℤ) (hq : 1 ≤ q) :
    Nat.card (groupCoh H q A) ≤ Nat.card {a : A.obj.V // 2 • a = 0} := by
  let := hasExt_discMod H
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, q = ((k + 1 : ℕ) : ℤ) := ⟨q.toNat - 1, by omega⟩
  rw [← Nat.card_congr (groupCohExtEquiv H A (k + 1)).toEquiv]
  exact ext_succ_card_le_two_torsion hH k A hA

end Bounds

section RealPlace

/-- **Real place**: `|H^q(Gal(ℂ/ℝ), A)| ≤ |A[2]|` for `q ≥ 1` and finite `A` (`Ext` form). -/
theorem complexAut_ext_card_le_two_torsion [HasExt.{w'} (DiscMod (ℂ ≃ₐ[ℝ] ℂ))]
    (A : DiscMod (ℂ ≃ₐ[ℝ] ℂ)) (hA : Finite A.obj.V) (k : ℕ) :
    Nat.card (Ext.{w'} (trivialZDisc (ℂ ≃ₐ[ℝ] ℂ)) A (k + 1)) ≤
      Nat.card {a : A.obj.V // 2 • a = 0} :=
  haveI := complexAut_discreteTopology
  haveI := complexAut_finite
  ext_succ_card_le_two_torsion complexAut_card k A hA

/-- **Real place**, derived-functor form: `|H^q(Gal(ℂ/ℝ), A)| ≤ |A[2]|` for `q ≥ 1`. -/
theorem complexAut_groupCoh_card_le_two_torsion [HasDerivedCategory.{w'} AddCommGrpCat.{0}]
    (A : DiscMod (ℂ ≃ₐ[ℝ] ℂ)) (hA : Finite A.obj.V) (q : ℤ) (hq : 1 ≤ q) :
    Nat.card (groupCoh (ℂ ≃ₐ[ℝ] ℂ) q A) ≤ Nat.card {a : A.obj.V // 2 • a = 0} :=
  haveI := complexAut_discreteTopology
  haveI := complexAut_finite
  groupCoh_card_le_two_torsion complexAut_card A hA q hq

end RealPlace

end ZInQ.Contrib.GaloisPT
