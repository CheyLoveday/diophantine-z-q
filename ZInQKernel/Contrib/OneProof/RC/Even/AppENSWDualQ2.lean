import ZInQKernel.Contrib.OneProof.RC.Even.AppEMuDisc
import ZInQKernel.Contrib.OneProof.RC.Even.AppEContCohExt

/-!
# Appendix E, local duality at `2`: the cited row `NSWDualQ2` and its Lean companions

Write `Ω` for the algebraic closure `katoLCOmega2` of `ℚ₂` and `G₂ = Gal(Ω/ℚ₂)`. For a discrete
`G₂`-module `A`, `H²(G₂, A)` is the continuous cohomology of `A` (homogeneous continuous cochains,
`continuousCohomology 2`), and `μ` is the module `muDisc` of all roots of unity of `Ω`.

The row `NSWDualQ2` records local Tate duality at `ℚ₂` in the form printed in Neukirch–Schmidt–
Wingberg, *Cohomology of Number Fields*, 2nd ed., for finite modules (an existence weakening of the
printed statement). The Lean companions transport it to `μ` and derive finiteness of `H²`.

PROVED (from the row where stated):
* `nswDualQ2_mu` — the duality with values in `μ`, natural in `A`;
* `finite_hom_muDisc` — `Hom_{G₂}(A, μ)` is finite for finite `A`;
* `finite_of_finite_characters` — an abelian group with finitely many characters into `ℚ/ℤ` is finite;
* `continuousCohomology_two_finite` — `H²(G₂, A)` is finite for finite `A`.
-/

namespace ZInQ.Manuscript.RC.Even.LocDual

open CategoryTheory ZInQ.Contrib.HochschildSerre ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Manuscript.RC.Even.AppE

section Generic

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- `H²(G, A)`, the continuous cohomology of a discrete `G`-module, as a type (generic `G`). -/
abbrev contH2 (A : DiscMod G) : Type := continuousCohomology 2 ((discModToTopRep G).obj A)

/-- The map `H²(f)` (generic `G`), with the source representation given explicitly. -/
noncomputable def contH2Map {A B : DiscMod G} (f : A ⟶ B) : contH2 G A →+ contH2 G B :=
  AddMonoidHom.mk' (fun x => ContinuousCohomology.map (X := (discModToTopRep G).obj A)
      (Y := (discModToTopRep G).obj B) (ContinuousMonoidHom.id G) ((discModToTopRep G).map f) 2 x)
    (fun x y => map_add (ConcreteCategory.hom (ContinuousCohomology.map
      (X := (discModToTopRep G).obj A) (Y := (discModToTopRep G).obj B) (ContinuousMonoidHom.id G)
      ((discModToTopRep G).map f) 2)) x y)

theorem contH2Map_apply {A B : DiscMod G} (f : A ⟶ B) (x : contH2 G A) :
    contH2Map G f x = ContinuousCohomology.map (X := (discModToTopRep G).obj A)
      (Y := (discModToTopRep G).obj B) (ContinuousMonoidHom.id G) ((discModToTopRep G).map f) 2 x :=
  rfl

end Generic

/-- `H²(G₂, A)`, the continuous cohomology of the discrete `G₂`-module `A`, as a type. -/
abbrev locH2 (A : DiscMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) : Type :=
  contH2 (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) A

/-- The map `H²(f) : H²(G₂, A) → H²(G₂, B)` induced by `f : A ⟶ B`. -/
noncomputable abbrev locH2Map {A B : DiscMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)} (f : A ⟶ B) :
    locH2 A →+ locH2 B :=
  contH2Map (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) f

/-- **NSW local duality at `ℚ₂`, for finite modules** (cited row: a published statement, with an
existence weakening).

Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*, 2nd ed. (the authors' corrected
electronic edition 2.3):
* p. 379, at `K = k = ℚ₂`: the dualizing module `D′` "is characterized by a functorial isomorphism
  H²(K, A)^* ≅ Hom_{G_K}(A, D′) for A ∈ Mod_t(G_k)"; the passage refers to Chapter III, §4 for the
  proof ("see III §4");
* (7.2.4), p. 380: "The G_k-module D′ is canonically isomorphic to the G_k-module μ of all roots
  of unity in k̄";
* (7.1.8), p. 376, statement (i): cd_p(k) = 2 for p ≠ char(k); so `H²` is the top degree.

Reading: `k̄ = Ω`; `H²` is continuous cohomology with homogeneous continuous cochains; `(−)^*` is
`Hom(−, ℚ/ℤ)` with `ℚ/ℤ = AddCircle (1 : ℚ)`; the statement is asserted for finite `A` only, and
the dualizing module, the isomorphism with `μ` and the duality isomorphisms are asserted to exist.
Functoriality: for `f : A ⟶ B` the dual of `H²(f) : H²(A) → H²(B)` goes `H²(B)^* → H²(A)^*`, and
corresponds to `Hom(B, D) → Hom(A, D)`, `g ↦ f ≫ g`. -/
def NSWDualQ2 : Prop :=
  ∃ (D : DiscMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) (_ : D ≅ muDisc)
    (φ : ∀ A : DiscMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2), Finite A.obj.V →
      ((locH2 A →+ AddCircle (1 : ℚ)) ≃+ (A ⟶ D))),
    ∀ (A B : DiscMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) (hA : Finite A.obj.V)
      (hB : Finite B.obj.V) (f : A ⟶ B) (ξ : locH2 B →+ AddCircle (1 : ℚ)),
      φ A hA (ξ.comp (locH2Map f)) = f ≫ φ B hB ξ

/-- Postcomposition with an isomorphism `D ≅ D'`, as an additive equivalence of hom groups. -/
noncomputable def homCongrRight {A D D' : DiscMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)}
    (e : D ≅ D') : (A ⟶ D) ≃+ (A ⟶ D') where
  toFun g := g ≫ e.hom
  invFun g := g ≫ e.inv
  left_inv g := by simp
  right_inv g := by simp
  map_add' g g' := Preadditive.add_comp _ _ _ _ _ _

/-- **The duality with values in `μ`, natural in `A`** (PROVED from `NSWDualQ2`). -/
theorem nswDualQ2_mu (h : NSWDualQ2) :
    ∃ φ : ∀ A : DiscMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2), Finite A.obj.V →
        ((locH2 A →+ AddCircle (1 : ℚ)) ≃+ (A ⟶ muDisc)),
      ∀ (A B : DiscMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) (hA : Finite A.obj.V)
        (hB : Finite B.obj.V) (f : A ⟶ B) (ξ : locH2 B →+ AddCircle (1 : ℚ)),
        φ A hA (ξ.comp (locH2Map f)) = f ≫ φ B hB ξ := by
  obtain ⟨D, e, φ, hφ⟩ := h
  refine ⟨fun A hA => (φ A hA).trans (homCongrRight e), ?_⟩
  intro A B hA hB f ξ
  change φ A hA (ξ.comp (locH2Map f)) ≫ e.hom = f ≫ (φ B hB ξ ≫ e.hom)
  rw [hφ A B hA hB f ξ, Category.assoc]

/-- Membership in the `n`-torsion of `μ`, as a power condition in `Ω` (PROVED). -/
theorem mem_torsionBy_iff_pow (n : ℕ) (z : muDisc.obj.V) :
    z ∈ Submodule.torsionBy ℤ (muDisc.obj.V) (n : ℤ) ↔ muVal z ^ n = 1 := by
  rw [Submodule.mem_torsionBy_iff, natCast_zsmul, ← muVal_injective.eq_iff, muVal_nsmul, muVal_zero]

/-- The `n`-torsion of `μ` is finite for `n ≠ 0` (PROVED: it embeds in the `n`-th roots of unity). -/
theorem finite_torsionBy_muDisc (n : ℕ) [NeZero n] :
    Finite ↥(Submodule.torsionBy ℤ (muDisc.obj.V) (n : ℤ)) := by
  refine Finite.of_injective (β := rootsOfUnity n katoLCOmega2)
    (fun z => ⟨muUnit z.1, (mem_rootsOfUnity _ _).mpr (by
      rw [← Units.val_eq_one, Units.val_pow_eq_pow_val, muUnit_val]
      exact (mem_torsionBy_iff_pow n z.1).mp z.2)⟩) ?_
  intro z w hzw
  exact Subtype.ext (muVal_injective (congrArg (fun ζ : rootsOfUnity n katoLCOmega2 =>
    ((ζ : katoLCOmega2ˣ) : katoLCOmega2)) hzw))

/-- **`Hom_{G₂}(A, μ)` is finite for finite `A`** (PROVED: every value is killed by `#A`). -/
theorem finite_hom_muDisc (A : DiscMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) [Finite A.obj.V] :
    Finite (A ⟶ muDisc) := by
  have hn : NeZero (Nat.card A.obj.V) := ⟨Nat.card_pos.ne'⟩
  have := finite_torsionBy_muDisc (Nat.card A.obj.V)
  refine Finite.of_injective
    (β := A.obj.V → ↥(Submodule.torsionBy ℤ (muDisc.obj.V) (Nat.card A.obj.V : ℤ)))
    (fun f a => ⟨AddCommGrpCat.Hom.hom f.hom.hom a, by
      rw [Submodule.mem_torsionBy_iff, natCast_zsmul, ← map_nsmul, card_nsmul_eq_zero', map_zero]⟩) ?_
  intro f g hfg
  ext a
  exact congrArg Subtype.val (congrFun hfg a)

/-- **An abelian group with finitely many `ℚ/ℤ`-characters is finite** (PROVED: the characters
separate points, and a finite character group of order `m` forces `m • H = 0`). -/
theorem finite_of_finite_characters {H : Type} [AddCommGroup H]
    (hfin : Finite (H →+ AddCircle (1 : ℚ))) : Finite H := by
  set m := Nat.card (H →+ AddCircle (1 : ℚ)) with hm_def
  have hm : 0 < m := Nat.card_pos
  have hkill : ∀ x : H, m • x = 0 := by
    intro x
    apply CharacterModule.eq_zero_of_character_apply
    intro c
    change (show H →+ AddCircle (1 : ℚ) from c) (m • x) = 0
    rw [map_nsmul, ← AddMonoidHom.nsmul_apply, card_nsmul_eq_zero', AddMonoidHom.zero_apply]
  have htor : Finite ↥{u : AddCircle (1 : ℚ) | m • u = 0} := (AddCircle.finite_torsion 1 hm).to_subtype
  refine Finite.of_injective (β := (H →+ AddCircle (1 : ℚ)) → ↥{u : AddCircle (1 : ℚ) | m • u = 0})
    (fun x c => ⟨c x, by
      change m • c x = 0
      rw [← map_nsmul, hkill x, map_zero]⟩) ?_
  intro x y hxy
  rw [← sub_eq_zero]
  apply CharacterModule.eq_zero_of_character_apply
  intro c
  change (show H →+ AddCircle (1 : ℚ) from c) (x - y) = 0
  rw [map_sub, sub_eq_zero]
  exact congrArg Subtype.val (congrFun hxy c)

/-- **`H²(G₂, A)` is finite for finite `A`** (PROVED from `NSWDualQ2`: its character group is
`Hom_{G₂}(A, μ)`, which is finite). -/
theorem continuousCohomology_two_finite (h : NSWDualQ2)
    (A : DiscMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) [hA : Finite A.obj.V] :
    Finite (locH2 A) := by
  obtain ⟨φ, -⟩ := nswDualQ2_mu h
  have := finite_hom_muDisc A
  exact finite_of_finite_characters (Finite.of_equiv _ (φ A hA).symm.toEquiv)

end ZInQ.Manuscript.RC.Even.LocDual
