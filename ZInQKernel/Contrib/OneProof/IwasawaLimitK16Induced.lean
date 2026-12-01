import ZInQKernel.Contrib.OneProof.IwasawaLimitK16Additive
import ZInQKernel.Contrib.OneProof.IwasawaLimitLambda
import ZInQKernel.Contrib.OneProof.K16IwasawaGlueAssembly

/-!
# Lane L3, edition 3: the one-field induced-coefficient limit, `Λ`-linearly

Setting: one number field `K`, `U = Spec 𝓞_K[1/(2M)]`, `Y = Spec 𝓞_K[1/2]`,
`j = katoFullOpen K M`. An inverse system of coefficient sheaves `X n` on `U` with transitions
`τ n : X (n+1) ⟶ X n` (for the manuscript `X n = T/2ⁿ ⊗ ℤ/2ⁿ[Γ_n](κ⁻¹)`), rings `O n` with
`ρ n : O (n+1) →+* O n` (the group rings), and actions `act n : O n →+* End (X n)` by sheaf
endomorphisms compatible with the transitions (`IsCompatAction`). `Λ = lim O n` is
`seqRingLim ρ`.

## Part 1: the canonical degree-two ladder (primary theorem)

* `katoK16Induced_lim_exact`: the `Λ`-linear limit sequence
  `lim H²(Y, j_* X n) ⟶ lim H²(U, X n) ⟶ lim H²(loc)` of the canonical ladder
  (`katoK16Ladder`, additive by `IwasawaLimitK16Additive.lean`) is exact. Hypotheses:
  `FinitenessLiterature` (lane L1, used through the glue's `katoK16Glue_finite_H2`, i.e.
  `directImage` at `q = 2` and the `RΓ`/`Sheaf.H` bridge), `IsFiniteLocallyConstantTwoPower (X n)`,
  and each `X n` killed by a positive integer.
* `katoK16Induced_lim_exact_atPrime`: the same after base change to `(Λ[1/2])_𝔭`.

## Part 2: the lift for the glue lane

The glue lane's levels `etaleK16GlueLevel j (X n)` contain the cofiber terms `H^q(RΓ(Y, B_n))`
for chosen cofibers `B_n`. The cofiber map completing a map of localization triangles is unique
(`k16GlueConeMap_unique`): two completions differ by a map `j_* F[0][1] ⟶ B'`, which vanishes
for t-structure reasons (`B'` is `≥ 1`, `j_* F[0][1]` is `≤ -1`). Hence the chosen cofibers form
an additive functor (`k16ConeFunctor`), all six terms of the glue levels are additive functors of
the coefficient sheaf (`k16TermJ`, `k16TermF`, `k16TermC`), and the five maps are natural
transformations (`k16F₁Nat`, `k16Pi₁Nat`, `k16DeltaNat`, `k16F₂Nat`, `k16C₂Nat`). This gives
* `katoK16LamTower`: a `Λ`-linear `K16Tower` whose levels are the glue levels with `Λ` acting
  through `O n` by coefficient endomorphisms and whose transitions are induced by `τ`;
* `katoK16LamUnderlying`: its levelwise identification (`K16LESUnderlying`, identity maps) with
  `katoK16GlueCoeffLES K M X`;
* `katoK16Lam_iwasawa_exact`: the glue's `katoK16Glue_iwasawa_exact_of_lift` for this tower.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open NumberField
open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.K16Finiteness

noncomputable section

namespace ZInQ.Manuscript.RC.IwasawaLimit

universe u

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

section Ladder

variable (K : Type u) [Field K] [NumberField K] {M : ℕ} [NeZero M]

/-- The canonical K16 sequence is exact at every torsion coefficient sheaf. -/
theorem k16Ladder_level_exact (F : EtaleAb (k16U K M)) (N : ℕ) (hN : 0 < N)
    (hF : N • 𝟙 F = 0) :
    Function.Exact ((katoK16GlobalNat K (M := M)).app F).hom
      ((katoK16LocalNat K (M := M)).app F).hom := by
  obtain ⟨_, hex⟩ := katoK16_H2_exact_canonical K F N hN hF
  have h := (ShortComplex.ab_exact_iff_function_exact _).mp hex
  intro y
  exact h y

variable {O : ℕ → Type u} [∀ n, CommRing (O n)] {ρ : ∀ n, O (n + 1) →+* O n}
  {X : ℕ → EtaleAb (k16U K M)} {τ : ∀ n, X (n + 1) ⟶ X n} {act : ∀ n, O n →+* End (X n)}

/-- Levelwise exactness for torsion coefficients. -/
theorem k16Ladder_levels_exact (htors : ∀ n, ∃ N, 0 < N ∧ N • 𝟙 (X n) = 0) (n : ℕ) :
    Function.Exact ((katoK16GlobalNat K (M := M)).app (X n)).hom
      ((katoK16LocalNat K (M := M)).app (X n)).hom :=
  (htors n).elim fun N hN => k16Ladder_level_exact K (X n) N hN.1 hN.2

/-- Levelwise finiteness of `H²(Y, j_* X n)` from `FinitenessLiterature`. -/
theorem k16Ladder_levels_finite (hL : FinitenessLiterature.{u})
    (hloc : ∀ n, IsFiniteLocallyConstantTwoPower (X n)) (n : ℕ) :
    Finite ((katoK16H2Y K (M := M)).obj (X n)) := by
  have h := katoK16Glue_finite_H2 hL K M (NeZero.ne M) (X n) (hloc n)
  exact h

/-- **The one-field induced-coefficient limit (primary theorem).** -/
theorem katoK16Induced_lim_exact (hL : FinitenessLiterature.{u})
    (hc : IsCompatAction ρ X τ act) (htors : ∀ n, ∃ N, 0 < N ∧ N • 𝟙 (X n) = 0)
    (hloc : ∀ n, IsFiniteLocallyConstantTwoPower (X n)) :
    Function.Exact (lamLimMap hc (katoK16GlobalNat K (M := M)))
      (lamLimMap hc (katoK16LocalNat K (M := M))) :=
  lam_lim_exact hc (katoK16GlobalNat K (M := M)) (katoK16LocalNat K (M := M))
    (k16Ladder_levels_exact K htors) (k16Ladder_levels_finite K hL hloc)

/-- **The same after base change to `(Λ[1/2])_𝔭`.** -/
theorem katoK16Induced_lim_exact_atPrime (hL : FinitenessLiterature.{u})
    (hc : IsCompatAction ρ X τ act) (htors : ∀ n, ∃ N, 0 < N ∧ N • 𝟙 (X n) = 0)
    (hloc : ∀ n, IsFiniteLocallyConstantTwoPower (X n))
    (𝔭 : Ideal (Localization.Away (2 : seqRingLim ρ))) [𝔭.IsPrime] :
    Function.Exact
      ((lamLimMap hc (katoK16GlobalNat K (M := M))).baseChange (Localization.AtPrime 𝔭))
      ((lamLimMap hc (katoK16LocalNat K (M := M))).baseChange (Localization.AtPrime 𝔭)) :=
  @baseChange_exact_of_flat (seqRingLim ρ) _ (Localization.AtPrime 𝔭) _ _
    (flat_atPrime_away _ 2 𝔭) _ _ _ _ _ _ _ _ _ _ _
    (katoK16Induced_lim_exact K hL hc htors hloc)

end Ladder

section Cone

variable {Xs Ys : Scheme.{u}} (j : Xs ⟶ Ys) [IsOpenImmersion j]

/-- `j_* F[0][1]` is `≤ -1` in `D⁺(Y)`. -/
theorem k16DegreeZeroShift_isLE (G : EtaleAb Ys) :
    DerivedCategory.Plus.TStructure.t.IsLE
      ((DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero Ys G))⟦(1 : ℤ)⟧) (-1) := by
  have h1 : DerivedCategory.TStructure.t.IsLE
      ((CochainComplex.Plus.ι (EtaleAb Ys) ⋙ DerivedCategory.Q).obj
        (etaleSheafInDegreeZero Ys G)) 0 := by
    change DerivedCategory.TStructure.t.IsLE
      (DerivedCategory.Q.obj ((CochainComplex.singleFunctor (EtaleAb Ys) 0).obj G)) 0
    infer_instance
  have h2 : DerivedCategory.TStructure.t.IsLE
      (DerivedCategory.Plus.ι.obj (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero Ys G))) 0 :=
    DerivedCategory.TStructure.t.isLE_of_iso
      ((DerivedCategory.Plus.QCompιIso (EtaleAb Ys)).app _).symm 0
  have h3 : DerivedCategory.Plus.TStructure.t.IsLE
      (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero Ys G)) 0 :=
    (DerivedCategory.Plus.isLE_ι_obj_iff _ 0).mp h2
  exact DerivedCategory.Plus.TStructure.t.isLE_shift _ 0 1 (-1) (by norm_num)

omit [IsOpenImmersion j] in
/-- **Uniqueness of the cofiber map.** Two maps of chosen cofibers completing the map of
localization triangles induced by `α` coincide. -/
theorem k16GlueConeMap_unique {F G : EtaleAb Xs} (α : F ⟶ G)
    (c c' : etaleK16GlueCone j F ⟶ etaleK16GlueCone j G)
    (hc : etaleK16GlueConeG j F ≫ c = (etaleDerivedDirectImage j).map
      (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap Xs α)) ≫ etaleK16GlueConeG j G)
    (hc' : etaleK16GlueConeG j F ≫ c' = (etaleDerivedDirectImage j).map
      (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap Xs α)) ≫ etaleK16GlueConeG j G) :
    c = c' := by
  have h0 : (Triangle.mk (etaleLocalizationArrow j F) (etaleK16GlueConeG j F)
      (etaleK16GlueConeH j F)).mor₂ ≫ (c - c') = 0 := by
    simp only [Triangle.mk_mor₂, Preadditive.comp_sub, hc, hc', sub_self]
  obtain ⟨φ, hφ⟩ := Triangle.yoneda_exact₃ _ (etaleK16GlueCone_distinguished j F) (c - c') h0
  have hGE : DerivedCategory.Plus.TStructure.t.IsGE (etaleK16GlueCone j G) 1 :=
    plus_isGE_one_of_homology_isZero _
      (etaleLocalizationCofiber_homology j G _ _ (etaleK16GlueCone_distinguished j G)).1
  have hφ0 : φ = 0 := DerivedCategory.Plus.TStructure.t.zero_of_isLE_of_isGE φ (-1) 1
    (by norm_num) (k16DegreeZeroShift_isLE _) hGE
  rw [← sub_eq_zero, hφ, hφ0, comp_zero]

omit [IsOpenImmersion j] in
theorem k16GlueConeMap_spec {F G : EtaleAb Xs} (α : F ⟶ G) :
    etaleK16GlueConeG j F ≫ etaleK16GlueConeMap j α = (etaleDerivedDirectImage j).map
      (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap Xs α)) ≫ etaleK16GlueConeG j G :=
  (etaleLocalizationTriangle_exists_hom j α _ _ _ _ (etaleK16GlueCone_distinguished j F)
    (etaleK16GlueCone_distinguished j G)).choose_spec.1

instance k16DerivedDirectImage_additive : (etaleDerivedDirectImage j).Additive := by
  unfold etaleDerivedDirectImage
  infer_instance

/-- `F ↦ Rj_* F[0]`. -/
abbrev k16RjFunctor : EtaleAb Xs ⥤ DerivedCategory.Plus (EtaleAb Ys) :=
  etaleK16DegreeZeroFunctor Xs ⋙ DerivedCategory.Plus.Q ⋙ etaleDerivedDirectImage j

/-- **The chosen cofibers form a functor.** -/
def k16ConeFunctor : EtaleAb Xs ⥤ DerivedCategory.Plus (EtaleAb Ys) where
  obj F := etaleK16GlueCone j F
  map α := etaleK16GlueConeMap j α
  map_id F := k16GlueConeMap_unique j (𝟙 F) _ _ (k16GlueConeMap_spec j (𝟙 F)) (by
    rw [Category.comp_id]
    exact (Category.id_comp _).symm.trans
      (congrArg (· ≫ etaleK16GlueConeG j F) ((k16RjFunctor j).map_id F).symm))
  map_comp α β := k16GlueConeMap_unique j (α ≫ β) _ _ (k16GlueConeMap_spec j (α ≫ β)) (by
    rw [← Category.assoc, k16GlueConeMap_spec j α, Category.assoc, k16GlueConeMap_spec j β,
      ← Category.assoc]
    exact congrArg (· ≫ etaleK16GlueConeG j _) ((k16RjFunctor j).map_comp α β).symm)

instance k16ConeFunctor_additive : (k16ConeFunctor j).Additive where
  map_add {F G α β} := k16GlueConeMap_unique j (α + β) _ _ (k16GlueConeMap_spec j (α + β)) (by
    change etaleK16GlueConeG j F ≫ (etaleK16GlueConeMap j α + etaleK16GlueConeMap j β) = _
    rw [Preadditive.comp_add, k16GlueConeMap_spec j α, k16GlueConeMap_spec j β,
      ← Preadditive.add_comp]
    exact congrArg (· ≫ etaleK16GlueConeG j G) ((k16RjFunctor j).map_add).symm)

/-- `F ↦ H^q(RΓ(Y, j_* F[0]))`. -/
abbrev k16TermJ (q : ℤ) : EtaleAb Xs ⥤ AddCommGrpCat.{u} :=
  etaleDirectImage j AddCommGrpCat.{u} ⋙ etaleK16DegreeZeroFunctor Ys ⋙ DerivedCategory.Plus.Q ⋙
    (etaleGamma Ys).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι ⋙
      DerivedCategory.homologyFunctor AddCommGrpCat.{u} q

/-- `F ↦ H^q(RΓ(X, F[0]))`. -/
abbrev k16TermF (q : ℤ) : EtaleAb Xs ⥤ AddCommGrpCat.{u} :=
  etaleK16DegreeZeroFunctor Xs ⋙ DerivedCategory.Plus.Q ⋙
    (etaleGamma Xs).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι ⋙
      DerivedCategory.homologyFunctor AddCommGrpCat.{u} q

/-- `F ↦ H^q(RΓ(Y, B_F))` for the chosen cofiber `B_F`. -/
abbrev k16TermC (q : ℤ) : EtaleAb Xs ⥤ AddCommGrpCat.{u} :=
  k16ConeFunctor j ⋙ (etaleGamma Ys).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι ⋙
    DerivedCategory.homologyFunctor AddCommGrpCat.{u} q

theorem k16GlueZMap_square_inv {A B C D : AddCommGrpCat.{u}} {a : A ⟶ B} {b : B ⟶ D}
    {c : A ⟶ C} {d : C ⟶ D} (h : k16GlueZMap a ≫ k16GlueZMap b = k16GlueZMap c ≫ k16GlueZMap d) :
    a ≫ b = c ≫ d := by
  ext x
  have := congrArg (fun φ => φ.hom x) h
  exact this

/-- `f₁, f₂` as natural transformations. -/
def k16FNat (q : ℤ) : k16TermJ j q ⟶ k16TermF (Xs := Xs) q where
  app F := (DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map
    ((DerivedCategory.Plus.ι (C := AddCommGrpCat.{u})).map (etaleK16GlobalArrow j F))
  naturality {F G} α :=
    ((etaleK16Glue_squares j α _ _ _ _ (etaleK16GlueConeMap j α) (k16GlueConeMap_spec j α)
      (etaleLocalizationTriangle_exists_hom j α _ _ _ _ (etaleK16GlueCone_distinguished j F)
        (etaleK16GlueCone_distinguished j G)).choose_spec.2).1 q).symm

/-- `π₁, c₂` as natural transformations. -/
def k16PiNat (q : ℤ) : k16TermF (Xs := Xs) q ⟶ k16TermC j q where
  app F := (DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map
    (etaleGlobalLocalizationTriangleD j F (etaleK16GlueConeG j F) (etaleK16GlueConeH j F)).mor₂
  naturality {F G} α :=
    ((etaleK16Glue_squares j α _ _ _ _ (etaleK16GlueConeMap j α) (k16GlueConeMap_spec j α)
      (etaleLocalizationTriangle_exists_hom j α _ _ _ _ (etaleK16GlueCone_distinguished j F)
        (etaleK16GlueCone_distinguished j G)).choose_spec.2).2.1 q).symm

/-- `δ` as a natural transformation. -/
def k16DeltaNat : k16TermC j 1 ⟶ k16TermJ j 2 where
  app F := DerivedCategory.HomologySequence.δ
    (etaleGlobalLocalizationTriangleD j F (etaleK16GlueConeG j F) (etaleK16GlueConeH j F)) 1 2
  naturality {F G} α :=
    ((etaleK16Glue_squares j α _ _ _ _ (etaleK16GlueConeMap j α) (k16GlueConeMap_spec j α)
      (etaleLocalizationTriangle_exists_hom j α _ _ _ _ (etaleK16GlueCone_distinguished j F)
        (etaleK16GlueCone_distinguished j G)).choose_spec.2).2.2 1 2 rfl).symm

end Cone

section Tower

variable (K : Type u) [Field K] (M : ℕ) {O : ℕ → Type u} [∀ n, CommRing (O n)]
  {ρ : ∀ n, O (n + 1) →+* O n} {X : ℕ → EtaleAb (k16U K M)} {τ : ∀ n, X (n + 1) ⟶ X n}
  {act : ∀ n, O n →+* End (X n)}

/-- The glue level of `X n` as a `Λ`-linear K16 sequence (`Λ` acting through `O n`). -/
def katoK16LamLES (n : ℕ) : K16LES.{u, u} (seqRingLim ρ) where
  Hj1 := lamObj ρ X act (k16TermJ (katoFullOpen K M) 1) n
  Hf1 := lamObj ρ X act (k16TermF (Xs := k16U K M) 1) n
  Hc1 := lamObj ρ X act (k16TermC (katoFullOpen K M) 1) n
  Hj2 := lamObj ρ X act (k16TermJ (katoFullOpen K M) 2) n
  Hf2 := lamObj ρ X act (k16TermF (Xs := k16U K M) 2) n
  Hc2 := lamObj ρ X act (k16TermC (katoFullOpen K M) 2) n
  f₁ := lamMapHom (k16FNat (katoFullOpen K M) 1) n
  π₁ := lamMapHom (k16PiNat (katoFullOpen K M) 1) n
  δ := lamMapHom (k16DeltaNat (katoFullOpen K M)) n
  f₂ := lamMapHom (k16FNat (katoFullOpen K M) 2) n
  c₂ := lamMapHom (k16PiNat (katoFullOpen K M) 2) n

/-- The transition maps, induced by `τ`. -/
def katoK16LamLESHom (hc : IsCompatAction ρ X τ act) (n : ℕ) :
    K16LESHom (katoK16LamLES K M (ρ := ρ) (X := X) (act := act) (n + 1))
      (katoK16LamLES K M (ρ := ρ) (X := X) (act := act) n) where
  hj1 := lamTransHom (H := k16TermJ (katoFullOpen K M) 1) hc n
  hf1 := lamTransHom (H := k16TermF (Xs := k16U K M) 1) hc n
  hc1 := lamTransHom (H := k16TermC (katoFullOpen K M) 1) hc n
  hj2 := lamTransHom (H := k16TermJ (katoFullOpen K M) 2) hc n
  hf2 := lamTransHom (H := k16TermF (Xs := k16U K M) 2) hc n
  hc2 := lamTransHom (H := k16TermC (katoFullOpen K M) 2) hc n
  comm_f₁ := by
    ext x
    exact (lamMap_isSeqHom hc (k16FNat (katoFullOpen K M) 1) n x).symm
  comm_π₁ := by
    ext x
    exact (lamMap_isSeqHom hc (k16PiNat (katoFullOpen K M) 1) n x).symm
  comm_δ := by
    ext x
    exact (lamMap_isSeqHom hc (k16DeltaNat (katoFullOpen K M)) n x).symm
  comm_f₂ := by
    ext x
    exact (lamMap_isSeqHom hc (k16FNat (katoFullOpen K M) 2) n x).symm
  comm_c₂ := by
    ext x
    exact (lamMap_isSeqHom hc (k16PiNat (katoFullOpen K M) 2) n x).symm

/-- The identity map of a `Λ`-linear K16 sequence. -/
def k16LamLESHomId {Λ : Type u} [CommRing Λ] (E : K16LES.{u, u} Λ) : K16LESHom E E where
  hj1 := 𝟙 _
  hf1 := 𝟙 _
  hc1 := 𝟙 _
  hj2 := 𝟙 _
  hf2 := 𝟙 _
  hc2 := 𝟙 _
  comm_f₁ := by rw [Category.comp_id, Category.id_comp]
  comm_π₁ := by rw [Category.comp_id, Category.id_comp]
  comm_δ := by rw [Category.comp_id, Category.id_comp]
  comm_f₂ := by rw [Category.comp_id, Category.id_comp]
  comm_c₂ := by rw [Category.comp_id, Category.id_comp]

/-- **The `Λ`-linear tower of the glue levels** (one base field: `E' = E`, `cor = 𝟙`). -/
def katoK16LamTower (hc : IsCompatAction ρ X τ act) : K16Tower.{u, u} (seqRingLim ρ) where
  E := katoK16LamLES K M (ρ := ρ) (X := X) (act := act)
  E' := katoK16LamLES K M (ρ := ρ) (X := X) (act := act)
  red n := katoK16LamLESHom K M hc n
  cor _ := k16LamLESHomId _

/-- **The levelwise identification with the glue's sequences.** The underlying groups and maps
are literally those of `katoK16GlueCoeffLES K M X`. -/
def katoK16LamUnderlying (hc : IsCompatAction ρ X τ act) (n : ℕ) :
    K16LESUnderlying ((katoK16LamTower K M hc).E n) (katoK16GlueCoeffLES K M X n) where
  eHj1 := AddEquiv.refl _
  eHf1 := AddEquiv.refl _
  eHc1 := AddEquiv.refl _
  eHj2 := AddEquiv.refl _
  eHf2 := AddEquiv.refl _
  eHc2 := AddEquiv.refl _
  comm_f₁ _ := rfl
  comm_π₁ _ := rfl
  comm_f₂ _ := rfl
  comm_c₂ _ := rfl

/-- **The glue's lift theorem for the `Λ`-linear tower.** -/
theorem katoK16Lam_iwasawa_exact [NumberField K] (hL : FinitenessLiterature.{u}) (hM : M ≠ 0)
    (hloc : ∀ n, IsFiniteLocallyConstantTwoPower (X n)) (hc : IsCompatAction ρ X τ act) :
    Function.Injective (katoK16LamTower K M hc).limF₁ ∧
      Function.Exact (katoK16LamTower K M hc).limF₁ (katoK16LamTower K M hc).limPi₁ ∧
      Function.Exact (katoK16LamTower K M hc).limF₂ (katoK16LamTower K M hc).limC₂ :=
  katoK16Glue_iwasawa_exact_of_lift K M X hL hM hloc (katoK16LamTower K M hc)
    (katoK16LamUnderlying K M hc)

end Tower

end ZInQ.Manuscript.RC.IwasawaLimit
