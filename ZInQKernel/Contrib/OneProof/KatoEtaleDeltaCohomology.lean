import ZInQKernel.Contrib.OneProof.KatoDeltaComponent
import ZInQKernel.Contrib.OneProof.KatoEtaleGaloisBridge
import ZInQKernel.Contrib.OneProof.KatoEtaleK16Additive

/-! # The `Δ`-component comparison on sheaves and on the K16 ladder (sign `+1`)

For `M` a discrete `Gal(Ω/ℚ)`-module, `q : Gal(Ω/ℚ) ↠ G_n` and `π₊ := deltaCPi n : G_n ↠ Γ_n`
(kernel `{1, δ}`, `δ` complex conjugation), the coefficient maps `p₊ = deltaCModProj` and
`s₊ = deltaCModNorm` between `M ⊗ ℤ[G_n]` and `M ⊗ ℤ[Γ_n]` (as `galCoindTensor`) give sheaf maps

  `p₊ˢ : galoisSheaf (M ⊗ ℤ[G_n]) ⟶ galoisSheaf (M ⊗ ℤ[Γ_n])`, `s₊ˢ` back, `δˢ` on the source,

with `s₊ˢ ≫ p₊ˢ = 2` and `p₊ˢ ≫ s₊ˢ = 1 + δˢ` (`katoDC_rel_sheaf`); the first sheaf is
`π_{n*}π_n^{-1}(galoisSheaf M)` by `katoGBInducedIsoTower`. The relations pass to every additive
functor, in particular to `H^q(Y, j_*(-))` and `H^q(U, -)` for every `q` (`katoDC_rel_HqY`,
`katoDC_rel_HqU`; `q = 1, 2` are the cases used), and the first K16 map
`H^q(Y, j_*(-)) → H^q(U, -)` commutes with `p₊ˢ`, `s₊ˢ` and `δˢ`
(`katoDC_globalNat_p`, `katoDC_globalNat_s`, `katoDC_globalNat_d`), so the comparison is
compatible with kernels and images of the global K16 map. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.KatoDeltaComponent ZInQ.Manuscript.RC.IwasawaLimit

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

variable (n M : ℕ) [NeZero M]

/-- The discrete topology on `Γ_n` (local instance). -/
local instance katoDCTop : TopologicalSpace (CycGroup n) := ⊥

/-- `Γ_n` is discrete (local instance). -/
local instance katoDCDiscrete : DiscreteTopology (CycGroup n) := ⟨rfl⟩

/-- `L1`'s sheaf functor on `U = Spec ℤ[1/(2M)]`. -/
abbrev katoDCSheaf :
    DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega) ⥤ EtaleAb (katoTowU M) :=
  galoisSheaf (katoGTEtaQ M) katoGTOmega

/-- `p₊ˢ`. -/
abbrev katoDCp (A : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :=
  (katoDCSheaf M).map ((deltaCModProj (katoGBQ n) (deltaCPi n) (katoGBQ_continuous n)).app A)

/-- `s₊ˢ`. -/
abbrev katoDCs (A : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :=
  (katoDCSheaf M).map ((deltaCModNorm (katoGBQ n) (deltaCPi n) (katoGBQ_continuous n)).app A)

/-- `δˢ`. -/
abbrev katoDCd (A : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :=
  (katoDCSheaf M).map ((galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n)
    (deltaCConj n)).app A)

/-- The relations on Galois modules. -/
theorem katoDC_rel_module (A : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    DeltaCRel ((galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) (deltaCConj n)).app A)
      ((deltaCModProj (katoGBQ n) (deltaCPi n) (katoGBQ_continuous n)).app A)
      ((deltaCModNorm (katoGBQ n) (deltaCPi n) (katoGBQ_continuous n)).app A) :=
  deltaCRel_coind_app (katoGBQ n) (katoGBQ_continuous n) (deltaCSetup_level n) A

/-- `L1`'s sheaf functor is additive (local instance). -/
local instance katoDCSheaf_additive : (katoDCSheaf M).Additive := by
  have := (genericAdjunction (katoGTEtaQ M) katoGTOmega).rightAdjoint_preservesLimits
  exact Functor.additive_of_preserves_binary_products _

/-- **The relations on sheaves**: `s₊ˢ ≫ p₊ˢ = 2`, `p₊ˢ ≫ s₊ˢ = 1 + δˢ`, `δˢ ≫ δˢ = 1`. -/
theorem katoDC_rel_sheaf (A : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    DeltaCRel (katoDCd n M A) (katoDCp n M A) (katoDCs n M A) :=
  (katoDC_rel_module n A).map (katoDCSheaf M)

/-- `H^q(Y, j_*(-))` is additive (local instance). -/
local instance katoDCHqY_additive (q : ℕ) : (katoK16HqY ℚ M q).Additive :=
  katoK16HqY_additive ℚ M q

/-- `H^q(U, -)` is additive (local instance). -/
local instance katoDCHqU_additive (q : ℕ) : (katoK16HqU ℚ M q).Additive :=
  katoK16HqU_additive ℚ M q

/-- The relations on `H^q(Y, j_*(-))`, every `q` (in particular `q = 1, 2`). -/
theorem katoDC_rel_HqY (q : ℕ) (A : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    DeltaCRel ((katoK16HqY ℚ M q).map (katoDCd n M A)) ((katoK16HqY ℚ M q).map (katoDCp n M A))
      ((katoK16HqY ℚ M q).map (katoDCs n M A)) :=
  (katoDC_rel_sheaf n M A).map (katoK16HqY ℚ M q)

/-- The relations on `H^q(U, -)`, every `q`. -/
theorem katoDC_rel_HqU (q : ℕ) (A : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    DeltaCRel ((katoK16HqU ℚ M q).map (katoDCd n M A)) ((katoK16HqU ℚ M q).map (katoDCp n M A))
      ((katoK16HqU ℚ M q).map (katoDCs n M A)) :=
  (katoDC_rel_sheaf n M A).map (katoK16HqU ℚ M q)

/-- The first K16 map `H^q(Y, j_*(-)) → H^q(U, -)` commutes with `p₊`. -/
theorem katoDC_globalNat_p (q : ℕ) (A : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (katoK16HqY ℚ M q).map (katoDCp n M A) ≫ (katoK16GlobalNatQ ℚ M q).app _ =
      (katoK16GlobalNatQ ℚ M q).app _ ≫ (katoK16HqU ℚ M q).map (katoDCp n M A) :=
  (katoK16GlobalNatQ ℚ M q).naturality _

/-- The first K16 map commutes with `s₊`. -/
theorem katoDC_globalNat_s (q : ℕ) (A : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (katoK16HqY ℚ M q).map (katoDCs n M A) ≫ (katoK16GlobalNatQ ℚ M q).app _ =
      (katoK16GlobalNatQ ℚ M q).app _ ≫ (katoK16HqU ℚ M q).map (katoDCs n M A) :=
  (katoK16GlobalNatQ ℚ M q).naturality _

/-- The first K16 map commutes with `δ`. -/
theorem katoDC_globalNat_d (q : ℕ) (A : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (katoK16HqY ℚ M q).map (katoDCd n M A) ≫ (katoK16GlobalNatQ ℚ M q).app _ =
      (katoK16GlobalNatQ ℚ M q).app _ ≫ (katoK16HqU ℚ M q).map (katoDCd n M A) :=
  (katoK16GlobalNatQ ℚ M q).naturality _

section Limit

universe v w

variable {J : Type} [Category J] {C : Type w} [Category.{v} C] [Preadditive C]
  [HasLimitsOfShape J C]

/-- Limits of shape `J` form an additive functor (local instance). -/
local instance katoDCLim_additive : (lim : (J ⥤ C) ⥤ C).Additive where
  map_add {X Y f g} := by
    apply limit.hom_ext
    intro j
    simp only [lim_map, limMap_π, NatTrans.app_add, Preadditive.comp_add, Preadditive.add_comp]

/-- **The relations pass to inverse limits**: if `d`, `p`, `s` are maps of `J`-diagrams satisfying
the relations, so do the induced maps of limits. Together with `DeltaCRel.map` (for `R ⊗ -`) and
`DeltaCRel.toData` (when `2` is invertible) this gives the `e₊` comparison after `R ⊗ lim`. -/
theorem katoDC_rel_lim {X Y : J ⥤ C} {d : X ⟶ X} {p : X ⟶ Y} {s : Y ⟶ X} (h : DeltaCRel d p s) :
    DeltaCRel (lim.map d) (lim.map p) (lim.map s) :=
  h.map lim

omit [HasLimitsOfShape J C] in
/-- Objectwise relations give relations of diagrams. -/
theorem katoDC_rel_of_app {X Y : J ⥤ C} {d : X ⟶ X} {p : X ⟶ Y} {s : Y ⟶ X}
    (h : ∀ j, DeltaCRel (d.app j) (p.app j) (s.app j)) : DeltaCRel d p s where
  dd := by
    ext j
    exact (h j).dd
  sp := by
    ext j
    simp only [NatTrans.comp_app, NatTrans.app_nsmul, NatTrans.id_app]
    exact (h j).sp
  ps := by
    ext j
    simp only [NatTrans.comp_app, NatTrans.app_add, NatTrans.id_app]
    exact (h j).ps

end Limit

end ZInQ.Manuscript.RC.KatoSupport
