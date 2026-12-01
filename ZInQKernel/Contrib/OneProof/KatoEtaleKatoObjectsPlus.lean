import ZInQKernel.Contrib.OneProof.KatoEtaleKatoObjects
import ZInQKernel.Contrib.OneProof.KatoEtaleDeltaCohomology

/-! # Kato's global objects (part 2: the `e₊`-component)

For `Γ_n = G_n / {1, δ}` (`δ` complex conjugation; `deltaCPi n : G_n ↠ Γ_n = ℤ/2ⁿ`), the maps
`p₊ = deltaCModProj`, `s₊ = deltaCModNorm`, `d = translation by δ` between `A_m ⊗ ℤ[G_n]` and
`A_m ⊗ ℤ[Γ_n]` satisfy `d ≫ d = 1`, `s₊ ≫ p₊ = 2`, `p₊ ≫ s₊ = 1 + d` (`DeltaCRel`) on every
level (`katoDC_rel_HqY`). They
commute with the coefficient projections, the coefficient maps and the `Λ`-actions, so they pass to
the double limits (`katoKOP`, `katoKOS`, `katoKOD`) with the same relations; transported along
`katoKOHIso` they act on Kato's global object. After base change to any commutative
`Λ`-algebra `R` in which `2` is a unit, `e₊ = (1 + d)/2` splits off `R ⊗ katoKOH` and
`p₊` identifies its image with `R ⊗ lim_n lim_m H^q(Y, j_* galoisSheaf (A_m ⊗ ℤ[Γ_n]))`
(`katoKOPlusIso`), in every degree `q` (in particular `q = 1, 2`). -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb
  katoDCTop katoDCDiscrete

/-- Decidable equality on `G_n` (local instance; the same as in the base file). -/
local instance katoKOPDecEq (n : ℕ) : DecidableEq (katoTowG n) := Classical.decEq _

section FibSum

variable {G : Type} [Group G] {X : Action AddCommGrpCat.{0} G}

/-- Fibre sums commute with translations. -/
theorem katoKO_fibSum_translate {Γ Γp : Type} [Group Γ] [Group Γp] [Finite Γ] [DecidableEq Γp]
    (π : Γ →* Γp) (δ : Γ) (f : Γ → X.V) (y : Γp) :
    deltaCFibSumHom π X (galCoindTensorTranslateHom X δ f) y =
      deltaCFibSumHom π X f (π δ * y) := by
  have : Fintype Γ := Fintype.ofFinite Γ
  change (∑ᶠ x, if π x = y then f (δ * x) else 0) = ∑ᶠ x, if π x = π δ * y then f x else 0
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact Fintype.sum_equiv (Equiv.mulLeft δ) _ _ fun x => by
    simp only [Equiv.coe_mulLeft, map_mul, mul_right_inj]

/-- Iterated fibre sums are fibre sums of the composite. -/
theorem katoKO_fibSum_fibSum {Γ₁ Γ₀ Γ : Type} [Group Γ₁] [Group Γ₀] [Group Γ] [Finite Γ₁]
    [Finite Γ₀] [DecidableEq Γ₀] [DecidableEq Γ] (π₁ : Γ₁ →* Γ₀) (π₀ : Γ₀ →* Γ) (f : Γ₁ → X.V)
    (y : Γ) : deltaCFibSumHom π₀ X (deltaCFibSumHom π₁ X f) y =
      ∑ᶠ x, if π₀ (π₁ x) = y then f x else 0 := by
  have : Fintype Γ₁ := Fintype.ofFinite Γ₁
  have : Fintype Γ₀ := Fintype.ofFinite Γ₀
  change (∑ᶠ z, if π₀ z = y then (∑ᶠ x, if π₁ x = z then f x else 0) else 0) = _
  simp only [finsum_eq_sum_of_fintype]
  calc ∑ z, (if π₀ z = y then ∑ x, (if π₁ x = z then f x else 0) else 0)
      = ∑ z, ∑ x, (if π₁ x = z then (if π₀ z = y then f x else 0) else 0) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        split_ifs with h
        · rfl
        · simp
    _ = ∑ x, ∑ z, (if π₁ x = z then (if π₀ z = y then f x else 0) else 0) := Finset.sum_comm
    _ = ∑ x, (if π₀ (π₁ x) = y then f x else 0) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_ite_eq]
        simp

end FibSum

section Conj

variable {C : Type*} [Category C] [Preadditive C] {X X' Y : C} {d : X ⟶ X} {p : X ⟶ Y}
  {s : Y ⟶ X}

/-- The relations transport along an isomorphism. -/
theorem katoKO_rel_conj (h : DeltaCRel d p s) (e : X' ≅ X) :
    DeltaCRel (e.hom ≫ d ≫ e.inv) (e.hom ≫ p) (s ≫ e.inv) where
  dd := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% h.dd, Iso.hom_inv_id]
  sp := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc, h.sp]
  ps := by
    rw [Category.assoc, reassoc_of% h.ps, Preadditive.add_comp, Category.id_comp,
      Preadditive.comp_add, Iso.hom_inv_id]

end Conj

section Groups

/-- `π₊ ∘ res = red ∘ π₊`. -/
theorem katoKO_cyc_res (n : ℕ) (σ : katoTowG (n + 1)) :
    deltaCPi n (katoTowRes n σ) = cycGroupReduction n (deltaCPi (n + 1) σ) := by
  rw [katoKO_res_eq_galRes, deltaCPi_galRes]

theorem katoKO_qGam_comp (n : ℕ) :
    (cycGroupReduction n).comp ((deltaCPi (n + 1)).comp (katoGBQ (n + 1))) =
      (deltaCPi n).comp (katoGBQ n) := by
  refine MonoidHom.ext fun σ => ?_
  change cycGroupReduction n (deltaCPi (n + 1) (katoGBQ (n + 1) σ)) = deltaCPi n (katoGBQ n σ)
  rw [← katoKO_cyc_res, ← katoKOB_res_comp_q n]
  rfl

theorem katoKO_deltaCPi_chi_symm (n : ℕ) (γ : FullGroup n) :
    deltaCPi n ((deltaCChi n).symm γ) = cycProjHom n γ := by
  rw [deltaCPi_apply, MulEquiv.apply_symm_apply]

theorem katoKO_cycProj_red (n : ℕ) (γ : FullGroup (n + 1)) :
    cycGroupReduction n (cycProjHom (n + 1) γ) = cycProjHom n (katoKOGroupRed (Nat.le_succ n) γ) := by
  rw [cycGroupReduction_cycProjHom, katoKOGroupRed_succ]

theorem katoKO_conj_eq (n : ℕ) : deltaCConj n = (deltaCChi n).symm (-1) := rfl

theorem katoKOGroupRed_neg_one (n : ℕ) : katoKOGroupRed (Nat.le_succ n) (-1 : FullGroup (n + 1)) = -1 := by
  rw [katoKOGroupRed_succ, fullGroupReduction_neg_one]

end Groups

/-- `q₊ = π₊ ∘ q : Gal(Ω/ℚ) ↠ Γ_n`. -/
abbrev katoKOQGam (n : ℕ) : (katoGTOmega ≃ₐ[ℚ] katoGTOmega) →* CycGroup n :=
  (deltaCPi n).comp (katoGBQ n)

theorem katoKOQGam_continuous (n : ℕ) : Continuous (katoKOQGam n) :=
  deltaC_continuous_comp (katoGBQ n) (deltaCPi n) (katoGBQ_continuous n)

/-- **The coefficient projection** `M ⊗ ℤ[Γ_{n+1}] ⟶ M ⊗ ℤ[Γ_n]`. -/
def katoKOProjGam (n : ℕ) :
    galCoindTensor (katoKOQGam (n + 1)) (katoKOQGam_continuous (n + 1)) ⟶
      galCoindTensor (katoKOQGam n) (katoKOQGam_continuous n) where
  app N := ObjectProperty.homMk
    { hom := AddCommGrpCat.ofHom (deltaCFibSumHom (cycGroupReduction n) N.obj)
      comm := fun σ => by
        ext f
        have h := deltaCFibSumHom_shift (katoKOQGam (n + 1)) (cycGroupReduction n) N.obj σ f
        rw [katoKO_qGam_comp] at h
        exact h }
  naturality N N' α := by
    ext f
    funext y
    change (∑ᶠ x, if cycGroupReduction n x = y then α.hom.hom.hom (f x) else 0) =
      α.hom.hom.hom (∑ᶠ x, if cycGroupReduction n x = y then f x else 0)
    rw [α.hom.hom.hom.map_finsum (Set.toFinite _)]
    refine finsum_congr fun x => ?_
    split_ifs
    · rfl
    · rw [map_zero]

/-- `p₊` commutes with the coefficient projections. -/
theorem katoKO_projP (n : ℕ) (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (katoKOBProj n).app N ≫ (deltaCModProj (katoGBQ n) (deltaCPi n) (katoGBQ_continuous n)).app N =
      (deltaCModProj (katoGBQ (n + 1)) (deltaCPi (n + 1)) (katoGBQ_continuous (n + 1))).app N ≫
        (katoKOProjGam n).app N := by
  classical
  ext f
  funext y
  change deltaCFibSumHom (deltaCPi n) N.obj (deltaCFibSumHom (katoTowRes n) N.obj f) y =
    deltaCFibSumHom (cycGroupReduction n) N.obj (deltaCFibSumHom (deltaCPi (n + 1)) N.obj f) y
  have key : ∀ g : katoTowG (n + 1) → N.obj.V,
      deltaCFibSumHom (deltaCPi n) N.obj (deltaCFibSumHom (katoTowRes n) N.obj g) y =
        deltaCFibSumHom (cycGroupReduction n) N.obj (deltaCFibSumHom (deltaCPi (n + 1)) N.obj g) y := by
    intro g
    rw [katoKO_fibSum_fibSum, katoKO_fibSum_fibSum]
    refine finsum_congr fun x => ?_
    rw [katoKO_cyc_res]
  exact key f

theorem katoKO_E_res (n : ℕ) (d : KatoDelta) (a : CycGroup (n + 1)) :
    katoTowRes n ((deltaCChi (n + 1)).symm (fullGroupEquiv (n + 1) (d, a))) =
      (deltaCChi n).symm (fullGroupEquiv n (d, cycGroupReduction n a)) := by
  rw [katoKO_res_chi_symm, katoKOGroupRed_succ, fullGroupEquiv_apply, fullGroupEquiv_apply,
    map_mul, fullGroupReduction_fullDeltaHom, fullGroupReduction_fullFiveHom]

theorem katoKO_E_pi (n : ℕ) (d : KatoDelta) (a : CycGroup n) :
    deltaCPi n ((deltaCChi n).symm (fullGroupEquiv n (d, a))) = a := by
  rw [katoKO_deltaCPi_chi_symm, cycProjHom_fullGroupEquiv]

/-- The fibres of `res : G_{n+1} → G_n` map bijectively onto the fibres of
`red : Γ_{n+1} → Γ_n` under `π₊`. -/
theorem katoKO_fib_pi {V : Type} [AddCommGroup V] (n : ℕ) (g : CycGroup (n + 1) → V)
    (x : katoTowG n) :
    (∑ᶠ δ, if katoTowRes n δ = x then g (deltaCPi (n + 1) δ) else 0) =
      ∑ᶠ z, if cycGroupReduction n z = deltaCPi n x then g z else 0 := by
  obtain ⟨⟨d₀, a₀⟩, rfl⟩ : ∃ p, (deltaCChi n).symm (fullGroupEquiv n p) = x :=
    ⟨(fullGroupEquiv n).symm (deltaCChi n x), by simp⟩
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, katoKO_E_pi]
  let E : KatoDelta × CycGroup (n + 1) ≃ katoTowG (n + 1) :=
    (fullGroupEquiv (n + 1)).toEquiv.trans (deltaCChi (n + 1)).symm.toEquiv
  rw [← Fintype.sum_equiv E (fun p => if katoTowRes n (E p) =
      (deltaCChi n).symm (fullGroupEquiv n (d₀, a₀)) then g (deltaCPi (n + 1) (E p)) else 0) _
      (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hE : ∀ d, E (d, a) = (deltaCChi (n + 1)).symm (fullGroupEquiv (n + 1) (d, a)) := fun _ => rfl
  simp only [hE, katoKO_E_res, katoKO_E_pi, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  rw [Finset.sum_eq_single d₀]
  · simp
  · intro d _ hd
    simp [hd]
  · intro h
    exact absurd (Finset.mem_univ d₀) h

/-- `s₊` commutes with the coefficient projections. -/
theorem katoKO_projS (n : ℕ) (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (deltaCModNorm (katoGBQ (n + 1)) (deltaCPi (n + 1)) (katoGBQ_continuous (n + 1))).app N ≫
        (katoKOBProj n).app N =
      (katoKOProjGam n).app N ≫
        (deltaCModNorm (katoGBQ n) (deltaCPi n) (katoGBQ_continuous n)).app N := by
  ext g
  funext x
  exact katoKO_fib_pi n g x

/-- `p₊` intertwines translations. -/
theorem katoKO_translateP (n : ℕ) (σ : katoTowG n) (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) σ).app N ≫
        (deltaCModProj (katoGBQ n) (deltaCPi n) (katoGBQ_continuous n)).app N =
      (deltaCModProj (katoGBQ n) (deltaCPi n) (katoGBQ_continuous n)).app N ≫
        (galCoindTensorTranslate (katoKOQGam n) (katoKOQGam_continuous n) (deltaCPi n σ)).app N := by
  ext f
  funext y
  exact katoKO_fibSum_translate (X := N.obj) (deltaCPi n) σ f y

/-- `s₊` intertwines translations. -/
theorem katoKO_translateS (n : ℕ) (σ : katoTowG n) (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (galCoindTensorTranslate (katoKOQGam n) (katoKOQGam_continuous n) (deltaCPi n σ)).app N ≫
        (deltaCModNorm (katoGBQ n) (deltaCPi n) (katoGBQ_continuous n)).app N =
      (deltaCModNorm (katoGBQ n) (deltaCPi n) (katoGBQ_continuous n)).app N ≫
        (galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) σ).app N := by
  ext f
  funext y
  change f (deltaCPi n σ * deltaCPi n y) = f (deltaCPi n (σ * y))
  rw [map_mul]

/-- The coefficient projection on `Γ` intertwines translations. -/
theorem katoKO_translateProjGam (n : ℕ) (a : CycGroup (n + 1))
    (N : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) :
    (galCoindTensorTranslate (katoKOQGam (n + 1)) (katoKOQGam_continuous (n + 1)) a).app N ≫
        (katoKOProjGam n).app N =
      (katoKOProjGam n).app N ≫
        (galCoindTensorTranslate (katoKOQGam n) (katoKOQGam_continuous n)
          (cycGroupReduction n a)).app N := by
  ext f
  funext y
  exact katoKO_fibSum_translate (X := N.obj) (cycGroupReduction n) a f y

section Gam

variable (M : ℕ) [NeZero M] (q : ℕ)

/-- `galoisSheaf` is additive (local instance). -/
local instance katoKOPSheaf_additive : (katoKOSheaf M).Additive := by
  have := (genericAdjunction (katoGTEtaQ M) katoGTOmega).rightAdjoint_preservesLimits
  exact Functor.additive_of_preserves_binary_products _

/-- `H^q(Y, j_*(-))` is additive (local instance). -/
local instance katoKOPHqY_additive : (katoK16HqY ℚ M q).Additive := katoK16HqY_additive ℚ M q

/-- Apply `H^q(Y, j_* galoisSheaf(-))` to a commutative square of module maps. -/
theorem katoKO_lvl_comp {N₁ N₂ N₃ N₄ : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)}
    {f : N₁ ⟶ N₂} {g : N₂ ⟶ N₄} {f' : N₁ ⟶ N₃} {g' : N₃ ⟶ N₄} (h : f ≫ g = f' ≫ g')
    (x : (katoK16HqY ℚ M q).obj ((katoKOSheaf M).obj N₁)) :
    ((katoK16HqY ℚ M q).map ((katoKOSheaf M).map g)).hom
        (((katoK16HqY ℚ M q).map ((katoKOSheaf M).map f)).hom x) =
      ((katoK16HqY ℚ M q).map ((katoKOSheaf M).map g')).hom
        (((katoK16HqY ℚ M q).map ((katoKOSheaf M).map f')).hom x) := by
  rw [← AddCommGrpCat.comp_apply, ← AddCommGrpCat.comp_apply, ← Functor.map_comp,
    ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, h]

variable (A : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)) (t : ∀ m, A (m + 1) ⟶ A m)

/-- The `Γ`-level `(n, m)`: `H^q(Y, j_* galoisSheaf (A_m ⊗ ℤ[Γ_n]))`. -/
abbrev katoKOGamLevel (n m : ℕ) : AddCommGrpCat.{0} :=
  (katoK16HqY ℚ M q).obj ((katoKOSheaf M).obj
    ((galCoindTensor (katoKOQGam n) (katoKOQGam_continuous n)).obj (A m)))

/-- The tower transition on `Γ`-levels: the coefficient projection `ℤ[Γ_{n+1}] → ℤ[Γ_n]`. -/
def katoKOGamTn (n m : ℕ) : katoKOGamLevel M q A (n + 1) m →+ katoKOGamLevel M q A n m :=
  ((katoK16HqY ℚ M q).map ((katoKOSheaf M).map ((katoKOProjGam n).app (A m)))).hom

/-- The coefficient transition on `Γ`-levels. -/
def katoKOGamTm (n m : ℕ) : katoKOGamLevel M q A n (m + 1) →+ katoKOGamLevel M q A n m :=
  ((katoK16HqY ℚ M q).map ((katoKOSheaf M).map
    ((galCoindTensor (katoKOQGam n) (katoKOQGam_continuous n)).map (t m)))).hom

/-- `Γ_n` is commutative. -/
theorem katoKOCyc_comm (n : ℕ) (x y : CycGroup n) : x * y = y * x := mul_comm x y

/-- `G_n` acts on the `Γ`-levels through `π₊`, by translation. -/
def katoKOGamG (n m : ℕ) : FullGroup n →* AddMonoid.End (katoKOGamLevel M q A n m) :=
  katoKOGroupHom (katoKOFull_comm n) (katoK16HqY ℚ M q)
    (fun γ => (katoKOSheaf M).map ((galCoindTensorTranslate (katoKOQGam n) (katoKOQGam_continuous n)
      (cycProjHom n γ)).app (A m)))
    (by rw [map_one, galCoindTensorTranslate_one, NatTrans.id_app, CategoryTheory.Functor.map_id])
    (fun x y => by rw [map_mul, galCoindTensorTranslate_mul, NatTrans.comp_app, Functor.map_comp])

variable {A} (hA : ∀ m (x : (A m).obj.V), (2 ^ m : ℕ) • x = 0)

include hA in
/-- The `Γ`-levels are killed by `2^m`. -/
theorem katoKOGam_torsion (n m : ℕ) (y : katoKOGamLevel M q A n m) : (2 ^ m : ℕ) • y = 0 := by
  have h0 : (2 ^ m : ℕ) • 𝟙 ((galCoindTensor (katoKOQGam n) (katoKOQGam_continuous n)).obj (A m)) =
      0 := by
    ext f
    funext x
    change ((2 ^ m : ℕ) • f) x = 0
    exact hA m (f x)
  have h1 : (katoK16HqY ℚ M q).map ((katoKOSheaf M).map ((2 ^ m : ℕ) •
      𝟙 ((galCoindTensor (katoKOQGam n) (katoKOQGam_continuous n)).obj (A m)))) = 0 := by
    rw [h0, Functor.map_zero, Functor.map_zero]
  rw [Functor.map_nsmul, Functor.map_nsmul, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id] at h1
  have h2 := congrArg (fun f => f.hom y) h1
  simpa using h2

/-- The `Λ`-action on the `Γ`-levels. -/
def katoKOGamPsi : ∀ n m, fullIwasawaRing →+* AddMonoid.End (katoKOGamLevel M q A n m) :=
  katoKOPsi (katoKOGam_torsion M q hA) (katoKOGamG M q A)

theorem katoKOGam_compat :
    KatoKOCompat (katoKOGamTn M q A) (katoKOGamTm M q A t) (katoKOGamPsi M q hA) := by
  refine katoKOPsi_compat _ _ _ _ (fun n m γ x => ?_) (fun n m γ x => ?_)
  · change ((katoK16HqY ℚ M q).map ((katoKOSheaf M).map ((katoKOProjGam n).app (A m)))).hom
        (((katoK16HqY ℚ M q).map ((katoKOSheaf M).map ((galCoindTensorTranslate (katoKOQGam (n + 1))
          (katoKOQGam_continuous (n + 1)) (cycProjHom (n + 1) γ)).app (A m)))).hom x) =
      ((katoK16HqY ℚ M q).map ((katoKOSheaf M).map ((galCoindTensorTranslate (katoKOQGam n)
          (katoKOQGam_continuous n) (cycProjHom n (katoKOGroupRed (Nat.le_succ n) γ))).app
            (A m)))).hom (((katoK16HqY ℚ M q).map ((katoKOSheaf M).map
              ((katoKOProjGam n).app (A m)))).hom x)
    refine katoKO_lvl_comp M q ?_ x
    rw [katoKO_translateProjGam, katoKO_cycProj_red]
  · change ((katoK16HqY ℚ M q).map ((katoKOSheaf M).map
        ((galCoindTensor (katoKOQGam n) (katoKOQGam_continuous n)).map (t m)))).hom
        (((katoK16HqY ℚ M q).map ((katoKOSheaf M).map ((galCoindTensorTranslate (katoKOQGam n)
          (katoKOQGam_continuous n) (cycProjHom n γ)).app (A (m + 1))))).hom x) =
      ((katoK16HqY ℚ M q).map ((katoKOSheaf M).map ((galCoindTensorTranslate (katoKOQGam n)
          (katoKOQGam_continuous n) (cycProjHom n γ)).app (A m)))).hom
        (((katoK16HqY ℚ M q).map ((katoKOSheaf M).map
          ((galCoindTensor (katoKOQGam n) (katoKOQGam_continuous n)).map (t m)))).hom x)
    exact katoKO_lvl_comp M q
      ((galCoindTensorTranslate (katoKOQGam n) (katoKOQGam_continuous n) (cycProjHom n γ)).naturality
        (t m)).symm x

/-- **The `Γ`-coefficient form** `lim_n lim_m H^q(Y, j_* galoisSheaf (A_m ⊗ ℤ[Γ_n]))` as a
`Λ`-module. -/
def katoKOGamMod : ModuleCat.{0} fullIwasawaRing := katoKODblMod (katoKOGam_compat M q t hA)

theorem katoKO_res_conj (n : ℕ) : katoTowRes n (deltaCConj (n + 1)) = deltaCConj n := by
  rw [katoKO_res_eq_galRes, deltaCGalRes_conj]

/-- `p₊` on the double limits. -/
def katoKOP : katoKOOursMod M q t hA ⟶ katoKOGamMod M q t hA :=
  katoKODblHom _ _ (fun n m => ((katoK16HqY ℚ M q).map (katoDCp n M (A m))).hom)
    { fst := fun n m x => katoKO_lvl_comp M q (katoKO_projP n (A m)).symm x
      snd := fun n m x => katoKO_lvl_comp M q
        ((deltaCModProj (katoGBQ n) (deltaCPi n) (katoGBQ_continuous n)).naturality (t m)).symm x
      act := fun n m l x => by
        refine katoKOLevelAct_compat m (katoKOOurs_torsion M q hA n m) (katoKOGam_torsion M q hA n m)
          (katoKOOursG M q A n m) (katoKOGamG M q A n m) _ (MonoidHom.id _) dvd_rfl (RingHom.id _)
          (fun γ r => ?_) (fun γ y => ?_) _ x
        · change MonoidAlgebra.single γ r = MonoidAlgebra.single γ _
          congr 1
          exact congrArg (fun φ : ZMod (2 ^ m) →+* ZMod (2 ^ m) => φ r)
            (Subsingleton.elim (RingHom.id _) _)
        · refine katoKO_lvl_comp M q ?_ y
          rw [katoKO_translateP, katoKO_deltaCPi_chi_symm]
          rfl }

/-- `s₊` on the double limits. -/
def katoKOS : katoKOGamMod M q t hA ⟶ katoKOOursMod M q t hA :=
  katoKODblHom _ _ (fun n m => ((katoK16HqY ℚ M q).map (katoDCs n M (A m))).hom)
    { fst := fun n m x => katoKO_lvl_comp M q (katoKO_projS n (A m)) x
      snd := fun n m x => katoKO_lvl_comp M q
        ((deltaCModNorm (katoGBQ n) (deltaCPi n) (katoGBQ_continuous n)).naturality (t m)).symm x
      act := fun n m l x => by
        refine katoKOLevelAct_compat m (katoKOGam_torsion M q hA n m) (katoKOOurs_torsion M q hA n m)
          (katoKOGamG M q A n m) (katoKOOursG M q A n m) _ (MonoidHom.id _) dvd_rfl (RingHom.id _)
          (fun γ r => ?_) (fun γ y => ?_) _ x
        · change MonoidAlgebra.single γ r = MonoidAlgebra.single γ _
          congr 1
          exact congrArg (fun φ : ZMod (2 ^ m) →+* ZMod (2 ^ m) => φ r)
            (Subsingleton.elim (RingHom.id _) _)
        · refine katoKO_lvl_comp M q ?_ y
          have h := katoKO_translateS n ((deltaCChi n).symm γ) (A m)
          rw [katoKO_deltaCPi_chi_symm] at h
          exact h }

/-- `d` (translation by complex conjugation) on the double limits. -/
def katoKOD : katoKOOursMod M q t hA ⟶ katoKOOursMod M q t hA :=
  katoKODblHom _ _ (fun n m => ((katoK16HqY ℚ M q).map (katoDCd n M (A m))).hom)
    { fst := fun n m x => katoKO_lvl_comp M q (by
        rw [katoKOLA_translate_proj, katoKO_res_conj]) x
      snd := fun n m x => katoKO_lvl_comp M q
        ((galCoindTensorTranslate (katoGBQ n) (katoGBQ_continuous n) (deltaCConj n)).naturality
          (t m)).symm x
      act := fun n m l x => by
        refine katoKOLevelAct_compat m (katoKOOurs_torsion M q hA n m) (katoKOOurs_torsion M q hA n m)
          (katoKOOursG M q A n m) (katoKOOursG M q A n m) _ (MonoidHom.id _) dvd_rfl (RingHom.id _)
          (fun γ r => ?_) (fun γ y => ?_) _ x
        · change MonoidAlgebra.single γ r = MonoidAlgebra.single γ _
          congr 1
          exact congrArg (fun φ : ZMod (2 ^ m) →+* ZMod (2 ^ m) => φ r)
            (Subsingleton.elim (RingHom.id _) _)
        · exact katoKO_lvl_comp M q (katoKO_translate_comm n _ _ (A m)) y }

/-- Levelwise identities of maps of levels give identities of the induced maps of double
limits. -/
theorem katoKO_dbl_ext {X Y : ModuleCat.{0} fullIwasawaRing} {f g : X ⟶ Y}
    (h : ∀ x, f.hom x = g.hom x) : f = g :=
  ModuleCat.hom_ext (LinearMap.ext h)

/-- **The relations on the double limits**: `d² = 1`, `s₊ ≫ p₊ = 2`, `p₊ ≫ s₊ = 1 + d`. -/
theorem katoKO_rel_lim : DeltaCRel (katoKOD M q t hA) (katoKOP M q t hA) (katoKOS M q t hA) where
  dd := katoKO_dbl_ext fun x => Subtype.ext (funext fun n => funext fun m => by
    have h := congrArg (fun f => f.hom (x.1 n m)) (katoDC_rel_HqY n M q (A m)).dd
    simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply,
      AddCommGrpCat.hom_id, AddMonoidHom.id_apply] at h
    exact h)
  sp := katoKO_dbl_ext fun x => Subtype.ext (funext fun n => funext fun m => by
    have h := congrArg (fun f => f.hom (x.1 n m)) (katoDC_rel_HqY n M q (A m)).sp
    simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply,
      AddCommGrpCat.hom_nsmul, AddMonoidHom.nsmul_apply, AddCommGrpCat.hom_id,
      AddMonoidHom.id_apply] at h
    exact h)
  ps := katoKO_dbl_ext fun x => Subtype.ext (funext fun n => funext fun m => by
    have h := congrArg (fun f => f.hom (x.1 n m)) (katoDC_rel_HqY n M q (A m)).ps
    simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply,
      AddCommGrpCat.hom_add, AddMonoidHom.add_apply, AddCommGrpCat.hom_id,
      AddMonoidHom.id_apply] at h
    exact h)

/-- `d` on Kato's global object (transported along `katoKOHIso`). -/
def katoKODKato : katoKOHMod M q t hA ⟶ katoKOHMod M q t hA :=
  (katoKOHIso M q t hA).hom ≫ katoKOD M q t hA ≫ (katoKOHIso M q t hA).inv

/-- `p₊` on Kato's global object. -/
def katoKOPKato : katoKOHMod M q t hA ⟶ katoKOGamMod M q t hA :=
  (katoKOHIso M q t hA).hom ≫ katoKOP M q t hA

/-- `s₊` on Kato's global object. -/
def katoKOSKato : katoKOGamMod M q t hA ⟶ katoKOHMod M q t hA :=
  katoKOS M q t hA ≫ (katoKOHIso M q t hA).inv

/-- **The relations on Kato's global object.** -/
theorem katoKO_rel_kato :
    DeltaCRel (katoKODKato M q t hA) (katoKOPKato M q t hA) (katoKOSKato M q t hA) :=
  katoKO_rel_conj (katoKO_rel_lim M q t hA) (katoKOHIso M q t hA)

theorem katoKOTheta_fullSign (n m : ℕ) :
    katoKOTheta n m fullSign = MonoidAlgebra.single (-1) 1 := by
  rw [katoKOTheta, RingHom.comp_apply]
  change katoKORed _ n m _ _ (MonoidAlgebra.of _ _ (-1)) = _
  rw [MonoidAlgebra.of_apply, katoKORed_single, map_one]
  congr 1
  apply Units.ext
  change ZMod.castHom _ (ZMod (2 ^ (n + 2))) (((-1 : FullGroup (max n m)) : ZMod (2 ^ (max n m + 2)))) =
    ((-1 : FullGroup n) : ZMod (2 ^ (n + 2)))
  rw [Units.val_neg, Units.val_one, Units.val_neg, Units.val_one, map_neg, map_one]

/-- On our levels, `δ = [-1] ∈ Λ` acts as translation by complex conjugation. -/
theorem katoKOOursPsi_fullSign (n m : ℕ) (y : katoKOOursLevel M q A n m) :
    katoKOOursPsi M q hA n m fullSign y = ((katoK16HqY ℚ M q).map (katoDCd n M (A m))).hom y := by
  rw [katoKOOursPsi, katoKOPsi, RingHom.comp_apply, katoKOTheta_fullSign, katoKOLevelAct_of]
  rfl

/-- **`d` is the action of `δ = [-1] ∈ Λ`** (complex conjugation) on our coefficient form. -/
theorem katoKOD_eq_smul : katoKOD M q t hA = fullSign • 𝟙 _ := by
  refine katoKO_dbl_ext fun x => ?_
  simp only [ModuleCat.hom_smul, LinearMap.smul_apply, ModuleCat.hom_id, LinearMap.id_apply]
  exact Subtype.ext (funext fun n => funext fun m => (katoKOOursPsi_fullSign M q hA n m _).symm)

/-- **`d` is the action of complex conjugation `δ = [-1] ∈ Λ`** on Kato's global object; hence
`e₊ = (1 + δ)/2` below is intrinsic. -/
theorem katoKODKato_eq_smul : katoKODKato M q t hA = fullSign • 𝟙 _ := by
  refine katoKO_dbl_ext fun x => ?_
  have hx := congrArg (fun f => f.hom x) (katoKOHIso M q t hA).hom_inv_id
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] at hx
  simp only [katoKODKato, katoKOD_eq_smul, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_smul, LinearMap.smul_apply, ModuleCat.hom_id, LinearMap.id_apply, map_smul, hx]

section BaseChange

variable (R : Type) [CommRing R] [Algebra fullIwasawaRing R] (h2 : IsUnit (2 : R))

/-- Base change `R ⊗_Λ -`. -/
def katoKOBC : ModuleCat.{0} fullIwasawaRing ⥤ ModuleCat.{0} R :=
  ModuleCat.extendScalars (algebraMap fullIwasawaRing R)

/-- Base change is additive (local instance; it is a left adjoint). -/
local instance katoKOBC_additive : (katoKOBC R).Additive := by
  have : PreservesColimitsOfSize.{0, 0} (katoKOBC R) :=
    (ModuleCat.extendRestrictScalarsAdj (algebraMap fullIwasawaRing R)).leftAdjoint_preservesColimits
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (katoKOBC R)
  exact Functor.additive_of_preservesBinaryBiproducts _

/-- `1/2 ∈ R`. -/
abbrev katoKOHalf : R := ((h2.unit⁻¹ : Rˣ) : R)

/-- The data of the component lemma after base change. -/
theorem katoKO_data :
    DeltaCData ((katoKOBC R).map (katoKODKato M q t hA)) ((katoKOBC R).map (katoKOPKato M q t hA))
      ((katoKOBC R).map (katoKOSKato M q t hA)) (katoKOHalf R h2 • 𝟙 _) (katoKOHalf R h2 • 𝟙 _) :=
  ((katoKO_rel_kato M q t hA).map (katoKOBC R)).toData (deltaC_half_of_isUnit h2 _)
    (deltaC_half_of_isUnit h2 _)

/-- `e₊ = (1 + d)/2` on `R ⊗_Λ katoKOH`. -/
abbrev katoKOEPlusMap :
    (katoKOBC R).obj (katoKOHMod M q t hA) ⟶ (katoKOBC R).obj (katoKOHMod M q t hA) :=
  deltaCEPlus ((katoKOBC R).map (katoKODKato M q t hA)) (katoKOHalf R h2 • 𝟙 _)

/-- **`e₊(R ⊗_Λ katoKOH)`**, the image of `e₊`. -/
abbrev katoKOEPlus : Submodule R ((katoKOBC R).obj (katoKOHMod M q t hA)) :=
  LinearMap.range (katoKOEPlusMap M q t hA R h2).hom

theorem katoKOEPlusMap_idem :
    katoKOEPlusMap M q t hA R h2 ≫ katoKOEPlusMap M q t hA R h2 = katoKOEPlusMap M q t hA R h2 :=
  (katoKO_data M q t hA R h2).ePlus_idem

/-- The inclusion of `e₊(R ⊗ katoKOH)`. -/
def katoKOEPlusI : ModuleCat.of R (katoKOEPlus M q t hA R h2) ⟶ (katoKOBC R).obj (katoKOHMod M q t hA) :=
  ModuleCat.ofHom (Y := (katoKOBC R).obj (katoKOHMod M q t hA)) (katoKOEPlus M q t hA R h2).subtype

/-- The projection onto `e₊(R ⊗ katoKOH)`. -/
def katoKOEPlusR : (katoKOBC R).obj (katoKOHMod M q t hA) ⟶ ModuleCat.of R (katoKOEPlus M q t hA R h2) :=
  ModuleCat.ofHom (X := (katoKOBC R).obj (katoKOHMod M q t hA))
    (katoKOEPlusMap M q t hA R h2).hom.rangeRestrict

theorem katoKOEPlus_ir :
    katoKOEPlusI M q t hA R h2 ≫ katoKOEPlusR M q t hA R h2 = 𝟙 _ := by
  refine ModuleCat.hom_ext (LinearMap.ext fun z => Subtype.ext ?_)
  obtain ⟨x, hx⟩ := z.2
  change (katoKOEPlusMap M q t hA R h2).hom (z : (katoKOBC R).obj (katoKOHMod M q t hA)) = z
  rw [← hx]
  change (katoKOEPlusMap M q t hA R h2 ≫ katoKOEPlusMap M q t hA R h2).hom x = _
  rw [katoKOEPlusMap_idem]

theorem katoKOEPlus_ri :
    katoKOEPlusR M q t hA R h2 ≫ katoKOEPlusI M q t hA R h2 = katoKOEPlusMap M q t hA R h2 :=
  ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

/-- **(K4) The `e₊`-comparison**: for every commutative `Λ`-algebra `R` in which `2` is a unit,
`p₊` restricts to an isomorphism
`e₊(R ⊗_Λ lim_n lim_m H^q(Y_n, j_{n*} π_n^{-1} F̃_m)) ≅ R ⊗_Λ lim_n lim_m H^q(Y, j_* galoisSheaf (A_m ⊗ ℤ[Γ_n]))`,
in every degree `q` (in particular `q = 1, 2`), with inverse `s₊ / 2`. -/
def katoKOPlusIso :
    ModuleCat.of R (katoKOEPlus M q t hA R h2) ≅ (katoKOBC R).obj (katoKOGamMod M q t hA) :=
  (katoKO_data M q t hA R h2).plusIso (katoKOEPlusI M q t hA R h2) (katoKOEPlusR M q t hA R h2)
    (katoKOEPlus_ir M q t hA R h2) (katoKOEPlus_ri M q t hA R h2)

theorem katoKOPlusIso_hom :
    (katoKOPlusIso M q t hA R h2).hom =
      katoKOEPlusI M q t hA R h2 ≫ (katoKOBC R).map (katoKOPKato M q t hA) :=
  rfl

end BaseChange


/-- A `KatoLam`-algebra is a `Λ`-algebra through `katoFullEquiv` (to apply `katoKOPlusIso` to
commutative `KatoLam`-algebras). -/
abbrev katoKOAlgOfLam (R : Type) [CommRing R] [Algebra KatoLam R] : Algebra fullIwasawaRing R :=
  ((algebraMap KatoLam R).comp katoFullEquiv.symm.toRingHom).toAlgebra

end Gam

end ZInQ.Manuscript.RC.KatoSupport
