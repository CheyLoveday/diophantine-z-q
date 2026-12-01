import ZInQKernel.Contrib.OneProof.GaloisTowerSetting

/-! # The Selmer and Poitou–Tate part of the finite levels

For a tower `T : GSTower D` and local conditions `L n ⊆ P¹(A n ^D)` compatible with the
transitions, at level `n`:
* `Sel_n = {y ∈ H¹(G, A_n^D) | β¹ y ∈ L n}`, which contains `Ш¹(A_n^D)`;
* `Sd n = Sel_n^∨`, `Shd n = Ш¹(A_n^D)^∨`, `σ_n : Sd n ↠ Shd n` the dual of the inclusion;
* `θ_n : Shd n ↪ H²(G, A_n)`, the Poitou–Tate isomorphism `Ш¹(A_n^D)^∨ ≃ Ш²(A_n)` (NSW (8.6.7))
  followed by the inclusion; the transitions are compatible by `ShaPairingNatural`;
* `Z n = Hom_G(A_n, μ)^∨ = H⁰(G, A_n^D)^∨`, `γL_n`, `γR_n` the components of the native `γ²`;
  `Im (resL, resR) = Ker γ` is Milne ADT I 4.10(b), and `γL` is surjective by local duality
  at one place `v₀` (NSW (7.2.6)) and injectivity of `Hom_G(A, μ) → Hom_{G_{v₀}}(A, μ)`.

`SelmerLevels.mk'` packages these as the Selmer part of `PTLevels`.
-/

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.TopDegreeDescent

noncomputable section

namespace ZInQ.Contrib.GaloisPT

/-- A dual of a finite group of exponent dividing `2^k` is finite. -/
lemma finite_dual_of_kill {B : Type} [AddCommGroup B] [Finite B] {k : ℕ}
    (h : ∀ x : B, (2 ^ k : ℕ) • x = 0) : Finite (dual B) :=
  Nat.finite_of_card_ne_zero (by
    rw [natCard_dual_of_two_pow_nsmul_eq_zero k h]
    exact Nat.card_pos.ne')

lemma dual_kill {B : Type} [AddCommGroup B] {k : ℕ} (h : ∀ x : B, (2 ^ k : ℕ) • x = 0)
    (φ : dual B) : (2 ^ k : ℕ) • φ = 0 := by
  ext x
  rw [AddMonoidHom.nsmul_apply, ← map_nsmul, h, map_zero]
  rfl

namespace GSTower

variable {D : GSData} (T : GSTower D)

/-- The dual module `A_n^D = Hom(A_n, μ)`. -/
abbrev AD (n : ℕ) : DiscMod D.G := dualTwo (T.A n) (T.hA n).1 D.μ

/-- The dual transition `A_n^D → A_{n+1}^D`. -/
abbrev uD (n : ℕ) : T.AD n ⟶ T.AD (n + 1) :=
  D.dualModMap (T.hA n).1 (T.hA (n + 1)).1 (T.u n)

lemma AD_kill (n : ℕ) (x : (T.AD n).obj.V) : (2 ^ T.k n : ℕ) • x = 0 := by
  apply ZInQ.Contrib.DiscreteTensor.ihom_ext
  intro a
  change (2 ^ T.k n : ℕ) • (ZInQ.Contrib.DiscreteTensor.ihomEv x a) = 0
  rw [← map_nsmul, T.hk n, map_zero]

lemma AD_isFinTwo (μfin : ∀ k : ℕ, Finite {x : D.μ.obj.V // (2 ^ k : ℕ) • x = 0}) (n : ℕ) :
    IsFinTwo (T.AD n) := by
  refine ⟨?_, T.k n, T.AD_kill n⟩
  have := (T.hA n).1
  have := μfin (T.k n)
  refine Finite.of_injective
    (fun φ : (T.AD n).obj.V => fun a : (T.A n).obj.V =>
      (⟨ZInQ.Contrib.DiscreteTensor.ihomEv φ a, by
        rw [← map_nsmul, T.hk n, map_zero]⟩ : {x : D.μ.obj.V // (2 ^ T.k n : ℕ) • x = 0})) ?_
  intro φ ψ h
  apply ZInQ.Contrib.DiscreteTensor.ihom_ext
  intro a
  exact congrArg Subtype.val (congrFun h a)

/-- Equivariant maps `A_n → μ` are killed by `2^k`. -/
lemma hom_kill (n : ℕ) (φ : T.A n ⟶ D.μ) : (2 ^ T.k n : ℕ) • φ = 0 := by
  have h : (2 ^ T.k n : ℕ) • φ = (∑ _i ∈ Finset.range (2 ^ T.k n), 𝟙 (T.A n)) ≫ φ := by
    rw [Preadditive.sum_comp, Category.id_comp, Finset.sum_const, Finset.card_range]
  rw [h, sum_id_eq_zero _ (T.hk n), zero_comp]

lemma hom_finite (μfin : ∀ k : ℕ, Finite {x : D.μ.obj.V // (2 ^ k : ℕ) • x = 0}) (n : ℕ) :
    Finite (T.A n ⟶ D.μ) := by
  have := (T.hA n).1
  have := μfin (T.k n)
  refine Finite.of_injective
    (fun φ : T.A n ⟶ D.μ => fun a : (T.A n).obj.V =>
      (⟨φ.hom.hom.hom a, by rw [← map_nsmul, T.hk n, map_zero]⟩ :
        {x : D.μ.obj.V // (2 ^ T.k n : ℕ) • x = 0})) ?_
  intro φ ψ h
  apply DiscMod.hom_ext
  intro a
  exact congrArg Subtype.val (congrFun h a)


section Levels

variable (h1 : D.FiniteCohGS) (h2 : D.FiniteCohLocal) (h3 : D.FiniteCohReal)
  (μfin : ∀ k : ℕ, Finite {x : D.μ.obj.V // (2 ^ k : ℕ) • x = 0})

omit h1 h2 h3 μfin in
lemma gammaLoc_zero (v : D.ι) (A : DiscMod D.G) : D.gammaLoc v A 0 = 0 := by
  ext φ
  simp [GSData.gammaLoc]

omit h1 h2 h3 μfin in
lemma gammaLoc_add (v : D.ι) (A : DiscMod D.G) (x y : D.Hv v 2 A) :
    D.gammaLoc v A (x + y) = D.gammaLoc v A x + D.gammaLoc v A y := by
  ext φ
  simp [GSData.gammaLoc]

omit h1 h2 h3 μfin in
lemma gammaR_zero (A : DiscMod D.G) : D.gammaR A 0 = 0 := by
  ext φ
  simp [GSData.gammaR]

omit h1 h2 h3 μfin in
lemma gammaR_add (A : DiscMod D.G) (x y : D.HR 2 A) :
    D.gammaR A (x + y) = D.gammaR A x + D.gammaR A y := by
  ext φ
  simp [GSData.gammaR]

lemma ext_kill_AD (n q : ℕ) (y : D.H q (T.AD n)) : (2 ^ T.k n : ℕ) • y = 0 :=
  ext_nsmul_eq_zero _ q _ (sum_id_eq_zero _ (T.AD_kill n)) y

/-- Local conditions along the tower: `L n ⊆ P¹(A_n^D)`, preserved by the transitions. -/
structure LocalConds where
  L : ∀ n, AddSubgroup (D.Ploc 1 (T.AD n))
  compat : ∀ n y, y ∈ L n → D.plocMap 1 (T.uD n) y ∈ L (n + 1)

variable {T} (LC : T.LocalConds)

/-- The Selmer group `Sel_n = (β¹)⁻¹(L n) ⊆ H¹(G, A_n^D)`. -/
def Sel (n : ℕ) : AddSubgroup (D.H 1 (T.AD n)) := (LC.L n).comap (D.loc 1 (T.AD n))

lemma sha_le_sel (n : ℕ) : D.Sha 1 (T.AD n) ≤ Sel LC n := fun y hy => by
  change D.loc 1 (T.AD n) y ∈ LC.L n
  rw [AddMonoidHom.mem_ker.mp hy]
  exact zero_mem _

/-- The transition `Sel_n → Sel_{n+1}`. -/
def selMap (n : ℕ) : Sel LC n →+ Sel LC (n + 1) :=
  ((extMap (trivialZDisc D.G) 1 (T.uD n)).comp (Sel LC n).subtype).codRestrict _ fun y => by
    change D.loc 1 (T.AD (n + 1)) (extMap _ 1 (T.uD n) y.1) ∈ LC.L (n + 1)
    rw [D.loc_extMap]
    exact LC.compat n _ y.2

variable (T)

/-- `n ↦ Sel_n^∨`. -/
def sysSd : FinSys where
  X n := dual (Sel LC n)
  t n := GaloisPT.dualMap (selMap LC n)
  k := T.k
  hk n := dual_kill fun y => Subtype.ext (T.ext_kill_AD n 1 y.1)
  fin n := by
    have := h1 _ (T.AD_isFinTwo μfin n) 1
    exact finite_dual_of_kill (k := T.k n) fun y => Subtype.ext (T.ext_kill_AD n 1 y.1)

/-- `n ↦ Ш¹(A_n^D)^∨`. -/
def sysShd : FinSys where
  X n := dual (D.Sha 1 (T.AD n))
  t n := GaloisPT.dualMap (D.shaMap 1 (T.uD n))
  k := T.k
  hk n := dual_kill fun y => Subtype.ext (T.ext_kill_AD n 1 y.1)
  fin n := by
    have := h1 _ (T.AD_isFinTwo μfin n) 1
    exact finite_dual_of_kill (k := T.k n) fun y => Subtype.ext (T.ext_kill_AD n 1 y.1)

/-- `σ_n : Sel_n^∨ ↠ Ш¹_n^∨`, the dual of the inclusion. -/
def σ : FinSys.Hom (T.sysSd h1 μfin LC) (T.sysShd h1 μfin) where
  f n := GaloisPT.dualMap (AddSubgroup.inclusion (sha_le_sel LC n))
  comm _ _ := AddMonoidHom.ext fun _ => rfl

lemma σ_surj (n : ℕ) : Function.Surjective ((T.σ h1 μfin LC).f n) :=
  dualMap_surjective_of_injective (AddSubgroup.inclusion_injective _)

/-- `Z n = Hom_G(A_n, μ)^∨`. -/
def precomp (n : ℕ) : (T.A n ⟶ D.μ) →+ (T.A (n + 1) ⟶ D.μ) where
  toFun φ := T.u n ≫ φ
  map_zero' := Limits.comp_zero
  map_add' _ _ := Preadditive.comp_add _ _ _ _ _ _

/-- The system `n ↦ Hom_G(A_n, μ)^∨ = H⁰(G, A_n^D)^∨`. -/
def sysZ : FinSys where
  X n := dual (T.A n ⟶ D.μ)
  t n := GaloisPT.dualMap (T.precomp n)
  k := T.k
  hk n := dual_kill (T.hom_kill n)
  fin n := by
    have := T.hom_finite μfin n
    exact finite_dual_of_kill (T.hom_kill n)

/-- `γL_n x = Σ_v inv_v(φ_* x_v)`. -/
def γL : FinSys.Hom (T.sysHv 2 h2) (T.sysZ μfin) where
  f n := ({ toFun := fun x : (∀ v, D.Hv v 2 (T.A n)) => ∑ v, D.gammaLoc v (T.A n) (x v)
            map_zero' := by simp [gammaLoc_zero]
            map_add' := fun x y => by simp [gammaLoc_add, Finset.sum_add_distrib] } :
          (∀ v, D.Hv v 2 (T.A n)) →+ dual (T.A n ⟶ D.μ))
  comm n x := AddMonoidHom.ext fun φ => by
    change (∑ v, D.gammaLoc v (T.A (n + 1)) (x v)) (T.u n ≫ φ) =
      (∑ v, D.gammaLoc v (T.A n) (extMap (trivialZDisc (D.Gv v)) 2
        ((pullbackDisc (D.φv v)).map (T.u n)) (x v))) φ
    simp only [AddMonoidHom.finsetSum_apply, D.gammaLoc_natural]

/-- `γR_n x = inv_ℝ(φ_* x)`. -/
def γR : FinSys.Hom (T.sysHR 2 h3) (T.sysZ μfin) where
  f n := ({ toFun := fun x : D.HR 2 (T.A n) => D.gammaR (T.A n) x
            map_zero' := gammaR_zero _
            map_add' := fun x y => gammaR_add _ x y } : D.HR 2 (T.A n) →+ dual (T.A n ⟶ D.μ))
  comm n x := AddMonoidHom.ext fun φ => by
    change D.gammaR (T.A (n + 1)) x (T.u n ≫ φ) =
      D.gammaR (T.A n) (extMap (trivialZDisc D.GR) 2 ((pullbackDisc D.φR).map (T.u n)) x) φ
    exact (D.gammaR_natural (T.u n) (x : D.HR 2 (T.A (n + 1))) φ).symm


/-- `θ_n : Ш¹(A_n^D)^∨ ≃ Ш²(A_n) ⊆ H²(G, A_n)`, from a natural family of Poitou–Tate
isomorphisms. -/
def θ (e : ∀ n, D.Sha 2 (T.A n) ≃+ (D.Sha 1 (dualTwo (T.A n) (T.hA n).1 D.μ) →+ Λ₂))
    (he : D.ShaPairingNatural T.A T.hA T.u e) :
    FinSys.Hom (T.sysShd h1 μfin) (T.sysH 2 h1) where
  f n := (D.Sha 2 (T.A n)).subtype.comp (e n).symm.toAddMonoidHom
  comm n ξ := by
    obtain ⟨x, rfl⟩ := (e (n + 1)).surjective ξ
    change extMap (trivialZDisc D.G) 2 (T.u n) (((e (n + 1)).symm (e (n + 1) x)) : D.H 2 _) =
      (((e n).symm ((e (n + 1) x).comp (D.shaMap 1 (T.uD n)))) : D.H 2 _)
    rw [AddEquiv.symm_apply_apply, ← he n x, AddEquiv.symm_apply_apply]
    rfl

lemma θ_inj (e : ∀ n, D.Sha 2 (T.A n) ≃+ (D.Sha 1 (dualTwo (T.A n) (T.hA n).1 D.μ) →+ Λ₂))
    (he : D.ShaPairingNatural T.A T.hA T.u e) (n : ℕ) :
    Function.Injective ((T.θ h1 μfin e he).f n) :=
  Subtype.val_injective.comp (e n).symm.injective

lemma θ_range (e : ∀ n, D.Sha 2 (T.A n) ≃+ (D.Sha 1 (dualTwo (T.A n) (T.hA n).1 D.μ) →+ Λ₂))
    (he : D.ShaPairingNatural T.A T.hA T.u e) (n : ℕ) (y : (T.sysH 2 h1).X n) :
    ((T.resL 2 h1 h2).f n y = 0 ∧ (T.resR 2 h1 h3).f n y = 0) ↔
      y ∈ ((T.θ h1 μfin e he).f n).range := by
  have hloc : (D.loc 2 (T.A n) y = 0) ↔
      ((T.resL 2 h1 h2).f n y = 0 ∧ (T.resR 2 h1 h3).f n y = 0) := by
    rw [GSData.loc_apply D 2 (T.A n) (y : D.H 2 (T.A n)), Prod.mk_eq_zero]
    rfl
  rw [← hloc]
  constructor
  · intro hy
    exact ⟨e n ⟨y, hy⟩, by
      change (((e n).symm (e n ⟨y, hy⟩)) : D.H 2 _) = y
      rw [AddEquiv.symm_apply_apply]⟩
  · rintro ⟨ξ, rfl⟩
    exact ((e n).symm ξ).2

lemma γ_exact (hPT : D.PoitouTate410b) (n : ℕ) (a : (T.sysHv 2 h2).X n)
    (b : (T.sysHR 2 h3).X n) :
    (T.γL h2 μfin).f n a + (T.γR h3 μfin).f n b = 0 ↔
      ∃ y, (T.resL 2 h1 h2).f n y = a ∧ (T.resR 2 h1 h3).f n y = b := by
  have h := (hPT (T.A n) (T.hA n)).1 ((a, b) : D.Ploc 2 (T.A n))
  have hg : D.gamma2 (T.A n) ((a, b) : D.Ploc 2 (T.A n)) =
      (T.γL h2 μfin).f n a + (T.γR h3 μfin).f n b := rfl
  rw [hg] at h
  refine h.trans ?_
  rw [AddMonoidHom.mem_range]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, congrArg Prod.fst hy, congrArg Prod.snd hy⟩
  · rintro ⟨y, h1, h2⟩
    exact ⟨y, Prod.ext h1 h2⟩

/-- Restriction of equivariant maps to a local group, as an additive map. -/
def homRes (v : D.ι) (A : DiscMod D.G) :
    (A ⟶ D.μ) →+ ((pullbackDisc (D.φv v)).obj A ⟶ (pullbackDisc (D.φv v)).obj D.μ) :=
  (pullbackDisc (D.φv v)).mapAddHom

omit h1 h2 h3 μfin in
lemma homRes_injective (v : D.ι) (A : DiscMod D.G) : Function.Injective (homRes v A) := by
  intro f g h
  apply DiscMod.hom_ext
  intro a
  have := congrArg (fun k : (pullbackDisc (D.φv v)).obj A ⟶ (pullbackDisc (D.φv v)).obj D.μ =>
    k.hom.hom.hom a) h
  exact this

lemma γL_surj (v₀ : D.ι) (hLD : D.LocalDualityH2 v₀) (n : ℕ) :
    Function.Surjective ((T.γL h2 μfin).f n) := by
  intro χ
  let χ0 : (T.A n ⟶ D.μ) →+ Λ₂ := χ
  obtain ⟨χ', hχ'⟩ := exists_extension (homRes v₀ (T.A n)) (homRes_injective v₀ (T.A n)) χ0
  obtain ⟨x, hx⟩ := (hLD (T.A n) (T.hA n)).2 χ'
  classical
  refine ⟨(Pi.single v₀ x : ∀ v, D.Hv v 2 (T.A n)), AddMonoidHom.ext fun φ => ?_⟩
  change (∑ v, D.gammaLoc v (T.A n) ((Pi.single v₀ x : ∀ v, D.Hv v 2 (T.A n)) v)) φ = χ0 φ
  rw [AddMonoidHom.finsetSum_apply, Finset.sum_eq_single v₀
    (fun v _ hv => by rw [Pi.single_eq_of_ne hv, gammaLoc_zero, AddMonoidHom.zero_apply])
    (fun h => absurd (Finset.mem_univ v₀) h), Pi.single_eq_same]
  have h1' := DFunLike.congr_fun hx (homRes v₀ (T.A n) φ)
  have h2' := DFunLike.congr_fun hχ' φ
  exact h1'.trans h2'

end Levels

end GSTower

end ZInQ.Contrib.GaloisPT
