import ZInQKernel.Contrib.OneProof.GaloisRestrictionExt
import ZInQKernel.Contrib.OneProof.TopDegreeDescentFinite
import ZInQKernel.Contrib.OneProof.GaloisLimitLayer

/-! # Poitou–Tate data and literature statements over an abstract `G_S`

`GSData` packages a profinite-type group `G` (in the application `G_S = Gal(K_S/ℚ)`), finitely
many local groups `G_v` (the finite places `v ∈ S`) and the real decomposition group `G_ℝ` (the image of
`Gal(ℂ/ℝ)`, a finite subgroup), with continuous homomorphisms to `G`, a coefficient module `μ` (the `2`-power roots of unity of `K_S`),
the target `Λ₂ = ℚ₂/ℤ₂` for the invariants, and the local invariants
`inv_v : H²(G_v, μ) → Λ`, `inv_ℝ : H²(G_ℝ, μ) → Λ`.

Cohomology is `H^q(G, A) = Ext^q(ℤ, A)` in discrete modules; localization is restriction
`resExt` along the local maps (Milne ADT I §4, `β^r`; NSW (8.6.2), `λ^i`).

Native maps (no literature input):
* `loc D q A : H^q(G, A) → ∏_v H^q(G_v, A) × H^q(G_ℝ, A)`, `Sha D q A = ker (loc D q A)`;
* `gamma2 D A : ∏_v H²(G_v, A) × H²(G_ℝ, A) → Hom(Hom_G(A, μ), Λ)`,
  `x ↦ (φ ↦ Σ_v inv_v(φ_* x_v) + inv_ℝ(φ_* x_ℝ))`. Since the cup product with a class of degree
  `0` (an equivariant map `φ : A → μ`) is the map induced by `φ`, this is Milne's `γ²` (the dual
  of the localization `β⁰` of `H⁰(G, A^D) = Hom_G(A, μ)` composed with local duality), and it is
  natural in `A` by construction (`gamma2_natural`).

Literature statements (as `Prop`s, consumed as hypotheses):
* `PoitouTate410b` — Milne, *Arithmetic Duality Theorems* (2nd ed.), I Thm 4.10(b) at `r = 2`
  (equivalently NSW (8.6.10)): `Im β² = Ker γ²` and `γ²` is surjective;
* `PoitouTate867` — NSW (8.6.7) (Poitou–Tate duality; with the p. 488 remark for finite `A`):
  `Ш²(G, A) ≃ Ш¹(G, A^D)^∨` for finite `A`;
* `FiniteCohGS` — NSW (8.3.20)(i), Milne ADT I 4.15: `H^q(G_S, A)` is finite for finite `A`;
* `FiniteCohLocal` — finiteness of local cohomology of finite modules (NSW (7.1.8)(iii));
* `LocalDualityH2` — local duality NSW (7.2.6) in degree `2`: `x ↦ (φ ↦ inv_v(φ_* x))` is a
  bijection `H²(G_v, A) ≃ Hom(Hom_{G_v}(A, μ), Λ)`.
Naturality of the isomorphism in `PoitouTate867` is NOT part of these statements; it is the
separate obligation `ShaPairingNatural` (stated for a tower in a later file).
-/

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.TopDegreeDescent

noncomputable section

namespace ZInQ.Contrib.GaloisPT

/-- The abstract Poitou–Tate setting (see the module docstring). -/
structure GSData where
  G : Type
  [grp : Group G]
  [top : TopologicalSpace G]
  [tg : IsTopologicalGroup G]
  [hext : HasExt.{0} (DiscMod G)]
  ι : Type
  [fin : Fintype ι]
  Gv : ι → Type
  [grpv : ∀ v, Group (Gv v)]
  [topv : ∀ v, TopologicalSpace (Gv v)]
  [tgv : ∀ v, IsTopologicalGroup (Gv v)]
  [hextv : ∀ v, HasExt.{0} (DiscMod (Gv v))]
  φv : ∀ v, Gv v →ₜ* G
  /-- the image of `Gal(ℂ/ℝ)` (a decomposition group at the real place), a finite subgroup -/
  Hreal : Subgroup G
  [finReal : Finite Hreal]
  [hextR : HasExt.{0} (DiscMod Hreal)]
  μ : DiscMod G
  invv : ∀ v, Ext.{0} (trivialZDisc (Gv v)) ((pullbackDisc (φv v)).obj μ) 2 →+ Λ₂
  invR : Ext.{0} (trivialZDisc Hreal) ((pullbackDisc (subgroupIncl Hreal)).obj μ) 2 →+ Λ₂

namespace GSData

attribute [instance] grp top tg hext fin grpv topv tgv hextv finReal hextR

variable (D : GSData)

/-- The real decomposition group `G_ℝ`. -/
abbrev GR : Type := ↥D.Hreal

/-- Its inclusion. -/
abbrev φR : D.GR →ₜ* D.G := subgroupIncl D.Hreal

/-- `H^q(G, A)`. -/
abbrev H (q : ℕ) (A : DiscMod D.G) : Type := Ext.{0} (trivialZDisc D.G) A q

/-- `H^q(G_v, A)`. -/
abbrev Hv (v : D.ι) (q : ℕ) (A : DiscMod D.G) : Type :=
  Ext.{0} (trivialZDisc (D.Gv v)) ((pullbackDisc (D.φv v)).obj A) q

/-- `H^q(G_ℝ, A)`. -/
abbrev HR (q : ℕ) (A : DiscMod D.G) : Type :=
  Ext.{0} (trivialZDisc D.GR) ((pullbackDisc D.φR).obj A) q

/-- The product of the local groups `P^q = ∏_v H^q(G_v, A) × H^q(G_ℝ, A)`. -/
abbrev Ploc (q : ℕ) (A : DiscMod D.G) : Type := (∀ v, D.Hv v q A) × D.HR q A

/-- **Localization** `β^q : H^q(G, A) → P^q`. -/
def loc (q : ℕ) (A : DiscMod D.G) : D.H q A →+ D.Ploc q A :=
  AddMonoidHom.prod (AddMonoidHom.pi fun v => resExt (D.φv v) A q) (resExt D.φR A q)

lemma loc_apply (q : ℕ) (A : DiscMod D.G) (x : D.H q A) :
    D.loc q A x = (fun v => resExt (D.φv v) A q x, resExt D.φR A q x) := rfl

/-- `Ш^q(G, A) = ker β^q`. -/
abbrev Sha (q : ℕ) (A : DiscMod D.G) : AddSubgroup (D.H q A) := (D.loc q A).ker

/-- The local component of `γ²`: `φ ↦ inv_v(φ_* x)`. -/
def gammaLoc (v : D.ι) (A : DiscMod D.G) (x : D.Hv v 2 A) : (A ⟶ D.μ) →+ Λ₂ where
  toFun φ := D.invv v (extMap (trivialZDisc (D.Gv v)) 2 ((pullbackDisc (D.φv v)).map φ) x)
  map_zero' := by
    rw [Functor.map_zero, extMap_apply, Ext.mk₀_zero, Ext.comp_zero, map_zero]
  map_add' φ ψ := by
    rw [Functor.map_add, extMap_apply, Ext.mk₀_add, Ext.comp_add, map_add, extMap_apply,
      extMap_apply]

/-- The real component of `γ²`. -/
def gammaR (A : DiscMod D.G) (x : D.HR 2 A) : (A ⟶ D.μ) →+ Λ₂ where
  toFun φ := D.invR (extMap (trivialZDisc D.GR) 2 ((pullbackDisc D.φR).map φ) x)
  map_zero' := by
    rw [Functor.map_zero, extMap_apply, Ext.mk₀_zero, Ext.comp_zero, map_zero]
  map_add' φ ψ := by
    rw [Functor.map_add, extMap_apply, Ext.mk₀_add, Ext.comp_add, map_add, extMap_apply,
      extMap_apply]

/-- `γ² : P² → Hom(Hom_G(A, μ), Λ)`, the sum of the local pairings with `H⁰(G, A^D)`. -/
def gamma2 (A : DiscMod D.G) : D.Ploc 2 A →+ ((A ⟶ D.μ) →+ Λ₂) where
  toFun x := (∑ v, D.gammaLoc v A (x.1 v)) + D.gammaR A x.2
  map_zero' := by
    ext φ
    simp [gammaLoc, gammaR]
  map_add' x y := by
    ext φ
    simp only [gammaLoc, gammaR, Prod.fst_add, Prod.snd_add, Pi.add_apply, AddMonoidHom.add_apply,
      AddMonoidHom.finsetSum_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_add,
      Finset.sum_add_distrib]
    abel

lemma gamma2_apply (A : DiscMod D.G) (x : D.Ploc 2 A) (φ : A ⟶ D.μ) :
    D.gamma2 A x φ = (∑ v, D.invv v (extMap (trivialZDisc (D.Gv v)) 2
      ((pullbackDisc (D.φv v)).map φ) (x.1 v))) +
      D.invR (extMap (trivialZDisc D.GR) 2 ((pullbackDisc D.φR).map φ) x.2) := by
  simp [gamma2, gammaLoc, gammaR]

/-- The map `P^q(A) → P^q(B)` induced by a morphism `u : A ⟶ B`. -/
def plocMap (q : ℕ) {A B : DiscMod D.G} (u : A ⟶ B) : D.Ploc q A →+ D.Ploc q B where
  toFun x := (fun v => extMap (trivialZDisc (D.Gv v)) q ((pullbackDisc (D.φv v)).map u) (x.1 v),
    extMap (trivialZDisc D.GR) q ((pullbackDisc D.φR).map u) x.2)
  map_zero' := by
    ext <;> simp
  map_add' x y := by
    ext <;> simp

lemma gammaLoc_natural (v : D.ι) {A B : DiscMod D.G} (u : A ⟶ B) (x : D.Hv v 2 A)
    (φ : B ⟶ D.μ) :
    D.gammaLoc v B (extMap (trivialZDisc (D.Gv v)) 2 ((pullbackDisc (D.φv v)).map u) x) φ =
      D.gammaLoc v A x (u ≫ φ) := by
  simp only [gammaLoc, AddMonoidHom.coe_mk, ZeroHom.coe_mk, extMap_apply, Functor.map_comp]
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]

lemma gammaR_natural {A B : DiscMod D.G} (u : A ⟶ B) (x : D.HR 2 A) (φ : B ⟶ D.μ) :
    D.gammaR B (extMap (trivialZDisc D.GR) 2 ((pullbackDisc D.φR).map u) x) φ =
      D.gammaR A x (u ≫ φ) := by
  simp only [gammaR, AddMonoidHom.coe_mk, ZeroHom.coe_mk, extMap_apply, Functor.map_comp]
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]

/-- **Naturality of `γ²`**: for `u : A ⟶ B`, `γ²_B (u_* x) (φ) = γ²_A x (u ≫ φ)`. -/
theorem gamma2_natural {A B : DiscMod D.G} (u : A ⟶ B) (x : D.Ploc 2 A) (φ : B ⟶ D.μ) :
    D.gamma2 B (D.plocMap 2 u x) φ = D.gamma2 A x (u ≫ φ) := by
  rw [gamma2_apply, gamma2_apply]
  simp only [plocMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, extMap_apply, Functor.map_comp]
  congr 1
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
  · rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]

/-! ### Literature statements -/

/-- **Milne, ADT I Thm 4.10(b), `r = 2`** (equivalently NSW (8.6.10)): for a finite
`G_S`-module `A` of `2`-power order, `Im β² = Ker γ²` and `γ²` is surjective. Milne's text:
"(b) The map β⁰_S(K, M) is injective and γ²_S(K, M^D) is surjective; for r = 0, 1, 2,
Im(β^r_S(K, M)) = Ker(γ^r_S(K, M^D))". -/
def PoitouTate410b : Prop :=
  ∀ A : DiscMod D.G, IsFinTwo A →
    (∀ y : D.Ploc 2 A, D.gamma2 A y = 0 ↔ y ∈ (D.loc 2 A).range) ∧
      Function.Surjective (D.gamma2 A)

/-- **NSW (8.6.7) (Poitou–Tate duality)**, for finite `A` of `2`-power order: a perfect pairing
`Ш¹(G_S, A′) × Ш²(G_S, A) → ℚ/ℤ` (perfect: it induces isomorphisms onto the duals), recorded as
the isomorphism `Ш²(G_S, A) ≃ Ш¹(G_S, A′)^∨`, `A′ = Hom(A, μ)`. -/
def PoitouTate867 : Prop :=
  ∀ (A : DiscMod D.G) (hA : IsFinTwo A),
    Nonempty (D.Sha 2 A ≃+ (D.Sha 1 (dualTwo A hA.1 D.μ) →+ Λ₂))

/-- **NSW (8.3.20)(i)**, Milne ADT I 4.15: `H^q(G_S, A)` is finite for finite `A` of
`2`-power order. -/
def FiniteCohGS : Prop := ∀ A : DiscMod D.G, IsFinTwo A → ∀ q, Finite (D.H q A)

/-- Finiteness of local cohomology of finite modules, NSW (7.1.8)(iii), p. 376: "If A is a
finite G_k-module of order prime to char(k), then the groups Hⁱ(k, A) are finite for all
i ≥ 0". -/
def FiniteCohLocal : Prop := ∀ (v : D.ι) (A : DiscMod D.G), IsFinTwo A → ∀ q, Finite (D.Hv v q A)

/-- The local pairing `H²(G_v, A) → Hom(Hom_{G_v}(A, μ), Λ₂)`, `x ↦ (φ ↦ inv_v(φ_* x))`. -/
def localPairing (v : D.ι) (A : DiscMod D.G) (x : D.Hv v 2 A) :
    ((pullbackDisc (D.φv v)).obj A ⟶ (pullbackDisc (D.φv v)).obj D.μ) →+ Λ₂ where
  toFun φ := D.invv v (extMap (trivialZDisc (D.Gv v)) 2 φ x)
  map_zero' := by
    rw [extMap_apply, Ext.mk₀_zero, Ext.comp_zero, map_zero]
  map_add' φ ψ := by
    rw [extMap_apply, Ext.mk₀_add, Ext.comp_add, map_add, extMap_apply, extMap_apply]

/-- **Local duality in degree two** (NSW (7.2.6)) at the finite place `v`: the pairing with
`H⁰(G_v, A^D) = Hom_{G_v}(A, μ)` through `inv_v` is perfect on the `H²` side, i.e.
`x ↦ (φ ↦ inv_v(φ_* x))` is a bijection `H²(G_v, A) ≃ Hom(Hom_{G_v}(A, μ), Λ₂)`. -/
def LocalDualityH2 (v : D.ι) : Prop :=
  ∀ A : DiscMod D.G, IsFinTwo A → Function.Bijective (D.localPairing v A)

/-! ### Functoriality of `Ш` and the dual module -/

/-- Localization commutes with the maps induced by a morphism. -/
lemma loc_extMap (q : ℕ) {A B : DiscMod D.G} (f : A ⟶ B) (x : D.H q A) :
    D.loc q B (extMap (trivialZDisc D.G) q f x) = D.plocMap q f (D.loc q A x) := by
  simp only [loc_apply, plocMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, resExt_extMap]

/-- The map `Ш^q(A) → Ш^q(B)` induced by `f : A ⟶ B`. -/
def shaMap (q : ℕ) {A B : DiscMod D.G} (f : A ⟶ B) : D.Sha q A →+ D.Sha q B :=
  ((extMap (trivialZDisc D.G) q f).comp (D.Sha q A).subtype).codRestrict _ fun x => by
    change D.loc q B (extMap (trivialZDisc D.G) q f x.1) = 0
    rw [loc_extMap, x.2, map_zero]

lemma coe_shaMap (q : ℕ) {A B : DiscMod D.G} (f : A ⟶ B) (x : D.Sha q A) :
    (D.shaMap q f x : D.H q B) = extMap (trivialZDisc D.G) q f x := rfl

/-- The dual map `Hom(X, μ) → Hom(Y, μ)`, `φ ↦ φ ∘ f`, for `f : Y ⟶ X`. -/
def dualModMap {X Y : DiscMod D.G} (hX : Finite X.obj.V) (hY : Finite Y.obj.V) (f : Y ⟶ X) :
    dualTwo X hX D.μ ⟶ dualTwo Y hY D.μ :=
  haveI := hX
  haveI := hY
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom (LinearMap.toAddMonoidHom
        (LinearMap.lcomp ℤ D.μ.obj.V f.hom.hom.hom.toIntLinearMap))
      comm := fun g => by
        ext φ
        apply ZInQ.Contrib.DiscreteTensor.ihom_ext
        intro y
        change (D.μ.obj.ρ g).asHom.hom (ZInQ.Contrib.DiscreteTensor.ihomEv φ
            ((X.obj.ρ g⁻¹).asHom.hom (f.hom.hom.hom y))) =
          (D.μ.obj.ρ g).asHom.hom (ZInQ.Contrib.DiscreteTensor.ihomEv φ
            (f.hom.hom.hom ((Y.obj.ρ g⁻¹).asHom.hom y)))
        rw [hom_ρ_apply f.hom g⁻¹ y] }

/-- **Naturality of the Poitou–Tate pairing along a tower** (the one open obligation besides the
literature statements). For a tower `u n : A (n+1) ⟶ A n` of finite modules and a family of
isomorphisms `e n : Ш²(A n) ≃ Ш¹(A n ^D)^∨` (as given by `PoitouTate867`), compatibility with
the transition maps: `⟨y, u x⟩ₙ = ⟨u^D y, x⟩ₙ₊₁`.

This naturality is NOT printed in the sources: NSW (8.6.7) and Milne ADT I 4.10(a) only assert
a canonical perfect pairing; the sentence on NSW p. 488 calls it "natural" without stating
functoriality. It is our step, to be discharged natively later from the cup-product
characterization of the pairing in (8.6.7), or from the explicit cocycle pairing of (8.6.8)
(p. 487), together with the naturality of localization, connecting maps and `inv`. -/
def ShaPairingNatural (A : ℕ → DiscMod D.G) (hA : ∀ n, IsFinTwo (A n))
    (u : ∀ n, A (n + 1) ⟶ A n)
    (e : ∀ n, D.Sha 2 (A n) ≃+ (D.Sha 1 (dualTwo (A n) (hA n).1 D.μ) →+ Λ₂)) : Prop :=
  ∀ n (x : D.Sha 2 (A (n + 1))),
    e n (D.shaMap 2 (u n) x) =
      (e (n + 1) x).comp (D.shaMap 1 (D.dualModMap (hA n).1 (hA (n + 1)).1 (u n)))

end GSData

end ZInQ.Contrib.GaloisPT
