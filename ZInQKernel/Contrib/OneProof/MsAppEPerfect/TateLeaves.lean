import ZInQKernel.Contrib.OneProof.AppEK1.PositivePerfection

/-!
# Tate's theorems for `G_{ℚ,S}` and the residual inputs of the positive complex

Appendix E, Proposition `ex:app-even-scalar`, tex 7466–7484: the positive complex is "the fiber of
ordinary global cochains to the sum of ordinary real cochains", its cohomology vanishes outside
degrees one and two, and "the last assertion uses the usual global-to-real comparison in degrees
greater than two". The finite free model `posCx_gradedModel` takes two cohomological inputs at
each finite level, `hfin` (finiteness) and `hvan` (vanishing above degree three). This file reduces
both, for the positive complex `posCx k S N` of a finite discrete module `N` of `2`-power order, to
one printed theorem.

## The printed leaf

* `MilneADT_I_4_10_rat` — PRINT: Milne, *Arithmetic Duality Theorems*, Thm. I.4.10, for `K = ℚ`
  (one real place), parts (a) finiteness of `H^r(G_{ℚ,S}, M)` and (c) the restriction
  `H^r(G_{ℚ,S}, M) → H^r(G_ℝ, M)` is bijective for `r ≥ 3`. UNREAD.

## PROVED here

* `finite_realCoh` — `H^q(G_ℝ, N)` is finite for finite `N` (no print: `G_ℝ` is finite);
* `posCx_cohAt_finite` — every cohomology group of `C⁺ = posCx k S N` (formed with its own
  differentials, `cohAt`) is finite, from `MilneADT_I_4_10_rat` (a);
* `posCx_cohAt_subsingleton` — it vanishes in degrees `> 3`, from `MilneADT_I_4_10_rat` (c).

The proofs are elementwise on the cone `d(a, u, x) = (da, du, res a − ι u − dx)` with `U = 0`
(`selCx_subsingleton`, `selCx_finite`, stated for any Selmer data with zero local condition), and
on an elementwise reading of Mathlib's homology of a complex of modules (`exists_iCycles_eq'`,
`homologyπ_eq_zero_of`, `exists_d_eq_of_homologyMap_injective`,
`exists_eq_add_d_of_homologyMap_surjective`, `finite_subquotientOf`).

## Relation to `hfin`, `hvan`

`hfin` and `hvan` concern `residualCohomologyAt (posCx A S M) n`, the cohomology of `k ⊗_A C⁺`.
The results here concern the cohomology of `C⁺(N)` for a finite coefficient module `N`; they
discharge `hfin`, `hvan` once `k ⊗_A C⁺(M)` is identified with `C⁺(k ⊗_A M)` (the identification
listed as missing in `PositivePerfection.lean`), which is not done here. The manuscript works over
the layers `K_n` with `r_n` real places; the tree's positive complex is over `ℚ`, with one real
place, and so is the print stated here.

Kinds: one PRINT proposition (`MilneADT_I_4_10_rat`), definitions, and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.MsAppEPerfect

open CategoryTheory NumberField IsDedekindDomain ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Manuscript.RC.Limits ZInQ.Manuscript.AppEK1

/-! ### Elementwise homology of a complex of modules -/

section Homology

variable {k : Type} [CommRing k] {ι : Type} {c : ComplexShape ι}
  (K : HomologicalComplex (ModuleCat.{0} k) c) (n : ι)

theorem iCycles_injective : Function.Injective (K.iCycles n).hom :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

theorem homologyπ_surjective : Function.Surjective (K.homologyπ n).hom :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance

/-- A cocycle is the image of a cycle. -/
theorem exists_iCycles_eq (x : K.X n) (hx : (K.d n (c.next n)).hom x = 0) :
    ∃ z, (K.iCycles n).hom z = x :=
  ⟨(K.sc n).moduleCatCyclesIso.inv ⟨x, hx⟩,
    (K.sc n).moduleCatCyclesIso_inv_iCycles_apply _⟩

theorem exists_iCycles_eq' (j : ι) (hj : c.Rel n j) (x : K.X n) (hx : (K.d n j).hom x = 0) :
    ∃ z, (K.iCycles n).hom z = x := by
  obtain rfl := c.next_eq' hj
  exact exists_iCycles_eq K n x hx

/-- For a short complex of modules, a cycle has zero class iff it is a boundary. -/
theorem sc_homologyπ_eq_zero_iff (S : ShortComplex (ModuleCat.{0} k)) (z : S.cycles) :
    S.homologyπ.hom z = 0 ↔ S.iCycles.hom z ∈ LinearMap.range S.f.hom := by
  have hinj : Function.Injective S.moduleCatHomologyIso.hom.hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  rw [← map_eq_zero_iff _ hinj, ← ModuleCat.comp_apply, S.π_moduleCatCyclesIso_hom,
    ModuleCat.comp_apply, ← S.moduleCatCyclesIso_hom_i_apply z]
  have key : ∀ w : LinearMap.ker S.g.hom,
      (Submodule.Quotient.mk w : _ ⧸ LinearMap.range S.moduleCatToCycles) = 0 ↔
        (w : S.X₂) ∈ LinearMap.range S.f.hom := fun w => by
    rw [Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨y, congrArg Subtype.val hy⟩
    · rintro ⟨y, hy⟩
      exact ⟨y, Subtype.ext hy⟩
  exact key _

theorem homologyπ_eq_zero_iff (z : K.cycles n) :
    (K.homologyπ n).hom z = 0 ↔ (K.iCycles n).hom z ∈ LinearMap.range (K.d (c.prev n) n).hom :=
  sc_homologyπ_eq_zero_iff (K.sc n) z

theorem homologyπ_eq_zero_of (i : ι) (hi : c.Rel i n) (z : K.cycles n) (y : K.X i)
    (hy : (K.d i n).hom y = (K.iCycles n).hom z) : (K.homologyπ n).hom z = 0 := by
  obtain rfl := c.prev_eq' hi
  exact (homologyπ_eq_zero_iff K n z).2 ⟨y, hy⟩

theorem exists_of_homologyπ_eq_zero (i : ι) (hi : c.Rel i n) (z : K.cycles n)
    (hz : (K.homologyπ n).hom z = 0) : ∃ y : K.X i, (K.d i n).hom y = (K.iCycles n).hom z := by
  obtain rfl := c.prev_eq' hi
  exact (homologyπ_eq_zero_iff K n z).1 hz

theorem iCycles_d_apply (j : ι) (z : K.cycles n) : (K.d n j).hom ((K.iCycles n).hom z) = 0 := by
  rw [← ModuleCat.comp_apply, HomologicalComplex.iCycles_d]
  rfl

variable {K} {L : HomologicalComplex (ModuleCat.{0} k) c} (φ : K ⟶ L)

theorem homologyMap_π_apply (z : K.cycles n) :
    (HomologicalComplex.homologyMap φ n).hom ((K.homologyπ n).hom z) =
      (L.homologyπ n).hom ((HomologicalComplex.cyclesMap φ n).hom z) := by
  rw [← ModuleCat.comp_apply, HomologicalComplex.homologyπ_naturality]
  rfl

theorem iCycles_cyclesMap_apply (z : K.cycles n) :
    (L.iCycles n).hom ((HomologicalComplex.cyclesMap φ n).hom z) =
      (φ.f n).hom ((K.iCycles n).hom z) := by
  rw [← ModuleCat.comp_apply, HomologicalComplex.cyclesMap_i]
  rfl

/-- **Injectivity on cohomology, elementwise**: if `φ` is injective on `Hⁿ`, a cocycle `a` whose
image is a coboundary is a coboundary. -/
theorem exists_d_eq_of_homologyMap_injective
    (hinj : Function.Injective (HomologicalComplex.homologyMap φ n).hom)
    (i j : ι) (hi : c.Rel i n) (hj : c.Rel n j) (a : K.X n) (ha : (K.d n j).hom a = 0)
    (y : L.X i) (hy : (φ.f n).hom a = (L.d i n).hom y) : ∃ b : K.X i, (K.d i n).hom b = a := by
  obtain ⟨z, rfl⟩ := exists_iCycles_eq' K n j hj a ha
  have h0 : (HomologicalComplex.homologyMap φ n).hom ((K.homologyπ n).hom z) = 0 := by
    rw [homologyMap_π_apply]
    refine homologyπ_eq_zero_of L n i hi _ y ?_
    rw [iCycles_cyclesMap_apply, hy]
  rw [← map_zero (HomologicalComplex.homologyMap φ n).hom] at h0
  exact exists_of_homologyπ_eq_zero K n i hi z (hinj h0)

/-- **Surjectivity on cohomology, elementwise**: if `φ` is surjective on `Hⁿ`, every cocycle of
the target is the image of a cocycle up to a coboundary. -/
theorem exists_eq_add_d_of_homologyMap_surjective
    (hsurj : Function.Surjective (HomologicalComplex.homologyMap φ n).hom)
    (i j : ι) (hi : c.Rel i n) (hj : c.Rel n j) (x : L.X n) (hx : (L.d n j).hom x = 0) :
    ∃ a : K.X n, (∀ j', (K.d n j').hom a = 0) ∧
      ∃ y : L.X i, x = (φ.f n).hom a + (L.d i n).hom y := by
  obtain ⟨zL, rfl⟩ := exists_iCycles_eq' L n j hj x hx
  obtain ⟨h', hh'⟩ := hsurj ((L.homologyπ n).hom zL)
  obtain ⟨z, rfl⟩ := homologyπ_surjective K n h'
  refine ⟨(K.iCycles n).hom z, fun j' => iCycles_d_apply K n j' z, ?_⟩
  rw [homologyMap_π_apply] at hh'
  have h0 : (L.homologyπ n).hom (zL - (HomologicalComplex.cyclesMap φ n).hom z) = 0 := by
    rw [map_sub, hh', sub_self]
  obtain ⟨y, hy⟩ := exists_of_homologyπ_eq_zero L n i hi _ h0
  refine ⟨y, ?_⟩
  rw [hy, map_sub, iCycles_cyclesMap_apply]
  abel

variable (K) in
/-- **Finiteness passes from `Hⁿ` to a subquotient `ker d / im f`** whenever `im f` contains the
boundaries. -/
theorem finite_subquotientOf [Finite (K.homology n)] (j : ι) (hj : c.Rel n j) {V : Type}
    [AddCommGroup V] [Module k V] (f : V →ₗ[k] K.X n)
    (hf : LinearMap.range (K.d (c.prev n) n).hom ≤ LinearMap.range f) :
    Finite (subquotientOf f (K.d n j).hom) := by
  have hπ := homologyπ_surjective K n
  refine Finite.of_surjective (fun h => Submodule.Quotient.mk
    ⟨(K.iCycles n).hom (Function.surjInv hπ h), iCycles_d_apply K n j _⟩) fun q => ?_
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨z, rfl⟩ := exists_iCycles_eq' K n j hj x hx
  refine ⟨(K.homologyπ n).hom z, ?_⟩
  refine (Submodule.Quotient.eq _).2 ?_
  have h0 : (K.homologyπ n).hom (Function.surjInv hπ ((K.homologyπ n).hom z) - z) = 0 := by
    rw [map_sub, Function.surjInv_eq hπ, sub_self]
  obtain ⟨y, hy⟩ := hf ((homologyπ_eq_zero_iff K n _).1 h0)
  refine ⟨y, ?_⟩
  rw [hy, map_sub]
  rfl

end Homology

/-! ### Cohomology of a relation-indexed complex and of a cone with zero local condition -/

section Cone

variable {k : Type} [CommRing k]

/-- **The cohomology of a `GCx` in degree `n`**, formed with its own differentials: the kernel of
`d : Xⁿ → Xⁿ⁺¹` modulo the image of `d : Xⁿ⁻¹ → Xⁿ` (the shape of `residualCohomologyAt`). -/
abbrev cohAt (X : GCx k) (n : ℤ) : Type :=
  subquotientOf (X.d (n - 1) n (by omega)) (X.d n (n + 1) rfl)

theorem d_eq_zero_congr (X : GCx k) {i j j' : ℤ} (h : i + 1 = j) (h' : i + 1 = j') (x : X.X i) :
    X.d i j h x = 0 ↔ X.d i j' h' x = 0 := by
  subst h; subst h'; rfl

theorem cohAt_mk_eq_zero (X : GCx k) (n : ℤ) (w : LinearMap.ker (X.d n (n + 1) rfl))
    (c : X.X (n - 1)) (hc : X.d (n - 1) n (by omega) c = w.1) :
    (Submodule.Quotient.mk w : cohAt X n) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 ⟨c, hc⟩

/-- Cohomology in a degree with finite term is finite. -/
theorem cohAt_finite_of_finite_X (X : GCx k) (n : ℤ) [Finite (X.X n)] : Finite (cohAt X n) :=
  Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)

/-- Finiteness of `cohAt` may be checked with the incoming differential indexed by any `p` with
`p + 1 = n`. -/
theorem cohAt_finite_of_pred (X : GCx k) (n p : ℤ) (hp : p + 1 = n)
    (h : Finite (subquotientOf (X.d p n hp) (X.d n (n + 1) rfl))) : Finite (cohAt X n) := by
  obtain rfl : p = n - 1 := by omega
  exact h

/-- **Injectivity input** at degree `q` for Selmer data `G --res--> L`: a global `q`-cocycle whose
restriction is a local coboundary is a global coboundary (indices are free variables tied by
equations, so that the statement applies to any index expressions). -/
def ResInj (D : SelData k) (q : ℤ) : Prop :=
  ∀ (p r q' : ℤ) (hpq : p + 1 = q) (hqr : q + 1 = r) (hq' : q = q') (a : D.G.X q),
    D.G.d q r hqr a = 0 → ∀ y : D.L.X p, D.res.f q q' hq' a = D.L.d p q' (by omega) y →
      ∃ b : D.G.X p, D.G.d p q hpq b = a

/-- **Surjectivity input** at degree `m`: every local `m`-cocycle is the restriction of a global
`m`-cocycle up to a local coboundary. -/
def ResSurj (D : SelData k) (m : ℤ) : Prop :=
  ∀ (p m₁ : ℤ) (hp : p + 1 = m) (h : m + 1 = m₁) (x : D.L.X m), D.L.d m m₁ h x = 0 →
    ∃ c : D.G.X m, (∀ (m₂ : ℤ) (h₂ : m + 1 = m₂), D.G.d m m₂ h₂ c = 0) ∧
      ∃ y : D.L.X p, x = D.res.f m m rfl c + D.L.d p m hp y

/-- **Vanishing of the cone's cohomology** from injectivity in degree `n` and surjectivity in
degree `n − 1`, for a zero local condition. PROVED: a cocycle `(a, 0, x)` has `da = 0` and
`res a = dx`, so `a = db`; then `x − res b` is a local cocycle, `= res c + dy` with `dc = 0`; and
`(a, 0, x) = d(b + c, 0, −y)`. -/
theorem selCx_subsingleton (D : SelData k) (hU : ∀ i, Subsingleton (D.U.X i)) (n : ℤ)
    (hinj : ResInj D n) (hsurj : ResSurj D (n - 1)) : Subsingleton (cohAt (selCx D) n) := by
  refine subsingleton_of_forall_eq 0 fun q => ?_
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨⟨a, u, x⟩, hw⟩ := w
  have hw' : selD D n (n + 1) rfl (a, u, x) = 0 := hw
  have h1 : D.G.d n (n + 1) rfl a = 0 := congrArg Prod.fst hw'
  have h3 : D.res.f n (n + 1 - 1) (by omega) a - D.ι.f n (n + 1 - 1) (by omega) u -
      D.L.d (n - 1) (n + 1 - 1) (by omega) x = 0 := congrArg (fun z => z.2.2) hw'
  obtain rfl : u = 0 := Subsingleton.elim _ _
  rw [map_zero, sub_zero, sub_eq_zero] at h3
  obtain ⟨b, hb⟩ := hinj (n - 1) (n + 1) (n + 1 - 1) (by omega) rfl (by omega) a h1 x h3
  set x' : D.L.X (n - 1) := x - D.res.f (n - 1) (n - 1) rfl b with hx'
  have hcomm := D.res.comm (n - 1) n (n - 1) (n + 1 - 1) rfl (by omega) (by omega) (by omega) b
  have hx'c : D.L.d (n - 1) (n + 1 - 1) (by omega) x' = 0 := by
    rw [hx', map_sub, ← hcomm, hb, h3, sub_self]
  obtain ⟨c, hc, y, hy⟩ := hsurj (n - 1 - 1) (n + 1 - 1) (by omega) (by omega) x' hx'c
  refine cohAt_mk_eq_zero _ n _ (b + c, 0, -y) ?_
  change selD D (n - 1) n _ (b + c, 0, -y) = (a, 0, x)
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change D.G.d (n - 1) n _ (b + c) = a
    rw [map_add, hb, hc n (by omega), add_zero]
  · exact Subsingleton.elim _ _
  · change D.res.f (n - 1) (n - 1) _ (b + c) - D.ι.f (n - 1) (n - 1) _ 0 -
      D.L.d (n - 1 - 1) (n - 1) _ (-y) = x
    rw [map_add, map_zero, sub_zero, map_neg, sub_neg_eq_add, add_assoc, ← hy, hx']
    abel

/-- **Finiteness of the cone's cohomology** from finiteness of global `Hⁿ` and local `Hⁿ⁻¹`, for
a zero local condition. PROVED: `[(a, 0, x)] ↦ [a]` has fibres that are translates of the image of
local `Hⁿ⁻¹`, `[x'] ↦ [(0, 0, x')]`. -/
theorem selCx_finite (D : SelData k) (hU : ∀ i, Subsingleton (D.U.X i)) (n : ℤ)
    [Finite (cohAt D.G n)] [Finite (cohAt D.L (n - 1))] : Finite (cohAt (selCx D) n) := by
  classical
  have mkC := Submodule.Quotient.mk_surjective ((LinearMap.range ((selCx D).d (n - 1) n
    (by omega))).comap (LinearMap.ker ((selCx D).d n (n + 1) rfl)).subtype)
  have mkL := Submodule.Quotient.mk_surjective ((LinearMap.range (D.L.d (n - 1 - 1) (n - 1)
    (by omega))).comap (LinearMap.ker (D.L.d (n - 1) (n - 1 + 1) rfl)).subtype)
  let fstK : LinearMap.ker ((selCx D).d n (n + 1) rfl) → LinearMap.ker (D.G.d n (n + 1) rfl) :=
    fun w => ⟨w.1.1, congrArg Prod.fst (show selD D n (n + 1) rfl w.1 = 0 from w.2)⟩
  let F : cohAt (selCx D) n → cohAt D.G n := fun q =>
    Submodule.Quotient.mk (fstK (Function.surjInv mkC q))
  have hGm : ∀ γ : cohAt D.L (n - 1), ((0, 0, ((Function.surjInv mkL γ : LinearMap.ker
      (D.L.d (n - 1) (n - 1 + 1) rfl)) : D.L.X (n - 1))) : selT D n) ∈
        LinearMap.ker ((selCx D).d n (n + 1) rfl) := fun γ => by
    have hx : D.L.d (n - 1) (n + 1 - 1) (by omega)
        ((Function.surjInv mkL γ : LinearMap.ker (D.L.d (n - 1) (n - 1 + 1) rfl)) :
          D.L.X (n - 1)) = 0 :=
      (d_eq_zero_congr D.L rfl (by omega) _).1 (Function.surjInv mkL γ).2
    change selD D n (n + 1) rfl (0, 0, _) = 0
    refine Prod.ext (map_zero _) (Prod.ext (map_zero _) ?_)
    change D.res.f n (n + 1 - 1) _ 0 - D.ι.f n (n + 1 - 1) _ 0 -
      D.L.d (n - 1) (n + 1 - 1) _ _ = 0
    rw [map_zero, map_zero, hx, sub_zero, sub_zero]
  let Gm : cohAt D.L (n - 1) → cohAt (selCx D) n := fun γ =>
    Submodule.Quotient.mk ⟨_, hGm γ⟩
  let Ψ : cohAt D.G n × cohAt D.L (n - 1) → cohAt (selCx D) n := fun βγ =>
    if h : ∃ q, F q = βγ.1 then h.choose + Gm βγ.2 else 0
  refine Finite.of_surjective Ψ fun q => ?_
  have hex : ∃ q', F q' = F q := ⟨q, rfl⟩
  set q0 := hex.choose with hq0
  have hF : F q0 = F q := hex.choose_spec
  set w := Function.surjInv mkC q with hw
  set w0 := Function.surjInv mkC q0 with hw0
  have hqw : q = Submodule.Quotient.mk w := (Function.surjInv_eq mkC q).symm
  have hq0w : q0 = Submodule.Quotient.mk w0 := (Function.surjInv_eq mkC q0).symm
  obtain ⟨b, hb⟩ := (Submodule.Quotient.eq _).1 hF.symm
  change D.G.d (n - 1) n _ b = w.1.1 - w0.1.1 at hb
  have hw3 := congrArg (fun z => z.2.2) (show selD D n (n + 1) rfl w.1 = 0 from w.2)
  have hw03 := congrArg (fun z => z.2.2) (show selD D n (n + 1) rfl w0.1 = 0 from w0.2)
  change D.res.f n (n + 1 - 1) _ w.1.1 - D.ι.f n (n + 1 - 1) _ w.1.2.1 -
      D.L.d (n - 1) (n + 1 - 1) _ w.1.2.2 = 0 at hw3
  change D.res.f n (n + 1 - 1) _ w0.1.1 - D.ι.f n (n + 1 - 1) _ w0.1.2.1 -
      D.L.d (n - 1) (n + 1 - 1) _ w0.1.2.2 = 0 at hw03
  rw [Subsingleton.elim w.1.2.1 0, map_zero, sub_zero, sub_eq_zero] at hw3
  rw [Subsingleton.elim w0.1.2.1 0, map_zero, sub_zero, sub_eq_zero] at hw03
  have hcomm := D.res.comm (n - 1) n (n - 1) (n + 1 - 1) rfl (by omega) (by omega) (by omega) b
  set x'' : D.L.X (n - 1) := w.1.2.2 - w0.1.2.2 - D.res.f (n - 1) (n - 1) rfl b with hx''
  have hx''c : D.L.d (n - 1) (n + 1 - 1) (by omega) x'' = 0 := by
    rw [hx'', map_sub, map_sub, ← hcomm, hb, ← hw3, ← hw03, map_sub, sub_self]
  let γ : cohAt D.L (n - 1) :=
    Submodule.Quotient.mk ⟨x'', (d_eq_zero_congr D.L rfl (by omega) x'').2 hx''c⟩
  refine ⟨(F q, γ), ?_⟩
  change (if h : ∃ q', F q' = F q then h.choose + Gm γ else 0) = q
  split_ifs
  change q0 + Gm γ = q
  obtain ⟨y, hy⟩ := (Submodule.Quotient.eq _).1 (Function.surjInv_eq mkL γ)
  change D.L.d (n - 1 - 1) (n - 1) _ y = (Function.surjInv mkL γ).1 - x'' at hy
  rw [hqw, hq0w, ← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
  refine ⟨(-b, 0, -y), ?_⟩
  change selD D (n - 1) n _ (-b, 0, -y) = (show selT D n from w0.1) +
    (0, 0, (Function.surjInv mkL γ).1) - (show selT D n from w.1)
  refine Prod.ext ?_ (Prod.ext (Subsingleton.elim _ _) ?_)
  · change D.G.d (n - 1) n _ (-b) = w0.1.1 + 0 - w.1.1
    rw [map_neg, hb]
    abel
  · change D.res.f (n - 1) (n - 1) _ (-b) - D.ι.f (n - 1) (n - 1) _ 0 -
      D.L.d (n - 1 - 1) (n - 1) _ (-y) = w0.1.2.2 + (Function.surjInv mkL γ).1 - w.1.2.2
    rw [map_neg, map_zero, map_neg, hy, hx'']
    abel

/-- **Cohomology of `natCx K` is finite** when every `Hᵐ(K)` is. PROVED (`finite_subquotientOf`;
negative degrees have zero terms). -/
theorem natCx_cohAt_finite (K : CochainComplex (ModuleCat.{0} k) ℕ)
    (hK : ∀ m, Finite (K.homology m)) (n : ℤ) : Finite (cohAt (natCx K) n) := by
  match n with
  | Int.ofNat 0 =>
    refine cohAt_finite_of_pred _ _ (Int.negSucc 0) rfl ?_
    have := hK 0
    refine finite_subquotientOf K 0 1 rfl (0 : natX K (Int.negSucc 0) →ₗ[k] K.X 0) ?_
    rw [K.shape _ _ (fun h => Nat.succ_ne_zero _ h)]
    simp
  | Int.ofNat (m + 1) =>
    refine cohAt_finite_of_pred _ _ (Int.ofNat m) rfl ?_
    have := hK (m + 1)
    refine finite_subquotientOf K (m + 1) (m + 1 + 1) rfl (K.d m (m + 1)).hom ?_
    rw [(ComplexShape.up ℕ).prev_eq' (show m + 1 = m + 1 from rfl)]
  | Int.negSucc m =>
    have : Finite ((natCx K).X (Int.negSucc m)) := inferInstanceAs (Finite PUnit)
    exact cohAt_finite_of_finite_X _ _

end Cone

/-! ### The printed theorem: Tate's global theorems for `G_{ℚ,S}` -/

/-- **PRINT — Milne, *Arithmetic Duality Theorems*, Ch. I, Theorem 4.10 (I.4.10), parts (a) and
(c), for `K = ℚ` and finite discrete modules of `2`-power order.** UNREAD (no lawful copy was
consulted; the statement below is the theorem as it is usually quoted, and the subpart labels are
not verified).

Milne: let `S` be a set of primes of `K` containing the archimedean primes and those dividing `m`,
and `M` a finite `G_S`-module of order `m`. (a) The groups `H^r(G_S, M)` are finite for all `r`.
(c) For `r ≥ 3`, restriction `H^r(G_S, M) → ⊕_{v real} H^r(K_v, M)` is an isomorphism.

Specialization: `K = ℚ`, with exactly one real place, local group `G_ℝ` acting through the real
localization `realLocMap S : G_ℝ → G_{ℚ,S}` (`ResMod`); `S` a finite set of finite primes
containing the primes above `2`, so that it contains the primes dividing the order of `M` (a
power of `2`, as `M` is finite and killed by `2^e`); the archimedean place is always allowed to ramify in the tree's `G_{ℚ,S}`, `unramifiedOutside`
imposing no condition at infinity. `H^r` is the tree's continuous cochain cohomology
`contCohomology` and the restriction is `homologyMap (resCochains (realLocMap S))`; for `k = ℤ`
this is `realRes`. The cohomology is stated for any coefficient ring `k` acting on `M`
compatibly: the underlying cochain groups, differentials and maps of `contCochains k G M` do not
depend on `k` (only the scalar action does), so the `k`-statement says the same about the same
abelian groups as the statement for `k = ℤ`; it adds no content.

The repo's `MilneADT_I_4_10_totallyComplex` (stated with Mathlib's `continuousCohomology`) is the
same printed theorem specialized to fields without real places, where the right side of (c) is
zero; it does not apply to `ℚ`. -/
def MilneADT_I_4_10_rat : Prop :=
  ∀ (k : Type) [CommRing k] (S : Set (HeightOneSpectrum (𝓞 ℚ))), S.Finite →
    (∀ v : HeightOneSpectrum (𝓞 ℚ), (2 : 𝓞 ℚ) ∈ v.asIdeal → v ∈ S) →
    ∀ (M : Type) [AddCommGroup M] [Module k M] [DistribMulAction (GKS ℚ S) M]
      [SMulCommClass (GKS ℚ S) k M] [TopologicalSpace M] [DiscreteTopology M]
      [ContinuousSMul (GKS ℚ S) M], Finite M → (∃ e : ℕ, ∀ x : M, (2 ^ e : ℕ) • x = 0) →
      (∀ r : ℕ, Finite (contCohomology k (GKS ℚ S) M r)) ∧
      (∀ r : ℕ, 3 ≤ r → Function.Bijective
        (HomologicalComplex.homologyMap (resCochains (k := k) (M := M) (realLocMap S)) r).hom)

/-! ### The positive complex: finiteness and vanishing above degree three -/

section Positive

variable {k : Type} [CommRing k] {S : Set (HeightOneSpectrum (𝓞 ℚ))}
  (N : Type) [AddCommGroup N] [Module k N] [DistribMulAction (GKS ℚ S) N]
  [SMulCommClass (GKS ℚ S) k N] [TopologicalSpace N] [DiscreteTopology N]
  [ContinuousSMul (GKS ℚ S) N]

/-- Continuous cochains of a finite group with finite values form finite modules. -/
theorem finite_contCochains_X_GR [Finite N] (q : ℕ) :
    Finite ((contCochains k GR (ResMod (realLocMap S) N)).X q) :=
  have : Finite ((groupCohomology.inhomogeneousCochains
      (rep k GR (ResMod (realLocMap S) N))).X q) :=
    inferInstanceAs (Finite ((Fin q → GR) → N))
  Subtype.finite

/-- **Real cohomology of a finite module is finite**: `H^q(G_ℝ, N)` is finite. PROVED (no print:
`G_ℝ` is finite, so every cochain module is finite, and cohomology is a subquotient). -/
theorem finite_realCoh [Finite N] (q : ℕ) :
    Finite (contCohomology k GR (ResMod (realLocMap S) N) q) := by
  have := finite_contCochains_X_GR (k := k) (S := S) N q
  have : Finite ((contCochains k GR (ResMod (realLocMap S) N)).cycles q) :=
    Finite.of_injective _ (iCycles_injective _ q)
  exact Finite.of_surjective _ (homologyπ_surjective _ q)

theorem posData_U_subsingleton (i : ℤ) : Subsingleton ((posData k S N).U.X i) :=
  inferInstanceAs (Subsingleton (Unit → PUnit))

/-- The injectivity input for `C⁺` in degree `q ≥ 3`, from bijectivity of restriction. -/
theorem posData_resInj
    (hbij : ∀ r : ℕ, 3 ≤ r → Function.Bijective
      (HomologicalComplex.homologyMap (resCochains (k := k) (M := N) (realLocMap S)) r).hom)
    (q : ℤ) (hq : 3 ≤ q) : ResInj (posData k S N) q := by
  intro p r q' hpq hqr hq' a ha y hy
  subst hpq hqr hq'
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, p = m := ⟨p.toNat, by omega⟩
  have hy' := congrFun hy ()
  exact exists_d_eq_of_homologyMap_injective (m + 1) (resCochains (realLocMap S))
    (hbij (m + 1) (by omega)).1 m (m + 1 + 1) rfl rfl a ha (y ()) hy'

/-- The surjectivity input for `C⁺` in degree `m ≥ 3`, from bijectivity of restriction. -/
theorem posData_resSurj
    (hbij : ∀ r : ℕ, 3 ≤ r → Function.Bijective
      (HomologicalComplex.homologyMap (resCochains (k := k) (M := N) (realLocMap S)) r).hom)
    (m : ℤ) (hm : 3 ≤ m) : ResSurj (posData k S N) m := by
  intro p m₁ hp h x hx
  subst hp h
  obtain ⟨m', rfl⟩ : ∃ m' : ℕ, p = m' := ⟨p.toNat, by omega⟩
  obtain ⟨a, ha, y, hy⟩ := exists_eq_add_d_of_homologyMap_surjective
    (m' + 1) (resCochains (realLocMap S)) (hbij (m' + 1) (by omega)).2 m' (m' + 1 + 1) rfl rfl
    (x ()) (congrFun hx ())
  refine ⟨a, fun m₂ h₂ => ?_, fun _ => y, funext fun _ => hy⟩
  subst h₂
  exact ha _

variable (k) in
/-- **The cohomology of the positive complex is finite in every degree** (tex 7466–7484; the input
`hfin` of `posCx_gradedModel` for the coefficient module `N`). PROVED from
`MilneADT_I_4_10_rat` (a) and `finite_realCoh`. -/
theorem posCx_cohAt_finite (hT : MilneADT_I_4_10_rat) (hS : S.Finite)
    (h2 : ∀ v : HeightOneSpectrum (𝓞 ℚ), (2 : 𝓞 ℚ) ∈ v.asIdeal → v ∈ S) [Finite N] {e : ℕ}
    (he : ∀ x : N, (2 ^ e : ℕ) • x = 0) (n : ℤ) : Finite (cohAt (posCx k S N) n) := by
  have hfin := (hT k S hS h2 N ‹Finite N› ⟨e, he⟩).1
  have : Finite (cohAt (posData k S N).G n) := natCx_cohAt_finite _ hfin n
  have : Finite ((posData k S N).L.X (n - 1)) := by
    change Finite (Unit → natX (contCochains k GR (ResMod (realLocMap S) N)) (n - 1))
    match n - 1 with
    | Int.ofNat q =>
      have := finite_contCochains_X_GR (k := k) (S := S) N q
      exact inferInstanceAs (Finite (Unit → (contCochains k GR (ResMod (realLocMap S) N)).X q))
    | Int.negSucc _ => exact inferInstanceAs (Finite (Unit → PUnit))
  have : Finite (cohAt (posData k S N).L (n - 1)) := cohAt_finite_of_finite_X _ _
  exact selCx_finite (posData k S N) (posData_U_subsingleton N) n

variable (k) in
/-- **The cohomology of the positive complex vanishes above degree three** (tex 7482–7484, "the
usual global-to-real comparison in degrees greater than two"; the input `hvan` of
`posCx_gradedModel` for the coefficient module `N`). PROVED from `MilneADT_I_4_10_rat` (c):
injectivity of restriction in degree `n ≥ 4` and surjectivity in degree `n − 1 ≥ 3`. -/
theorem posCx_cohAt_subsingleton (hT : MilneADT_I_4_10_rat) (hS : S.Finite)
    (h2 : ∀ v : HeightOneSpectrum (𝓞 ℚ), (2 : 𝓞 ℚ) ∈ v.asIdeal → v ∈ S) [Finite N] {e : ℕ}
    (he : ∀ x : N, (2 ^ e : ℕ) • x = 0) (n : ℤ) (hn : 3 < n) :
    Subsingleton (cohAt (posCx k S N) n) := by
  have hbij := (hT k S hS h2 N ‹Finite N› ⟨e, he⟩).2
  exact selCx_subsingleton (posData k S N) (posData_U_subsingleton N) n
    (posData_resInj N hbij n (by omega)) (posData_resSurj N hbij (n - 1) (by omega))

end Positive

end ZInQ.Contrib.MsAppEPerfect
