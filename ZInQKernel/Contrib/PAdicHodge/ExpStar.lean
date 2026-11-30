import ZInQKernel.Contrib.PAdicHodge.BlochKato

/-!
# Kato's dual exponential `exp*`

For a topological `ℚ_p`-representation `V` of `G_K` and an additive character `ψ` of `G_K` (in the
application `log χ_cyc`), the interface's `KatoFormulaInput ψ V` says that every continuous cocycle `c` is in
Kato's relation `1 ⊗ c(g) − ψ(g) · d = g b − b` (`b ∈ B_dR⁺ ⊗ V`) with some `d ∈ Fil⁰ D_dR(V)`, and that
`d ↦ [g ↦ ψ(g) d]` is injective on `D_dR(V)` into `H¹(G_K, B_dR ⊗ V)` (coboundary form). This is the
form in which Kato, *p-adic Hodge theory and values of zeta functions of modular forms*, Astérisque 295
(2004), §9.3, and Berger, *Bloch and Kato's exponential map: three explicit formulas*, II.5, define
`exp* : H¹(K, V) → Fil⁰ D_dR(V)`.

* `katoRel_unique` (PROVED): the relation determines `d` (from `kappa_inj`).
* `katoRel_add`, `katoRel_smul`, `katoRel_zero_of_mem_B1` (PROVED): the relation is linear, and a
  coboundary is in relation with `0`.
* `katoRel_of_mk_eq` (PROVED): the relation depends only on the class of the cocycle.
* `expStar V hK : H1 V →ₗ[ℚ_p] Fil V 0` (a definition) and `katoRel_expStar` (PROVED): the class of `c`
  goes to the `d` in relation with `c`; `expStar_unique` (PROVED).
* `ker_expStar` (PROVED): `ker exp* = H¹_g(K, V)` (Berger, II.5, the kernel of `exp*`), again from
  `kappa_inj`.
-/

universe u

noncomputable section

namespace ZInQ.Contrib.PAdicHodge

open ZInQ.Contrib.G9.PkgI4
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
  {ψ : GK p K →* Multiplicative ℚ_[p]} {V : TopRep.{u} ℚ_[p] (GK p K)}

section Rel

/-- **The relation determines `d`** (PROVED): two `d` in relation with the same cocycle differ by an
element `d₁ − d₂` with `ψ(g) (d₁ − d₂) = g b − b`, which vanishes by `kappa_inj`. -/
theorem katoRel_unique (hK : KatoFormulaInput ψ V) {c : Z1 V} {d₁ d₂ : Fil V 0}
    (h₁ : KatoRel ψ V c d₁) (h₂ : KatoRel ψ V c d₂) : d₁ = d₂ := by
  obtain ⟨b₁, hb₁⟩ := h₁
  obtain ⟨b₂, hb₂⟩ := h₂
  have h0 := hK.kappa_inj ((d₁ : DdR V) - (d₂ : DdR V))
    ⟨tensorSubIncl _ V b₂ - tensorSubIncl _ V b₁, fun g => by
      have e₁ := hb₁ g
      have e₂ := hb₂ g
      rw [Submodule.coe_sub, smul_sub, map_sub]
      linear_combination (norm := abel) e₂ - e₁⟩
  exact Subtype.ext (sub_eq_zero.mp h0)

/-- The relation is additive. -/
theorem katoRel_add {c₁ c₂ : Z1 V} {d₁ d₂ : Fil V 0} (h₁ : KatoRel ψ V c₁ d₁) (h₂ : KatoRel ψ V c₂ d₂) :
    KatoRel ψ V (c₁ + c₂) (d₁ + d₂) := by
  obtain ⟨b₁, hb₁⟩ := h₁
  obtain ⟨b₂, hb₂⟩ := h₂
  refine ⟨b₁ + b₂, fun g => ?_⟩
  have e₁ := hb₁ g
  have e₂ := hb₂ g
  change (1 : BdR p) ⊗ₜ ((c₁ : GK p K → V) g + (c₂ : GK p K → V) g) -
      (ψ g).toAdd • (((d₁ : DdR V) : BdR p ⊗[ℚ_[p]] V) + ((d₂ : DdR V) : BdR p ⊗[ℚ_[p]] V)) = _
  rw [TensorProduct.tmul_add, smul_add, map_add, map_add]
  linear_combination (norm := abel) e₁ + e₂

/-- The relation is `ℚ_p`-linear. -/
theorem katoRel_smul (r : ℚ_[p]) {c : Z1 V} {d : Fil V 0} (h : KatoRel ψ V c d) :
    KatoRel ψ V (r • c) (r • d) := by
  obtain ⟨b, hb⟩ := h
  refine ⟨r • b, fun g => ?_⟩
  have e := hb g
  change (1 : BdR p) ⊗ₜ (r • (c : GK p K → V) g) -
      (ψ g).toAdd • (r • ((d : DdR V) : BdR p ⊗[ℚ_[p]] V)) = _
  rw [map_smul, map_smul, TensorProduct.tmul_smul]
  linear_combination (norm := module) r • e

/-- **A coboundary is in relation with `0`**: `b = 1 ⊗ v` for `c(g) = g v − v`. -/
theorem katoRel_zero_of_mem_B1 {c : Z1 V} (hc : c ∈ B1 V) : KatoRel ψ V c 0 := by
  obtain ⟨v, hv⟩ := hc
  refine ⟨(1 : bdRPlusSub p) ⊗ₜ v, fun g => ?_⟩
  have h1 : tensorSubIncl (bdRPlusSub p) V ((1 : bdRPlusSub p) ⊗ₜ v) = (1 : BdR p) ⊗ₜ v := rfl
  rw [h1, hv g, TensorProduct.tmul_sub, Submodule.coe_zero, Submodule.coe_zero, smul_zero, sub_zero]
  congr 1
  exact tensorMk_equivariant V g v

end Rel

section Def

/-- `exp*` on cocycles: the `d` in Kato's relation with `c` (chosen; unique by `katoRel_unique`). -/
def expStarZFun (hK : KatoFormulaInput ψ V) (c : Z1 V) : Fil V 0 := Classical.choose (hK.exists_d c)

theorem katoRel_expStarZFun (hK : KatoFormulaInput ψ V) (c : Z1 V) :
    KatoRel ψ V c (expStarZFun hK c) :=
  Classical.choose_spec (hK.exists_d c)

theorem expStarZFun_add (hK : KatoFormulaInput ψ V) (c₁ c₂ : Z1 V) :
    expStarZFun hK (c₁ + c₂) = expStarZFun hK c₁ + expStarZFun hK c₂ :=
  katoRel_unique hK (katoRel_expStarZFun hK (c₁ + c₂))
    (katoRel_add (katoRel_expStarZFun hK c₁) (katoRel_expStarZFun hK c₂))

theorem expStarZFun_smul (hK : KatoFormulaInput ψ V) (r : ℚ_[p]) (c : Z1 V) :
    expStarZFun hK (r • c) = r • expStarZFun hK c :=
  katoRel_unique hK (katoRel_expStarZFun hK (r • c)) (katoRel_smul r (katoRel_expStarZFun hK c))

/-- **The relation only depends on the class** of the cocycle (PROVED): a coboundary is in relation
with `0`. -/
theorem katoRel_of_mk_eq {c c' : Z1 V} (hcc : (Submodule.Quotient.mk c : H1 V) = Submodule.Quotient.mk c')
    {d : Fil V 0} (h : KatoRel ψ V c' d) : KatoRel ψ V c d := by
  have hβ : c - c' ∈ B1 V := (Submodule.Quotient.eq (B1 V)).mp hcc
  have h2 := katoRel_add h (katoRel_zero_of_mem_B1 hβ)
  rwa [add_sub_cancel, add_zero] at h2

/-- A chosen representative of a class. -/
def h1Rep (x : H1 V) : Z1 V := Classical.choose (Submodule.Quotient.mk_surjective (B1 V) x)

theorem mk_h1Rep (x : H1 V) : (Submodule.Quotient.mk (h1Rep x) : H1 V) = x :=
  Classical.choose_spec (Submodule.Quotient.mk_surjective (B1 V) x)

variable (V) in
/-- **Kato's dual exponential** `exp* : H¹(K, V) → Fil⁰ D_dR(V)` (a definition): the class of `c` goes to
the unique `d` in Kato's relation with `c`. -/
def expStar (hK : KatoFormulaInput ψ V) : H1 V →ₗ[ℚ_[p]] Fil V 0 where
  toFun x := expStarZFun hK (h1Rep x)
  map_add' x y := katoRel_unique hK (katoRel_expStarZFun hK (h1Rep (x + y)))
    (katoRel_of_mk_eq (by rw [mk_h1Rep, Submodule.Quotient.mk_add, mk_h1Rep, mk_h1Rep])
      (katoRel_add (katoRel_expStarZFun hK (h1Rep x)) (katoRel_expStarZFun hK (h1Rep y))))
  map_smul' r x := katoRel_unique hK (katoRel_expStarZFun hK (h1Rep (r • x)))
    (katoRel_of_mk_eq (by rw [mk_h1Rep, Submodule.Quotient.mk_smul, mk_h1Rep])
      (katoRel_smul r (katoRel_expStarZFun hK (h1Rep x))))

/-- **`exp*` satisfies Kato's relation** (PROVED). -/
theorem katoRel_expStar (hK : KatoFormulaInput ψ V) (c : Z1 V) :
    KatoRel ψ V c (expStar V hK (Submodule.Quotient.mk c)) :=
  katoRel_of_mk_eq (mk_h1Rep _).symm (katoRel_expStarZFun hK _)

/-- **`exp*` is the unique map satisfying Kato's relation** (PROVED). -/
theorem expStar_unique (hK : KatoFormulaInput ψ V) {c : Z1 V} {d : Fil V 0} (h : KatoRel ψ V c d) :
    expStar V hK (Submodule.Quotient.mk c) = d :=
  katoRel_unique hK (katoRel_expStar hK c) h

/-- A cocycle in relation with `0` gives a class of `H¹_g`. -/
theorem mk_mem_H1g_of_katoRel_zero {c : Z1 V} (h : KatoRel ψ V c 0) :
    (Submodule.Quotient.mk c : H1 V) ∈ H1g V := by
  obtain ⟨b, hb⟩ := h
  refine mem_H1KerOf_mk (bdRTensorAct V) _ (tensorMk_equivariant V) c (tensorSubIncl _ V b) fun g => ?_
  have e := hb g
  have h0 : (((0 : Fil V 0) : DdR V) : BdR p ⊗[ℚ_[p]] V) = 0 := rfl
  rw [h0, smul_zero, sub_zero] at e
  exact e

/-- For a class of `H¹_g`, the `d` in relation with its cocycle vanishes (by `kappa_inj`). -/
theorem eq_zero_of_katoRel_of_mem_H1g (hK : KatoFormulaInput ψ V) {c : Z1 V} {d : Fil V 0}
    (h : KatoRel ψ V c d) (hc : (Submodule.Quotient.mk c : H1 V) ∈ H1g V) : d = 0 := by
  obtain ⟨c', ⟨m, hm⟩, hcc'⟩ := hc
  obtain ⟨b, hb⟩ := h
  have hcc : c - c' ∈ B1 V := (Submodule.Quotient.eq (B1 V)).mp hcc'.symm
  obtain ⟨v, hv⟩ := hcc
  have hd := hK.kappa_inj (d : DdR V)
    ⟨m + (1 : BdR p) ⊗ₜ v - tensorSubIncl _ V b, fun g => by
      have e := hb g
      have e' := hm g
      have ev := hv g
      have hsub : (c : GK p K → V) g = (c' : GK p K → V) g + (V.ρ g v - v) := by
        rw [← ev]
        change (c : GK p K → V) g = (c' : GK p K → V) g + ((c : GK p K → V) g - (c' : GK p K → V) g)
        abel
      have h1v : bdRTensorAct V g ((1 : BdR p) ⊗ₜ v) = (1 : BdR p) ⊗ₜ V.ρ g v :=
        (tensorMk_equivariant V g v).symm
      rw [hsub, TensorProduct.tmul_add, TensorProduct.tmul_sub] at e
      change (1 : BdR p) ⊗ₜ (c' : GK p K → V) g = _ at e'
      rw [map_sub, map_add, h1v]
      linear_combination (norm := abel) e' - e⟩
  exact Subtype.ext hd

/-- **`exp* x = 0 ↔ x ∈ H¹_g(K, V)`** (PROVED; Berger, II.5, the kernel of `exp*`). A class is killed
by `exp*` iff its cocycle is in relation with `0`, i.e. becomes a coboundary in `B_dR ⊗ V`; conversely,
for a class of `H¹_g` the relation `1 ⊗ c(g) − ψ(g) d = g b − b` and `1 ⊗ c(g) = g m − m` give
`ψ(g) d = g(m − b) − (m − b)`, so `d = 0` by `kappa_inj`. -/
theorem expStar_eq_zero_iff (hK : KatoFormulaInput ψ V) (x : H1 V) :
    expStar V hK x = 0 ↔ x ∈ H1g V := by
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective (B1 V) x
  constructor
  · intro h0
    have h := katoRel_expStar hK c
    rw [h0] at h
    exact mk_mem_H1g_of_katoRel_zero h
  · exact eq_zero_of_katoRel_of_mem_H1g hK (katoRel_expStar hK c)

/-- **`ker exp* = H¹_g(K, V)`** (PROVED). -/
theorem ker_expStar (hK : KatoFormulaInput ψ V) : LinearMap.ker (expStar V hK) = H1g V :=
  Submodule.ext fun x => (LinearMap.mem_ker).trans (expStar_eq_zero_iff hK x)

end Def

end ZInQ.Contrib.PAdicHodge

end
