import ZInQKernel.Contrib.OneProof.GaloisTowerSetting
import ZInQKernel.Contrib.OneProof.CoindFiniteSubgroup

/-! # The positive cone at finite levels

Let `G = G_S` (a profinite group: compact, Hausdorff, totally disconnected) with its finite real
decomposition group `G_ℝ = D.Hreal`, and let `M` be a discrete `G`-module. The **positive cone**
is the fibre

  `C⁺(M) = fib (RΓ(G, M) → RΓ(G_ℝ, M))`

of restriction. It is computed by coinduction: the unit `M ⟶ CoInd(res M)`, `m ↦ (g ↦ g • m)`,
is injective, with cokernel `Q(M) = CoInd(res M)/M` (`coindQuot`), and Shapiro's lemma
`H^q(G_ℝ, M) ≅ H^q(G, CoInd(res M))` (`shapiroFinExt`) carries the map induced by the unit to the
restriction map (`shapiroFinExt_symm_unit`). Hence `RΓ(G, CoInd(res M)) ≃ RΓ(G_ℝ, M)`, so
`C⁺(M)[1] ≃ RΓ(G, Q(M))`, i.e. `H^{q+1}(C⁺(M)) = H^q(G, Q(M))`, and the long exact sequence
of the short exact sequence `0 → M → CoInd(res M) → Q(M) → 0` becomes the long exact sequence
of the cone

  `H⁰(G, M) → H⁰(G_ℝ, M) → H⁰(G, Q) → H¹(G, M) → H¹(G_ℝ, M) → H¹(G, Q) → H²(G, M) → H²(G_ℝ, M)`,

with maps `res`, `coneA` (Shapiro followed by the projection to `Q`), `coneB` (the connecting
map: Yoneda product with the extension class) — `coneA_ker_eq`, `coneB_ker_eq`, `resExt_ker_eq`.

Along a tower `u n : A (n+1) ⟶ A n` of finite modules of `2`-power order (`GSTower`), the groups
`H^q(G, Q(A n))` form an inverse system of finite groups killed by `2^{k n}` (`GSTower.sysQ`):
`Q(A n)` is a quotient of `CoInd(res (A n))`, which is killed by `2^{k n}` together with `A n`,
and finiteness follows from the exact sequence `H^q(G_ℝ, A n) → H^q(G, Q) → H^{q+1}(G, A n)`.
The maps of the cone sequence are morphisms of systems (by naturality of Shapiro, of the
projection, and of extension classes for the morphism of short exact sequences induced by
`u n`), and the levelwise exactness is packaged in `GSTower.ConeLevels`, in the form consumed
by the cone fields of `PTLevels`.

References: Serre, *Galois Cohomology*, I.2.5; Neukirch–Schmidt–Wingberg, *Cohomology of Number
Fields*, (1.6.4) and the modified cohomology of (8.6).
-/

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.TopDegreeDescent

noncomputable section

namespace ZInQ.Contrib.GaloisPT

/-- A group sitting in an exact sequence `X → Y → Z` between finite groups is finite. -/
lemma finite_of_ker_eq_range {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (f : X →+ Y) (g : Y →+ Z) (h : g.ker = f.range) [Finite X] [Finite Z] : Finite Y := by
  have hK : Finite g.ker := h ▸ Finite.of_surjective _ f.rangeRestrict_surjective
  have hQ : Finite (Y ⧸ g.ker) :=
    Finite.of_injective (QuotientAddGroup.kerLift g) (QuotientAddGroup.kerLift_injective g)
  apply Nat.finite_of_card_ne_zero
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup g.ker]
  exact Nat.mul_ne_zero (Nat.card_pos (α := Y ⧸ g.ker)).ne' (Nat.card_pos (α := g.ker)).ne'

namespace GSData

variable (D : GSData)

/-- The coinduced module `CoInd(res M)` from the real decomposition group. -/
abbrev coindR (A : DiscMod D.G) : DiscMod D.G := (coindFin D.Hreal).obj ((pullbackDisc D.φR).obj A)

/-- The cokernel `Q(M) = CoInd(res M)/M` of the unit. -/
abbrev quotR (A : DiscMod D.G) : DiscMod D.G := coindQuot D.Hreal A

/-- The unit sequence `0 → M → CoInd(res M) → Q(M) → 0`. -/
abbrev sesR (A : DiscMod D.G) : ShortComplex (DiscMod D.G) :=
  ShortComplex.mk (coindUnit D.Hreal A) (coindQuotπ D.Hreal A) (cokernel.condition _)

lemma sesR_shortExact (A : DiscMod D.G) : (D.sesR A).ShortExact := coindSESObj_shortExact D.Hreal A

/-- The morphism of unit sequences induced by `f : A ⟶ B`. -/
abbrev sesRMap {A B : DiscMod D.G} (f : A ⟶ B) : D.sesR A ⟶ D.sesR B where
  τ₁ := f
  τ₂ := (coindFin D.Hreal).map ((pullbackDisc D.φR).map f)
  τ₃ := coindQuotMap D.Hreal f
  comm₁₂ := coindUnit_naturality D.Hreal f
  comm₂₃ := (coindQuotπ_naturality D.Hreal f).symm

/-- The connecting map `H^q(G, Q(M)) → H^r(G, M)` (`r = q + 1`) of the unit sequence: Yoneda
product with its extension class. Under `H^q(G, Q(M)) = H^{q+1}(C⁺(M))` it is the map
`H^{q+1}(C⁺) → H^{q+1}(G, M)` of the fibre sequence. -/
def coneB (A : DiscMod D.G) (q r : ℕ) (h : q + 1 = r) : D.H q (D.quotR A) →+ D.H r A :=
  (D.sesR_shortExact A).extClass.postcomp (trivialZDisc D.G) h

lemma coneB_apply (A : DiscMod D.G) (q r : ℕ) (h : q + 1 = r) (x : D.H q (D.quotR A)) :
    D.coneB A q r h x = x.comp (D.sesR_shortExact A).extClass h := rfl

variable [CompactSpace D.G] [TotallyDisconnectedSpace D.G] [T2Space D.G]

/-- Shapiro's lemma `H^q(G_ℝ, M) ≃ H^q(G, CoInd(res M))`. -/
def shR (A : DiscMod D.G) (q : ℕ) : D.HR q A ≃+ D.H q (D.coindR A) :=
  shapiroFinExt D.Hreal ((pullbackDisc D.φR).obj A) q

/-- Under Shapiro's lemma the map induced by the unit is restriction to `G_ℝ`. -/
lemma shR_symm_unit (A : DiscMod D.G) (q : ℕ) (x : D.H q A) :
    (D.shR A q).symm (extMap (trivialZDisc D.G) q (coindUnit D.Hreal A) x) =
      resExt D.φR A q x :=
  shapiroFinExt_symm_unit D.Hreal A q x

/-- The map `H^q(G_ℝ, M) → H^q(G, Q(M))`: Shapiro followed by the projection
`CoInd(res M) → Q(M)`. Under `H^q(G, Q(M)) = H^{q+1}(C⁺(M))` it is the boundary map
`H^q(G_ℝ, M) → H^{q+1}(C⁺)` of the fibre sequence. -/
def coneA (A : DiscMod D.G) (q : ℕ) : D.HR q A →+ D.H q (D.quotR A) :=
  (extMap (trivialZDisc D.G) q (coindQuotπ D.Hreal A)).comp (D.shR A q).toAddMonoidHom

lemma coneA_apply (A : DiscMod D.G) (q : ℕ) (x : D.HR q A) :
    D.coneA A q x = extMap (trivialZDisc D.G) q (coindQuotπ D.Hreal A) (D.shR A q x) := rfl

/-- **Exactness at `H^q(G_ℝ, M)`**: `ker coneA = im res`. -/
theorem coneA_ker_eq (A : DiscMod D.G) (q : ℕ) :
    (D.coneA A q).ker = (resExt D.φR A q).range := by
  ext x
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range, coneA_apply, extMap_apply]
  constructor
  · intro hx
    obtain ⟨z, hz⟩ := Ext.covariant_sequence_exact₂ (trivialZDisc D.G) (D.sesR_shortExact A)
      (D.shR A q x) hx
    refine ⟨z, ?_⟩
    rw [← D.shR_symm_unit, extMap_apply]
    change (D.shR A q).symm (z.comp (Ext.mk₀ (D.sesR A).f) (add_zero q)) = x
    rw [hz, AddEquiv.symm_apply_apply]
  · rintro ⟨z, rfl⟩
    rw [← D.shR_symm_unit, AddEquiv.apply_symm_apply, ← extMap_apply, ← extMap_comp]
    have h0 : coindUnit D.Hreal A ≫ coindQuotπ D.Hreal A = 0 := (D.sesR A).zero
    rw [h0, extMap_zero]

/-- **Exactness at `H^q(G, Q(M))`**: `ker coneB = im coneA`. -/
theorem coneB_ker_eq (A : DiscMod D.G) (q r : ℕ) (h : q + 1 = r) :
    (D.coneB A q r h).ker = (D.coneA A q).range := by
  ext x
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range, coneB_apply]
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ (trivialZDisc D.G) (D.sesR_shortExact A)
      x h hx
    refine ⟨(D.shR A q).symm y, ?_⟩
    rw [coneA_apply, AddEquiv.apply_symm_apply, extMap_apply]
    exact hy
  · rintro ⟨w, rfl⟩
    rw [coneA_apply, extMap_apply]
    change ((D.shR A q w).comp (Ext.mk₀ (D.sesR A).g) (add_zero q)).comp
      (D.sesR_shortExact A).extClass h = 0
    rw [Ext.comp_assoc_of_second_deg_zero, (D.sesR_shortExact A).comp_extClass, Ext.comp_zero]

/-- **Exactness at `H^r(G, M)`** (`r = q + 1`): `ker res = im coneB`. -/
theorem resExt_ker_eq (A : DiscMod D.G) (q r : ℕ) (h : q + 1 = r) :
    (resExt D.φR A r).ker = (D.coneB A q r h).range := by
  ext y
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
  constructor
  · intro hy
    rw [← D.shR_symm_unit, AddEquiv.map_eq_zero_iff, extMap_apply] at hy
    obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₁ (trivialZDisc D.G) (D.sesR_shortExact A)
      y hy h
    exact ⟨x, hx⟩
  · rintro ⟨x, rfl⟩
    rw [← D.shR_symm_unit, AddEquiv.map_eq_zero_iff, extMap_apply, coneB_apply]
    change (x.comp (D.sesR_shortExact A).extClass h).comp (Ext.mk₀ (D.sesR A).f) (add_zero r) = 0
    rw [Ext.comp_assoc_of_third_deg_zero, (D.sesR_shortExact A).extClass_comp, Ext.comp_zero]

/-- Naturality of `coneA` in the module: `Q(f)_* ∘ coneA = coneA ∘ (res f)_*`. -/
lemma coneA_natural {A B : DiscMod D.G} (f : A ⟶ B) (q : ℕ) (x : D.HR q A) :
    extMap (trivialZDisc D.G) q (coindQuotMap D.Hreal f) (D.coneA A q x) =
      D.coneA B q (extMap (trivialZDisc D.GR) q ((pullbackDisc D.φR).map f) x) := by
  rw [coneA_apply, coneA_apply, ← extMap_comp, coindQuotπ_naturality, extMap_comp, shR, shR,
    shapiroFinExt_extMap]

omit [CompactSpace D.G] [TotallyDisconnectedSpace D.G] [T2Space D.G] in
/-- Naturality of the connecting map in the module (naturality of extension classes for the
morphism of unit sequences induced by `f`): `f_* ∘ coneB = coneB ∘ Q(f)_*`. -/
lemma coneB_natural {A B : DiscMod D.G} (f : A ⟶ B) (q r : ℕ) (h : q + 1 = r)
    (x : D.H q (D.quotR A)) :
    extMap (trivialZDisc D.G) r f (D.coneB A q r h x) =
      D.coneB B q r h (extMap (trivialZDisc D.G) q (coindQuotMap D.Hreal f) x) := by
  rw [coneB_apply, coneB_apply, extMap_apply, extMap_apply]
  change (x.comp (D.sesR_shortExact A).extClass h).comp (Ext.mk₀ (D.sesRMap f).τ₁) (add_zero r) =
    (x.comp (Ext.mk₀ (D.sesRMap f).τ₃) (add_zero q)).comp (D.sesR_shortExact B).extClass h
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_second_deg_zero,
    ShortComplex.ShortExact.extClass_naturality]

end GSData

namespace GSTower

variable {D : GSData} (T : GSTower D)

/-- `Q(A n)` is killed by `2^{k n}`: it is a quotient of `CoInd(res (A n))`, which is killed by
`2^{k n}` since `A n` is. -/
lemma quotR_kill (n : ℕ) :
    ∑ _i ∈ Finset.range (2 ^ T.k n), 𝟙 (D.quotR (T.A n)) = 0 := by
  have hA : ∑ _i ∈ Finset.range (2 ^ T.k n), 𝟙 ((pullbackDisc D.φR).obj (T.A n)) = 0 :=
    sum_id_eq_zero (A := (pullbackDisc D.φR).obj (T.A n)) _ (T.hk n)
  have hC : ∑ _i ∈ Finset.range (2 ^ T.k n), 𝟙 (D.coindR (T.A n)) = 0 := by
    calc ∑ _i ∈ Finset.range (2 ^ T.k n), 𝟙 (D.coindR (T.A n))
        = ∑ _i ∈ Finset.range (2 ^ T.k n),
            (coindFin D.Hreal).map (𝟙 ((pullbackDisc D.φR).obj (T.A n))) := by
          exact Finset.sum_congr rfl fun _ _ => ((coindFin D.Hreal).map_id _).symm
      _ = (coindFin D.Hreal).map
            (∑ _i ∈ Finset.range (2 ^ T.k n), 𝟙 ((pullbackDisc D.φR).obj (T.A n))) :=
          (Functor.map_sum _ _ _).symm
      _ = 0 := by rw [hA, Functor.map_zero]
  have : Epi (coindQuotπ D.Hreal (T.A n)) := (D.sesR_shortExact (T.A n)).epi_g
  apply (cancel_epi (coindQuotπ D.Hreal (T.A n))).1
  rw [Preadditive.comp_sum, comp_zero]
  have e : ∑ _i ∈ Finset.range (2 ^ T.k n), coindQuotπ D.Hreal (T.A n) ≫ 𝟙 _ =
      (∑ _i ∈ Finset.range (2 ^ T.k n), 𝟙 (D.coindR (T.A n))) ≫ coindQuotπ D.Hreal (T.A n) := by
    rw [Preadditive.sum_comp]
    simp only [Category.comp_id, Category.id_comp]
  rw [e, hC, zero_comp]

variable [CompactSpace D.G] [TotallyDisconnectedSpace D.G] [T2Space D.G]

/-- The system `n ↦ H^q(G, Q(A n)) = H^{q+1}(C⁺(A n))`, with transitions induced by `u n`. -/
def sysQ (q : ℕ) (h1 : D.FiniteCohGS) (h3 : D.FiniteCohReal) : FinSys where
  X n := D.H q (D.quotR (T.A n))
  t n := extMap (trivialZDisc D.G) q (coindQuotMap D.Hreal (T.u n))
  k := T.k
  hk n := ext_nsmul_eq_zero _ q _ (T.quotR_kill n)
  fin n := by
    have := h3 _ (T.hA n) q
    have := h1 _ (T.hA n) (q + 1)
    exact finite_of_ker_eq_range (D.coneA (T.A n) q) (D.coneB (T.A n) q (q + 1) rfl)
      (D.coneB_ker_eq (T.A n) q (q + 1) rfl)

/-- `coneA` along the tower: `H^q(G_ℝ, A n) → H^q(G, Q(A n))` as a morphism of systems
(naturality of Shapiro and of the projection `CoInd(res M) → Q(M)`). -/
def coneAHom (q : ℕ) (h1 : D.FiniteCohGS) (h3 : D.FiniteCohReal) :
    FinSys.Hom (T.sysHR q h3) (T.sysQ q h1 h3) where
  f n := D.coneA (T.A n) q
  comm n x := D.coneA_natural (T.u n) q x

/-- The connecting map along the tower: `H^q(G, Q(A n)) → H^r(G, A n)` as a morphism of systems
(naturality of extension classes for the morphism of unit sequences induced by `u n`). -/
def coneBHom (q r : ℕ) (h : q + 1 = r) (h1 : D.FiniteCohGS) (h3 : D.FiniteCohReal) :
    FinSys.Hom (T.sysQ q h1 h3) (T.sysH r h1) where
  f n := D.coneB (T.A n) q r h
  comm n x := D.coneB_natural (T.u n) q r h x

/-- **The positive cone at finite levels.** Along the tower `A n`, the long exact sequence of
`C⁺(A n) = fib (RΓ(G, A n) → RΓ(G_ℝ, A n))`, with `H^{q+1}(C⁺) = H^q(G, Q(A n))`:

  `H⁰(G) →a0 H⁰(G_ℝ) →aP H⁰(G, Q) →πP H¹(G) →ρ H¹(G_ℝ) →δQ H¹(G, Q) →jQ H²(G) →resR H²(G_ℝ)`,

where `a0 = T.resR 0`, `ρ = T.resR 1`, `resR = T.resR 2` are restrictions, `aP`, `δQ` are
Shapiro followed by the projection to `Q`, and `πP`, `jQ` are connecting maps. All maps are
morphisms of inverse systems and the sequence is exact at every level, in the form required by
the cone fields of `PTLevels`. -/
structure ConeLevels (T : GSTower D) (h1 : D.FiniteCohGS) (h3 : D.FiniteCohReal) where
  aP : FinSys.Hom (T.sysHR 0 h3) (T.sysQ 0 h1 h3)
  πP : FinSys.Hom (T.sysQ 0 h1 h3) (T.sysH 1 h1)
  δQ : FinSys.Hom (T.sysHR 1 h3) (T.sysQ 1 h1 h3)
  jQ : FinSys.Hom (T.sysQ 1 h1 h3) (T.sysH 2 h1)
  ex_T0 : ∀ n, (aP.f n).ker = ((T.resR 0 h1 h3).f n).range
  ex_Pc : ∀ n, (πP.f n).ker = (aP.f n).range
  ex_H1 : ∀ n, ((T.resR 1 h1 h3).f n).ker = (πP.f n).range
  ex_HR : ∀ n, (δQ.f n).ker = ((T.resR 1 h1 h3).f n).range
  ex_H1Q : ∀ n, (jQ.f n).ker = (δQ.f n).range
  ex_H2 : ∀ n, ((T.resR 2 h1 h3).f n).ker = (jQ.f n).range

/-- The positive cone data of the tower. -/
def coneLevels (h1 : D.FiniteCohGS) (h3 : D.FiniteCohReal) : ConeLevels T h1 h3 where
  aP := T.coneAHom 0 h1 h3
  πP := T.coneBHom 0 1 rfl h1 h3
  δQ := T.coneAHom 1 h1 h3
  jQ := T.coneBHom 1 2 rfl h1 h3
  ex_T0 n := D.coneA_ker_eq (T.A n) 0
  ex_Pc n := D.coneB_ker_eq (T.A n) 0 1 rfl
  ex_H1 n := D.resExt_ker_eq (T.A n) 0 1 rfl
  ex_HR n := D.coneA_ker_eq (T.A n) 1
  ex_H1Q n := D.coneB_ker_eq (T.A n) 1 2 rfl
  ex_H2 n := D.resExt_ker_eq (T.A n) 1 2 rfl

end GSTower

end ZInQ.Contrib.GaloisPT
