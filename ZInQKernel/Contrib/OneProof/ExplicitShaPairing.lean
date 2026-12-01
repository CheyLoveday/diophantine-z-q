import ZInQKernel.Contrib.OneProof.GaloisPTLeaves
import ZInQKernel.Contrib.OneProof.ExtTwoContH2
import ZInQKernel.Contrib.OneProof.ExplicitCupProduct

/-! # The explicit Poitou–Tate pairing `Ш¹(A′) × Ш²(A) → Λ₂` (NSW (8.6.8))

Let `D : GSData` with `G = G_S`, the local groups `G_v` and the real decomposition group `G_ℝ`
profinite, `A` a finite discrete `G`-module of `2`-power order and `A′ = Hom(A, μ)`
(`dualTwo A _ μ`), paired with `A` by evaluation `ev : A′ × A → μ`. We construct, with explicit
continuous cochains, the pairing of Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*,
2nd ed., p. 487:

"let x and x′ be cocycles representing classes [x] ∈ Ш²(G_S, A) and [x′] ∈ Ш¹(G_S, A′). As
H³(G_S, 𝒪_S^×)(p) = 0 for every prime number p ∈ ℕ(S) (see (8.3.11)), there is a cochain
z ∈ C²(G_S, 𝒪_S^×) such that x′ ∪ x = ∂z." … "for every 𝔭 there are cochains y_𝔭 ∈ C¹(k_𝔭, A) and
y′_𝔭 ∈ C⁰(k_𝔭, A′) such that … x_𝔭 = ∂y_𝔭 and x′_𝔭 = ∂y′_𝔭." … "[x′] ⊔ [x] =
Σ_{𝔭∈S} inv_𝔭[y′_𝔭 ∪ x_𝔭 − z_𝔭] = Σ_{𝔭∈S} inv_𝔭[x′_𝔭 ∪ y_𝔭 − z_𝔭]. One checks in a
straightforward manner that this definition does not depend on the choice of the representing
cocycles x and x′ and the choice of the cochains z, y_𝔭 and y′_𝔭."

and, p. 487, "(8.6.8) Proposition. The pairing defined above coincides with the pairing obtained
in (8.6.7)."

## Decisions

* **(a)** Only the first expression `y′_𝔭 ∪ x_𝔭 − z_𝔭` is used. The printed claim
  "analogously ∂(x′_𝔭 ∪ y_𝔭) = ∂z_𝔭" and the second expression disagree in sign with NSW
  p. 36, "(1.4.1) Proposition. ∂(a ∪ b) = (∂a) ∪ b + (−1)^p(a ∪ ∂b)." (for `p = 1`); we read
  this as a misprint and do not use the second expression.
* **(b)** `z` takes values in `μ` (`D.μ`, the `2`-power roots of unity of `K_S`) instead of
  `𝒪_S^×`. Since `μ ⊆ 𝒪_S^×`, this is one of the admissible choices of NSW. NSW justify the
  existence of `z` by (8.3.11)(iv); we replace this by the injectivity half of (8.6.10)(ii),
  recorded as the literature leaf `GSData.H3RealInjective`. The cochain `z` produced from that
  leaf takes values in the finite submodule `μ[2^k]`, where `2^k` kills `A`.
* **(c)** Independence of all choices is proved here, not cited: of `x`, `x′`, `y′_𝔭` by the
  Leibniz rules (the cochains `y_𝔭` enter only in the independence of `y′_𝔭`), and of `z` by
  reciprocity `Σ_v inv_v [u_v] + inv_ℝ [u_ℝ] = 0` for continuous `2`-cocycles `u` of `μ`, which
  follows from the existing leaf `PoitouTate410b` (`Im β² ⊆ Ker γ²`) applied to `μ[2^m]` and the
  inclusion `μ[2^m] → μ`. This uses that `μ` is `2`-primary torsion with finite `2^m`-torsion
  (`GSData.MuTwoPrimary`), a property of the coefficient module in the application.

The places are the finite places `v` (groups `G_v`) and the real place (group `G_ℝ`); the
cohomology is continuous cochain cohomology (`DiscMod.H1`, `DiscMod.H2`), which is NSW's
definition, compared with `Ext` by `ext1Equiv`, `ext2Equiv`.

## Main statements

* `GSData.H3RealInjective` — literature leaf, NSW (8.6.10)(ii), injectivity half;
* `GSData.ShaH1`, `GSData.ShaH2`, `GSData.shaH1Equiv`, `GSData.shaH2Equiv` — explicit `Ш`;
* `GSData.reciprocity` — `Σ_v inv_v [u_v] + inv_ℝ [u_ℝ] = 0`;
* `GSData.shaPairing`, `GSData.shaPairing_apply` — the pairing and its value on arbitrary
  admissible choices;
* `GSData.ShaPairingPerfect` — literature leaf, NSW (8.6.7) with (8.6.8).
-/

noncomputable section

namespace ZInQ.Contrib.GaloisPT

open CategoryTheory ZInQ.Contrib.HochschildSerre ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.TopDegreeDescent TauCeti.ContCohomology Cup

namespace ExplicitSha

/-! ### Restriction of cochains along a continuous homomorphism -/

section Res

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (φ : H →ₜ* G)
  {M : DiscMod G}

/-- Restriction of a `1`-cochain: `f_H = f ∘ φ`, with values in `φ^* M`. -/
def res1 (f : G → DiscMod.tauV M) : H → DiscMod.tauV ((pullbackDisc φ).obj M) :=
  fun h => f (φ h)

/-- Restriction of a `2`-cochain. -/
def res2 (f : G × G → DiscMod.tauV M) : H × H → DiscMod.tauV ((pullbackDisc φ).obj M) :=
  fun q => f (φ q.1, φ q.2)

/-- Restriction of a `3`-cochain. -/
def res3 (f : G × G × G → DiscMod.tauV M) :
    H × H × H → DiscMod.tauV ((pullbackDisc φ).obj M) :=
  fun q => f (φ q.1, φ q.2.1, φ q.2.2)

/-- The identity `M → φ^* M` of underlying groups. -/
def toRes : DiscMod.tauV M →+ DiscMod.tauV ((pullbackDisc φ).obj M) := AddMonoidHom.id _

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
lemma d0_res (m : DiscMod.tauV M) :
    d0 H (DiscMod.tauV ((pullbackDisc φ).obj M)) (toRes φ m) =
      res1 φ (d0 G (DiscMod.tauV M) m) := rfl

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
lemma d1_res (f : G → DiscMod.tauV M) :
    d1 H (DiscMod.tauV ((pullbackDisc φ).obj M)) (res1 φ f) =
      res2 φ (d1 G (DiscMod.tauV M) f) := by
  funext ⟨g, h⟩
  simp only [res1, res2, d1_apply, map_mul]
  rfl

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
lemma d2_res (f : G × G → DiscMod.tauV M) :
    d2 H (DiscMod.tauV ((pullbackDisc φ).obj M)) (res2 φ f) =
      res3 φ (d2 G (DiscMod.tauV M) f) := by
  funext ⟨g, h, j⟩
  simp only [res2, res3, d2_apply, map_mul]
  rfl

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
lemma continuous_res1 {f : G → DiscMod.tauV M} (hf : Continuous f) : Continuous (res1 φ f) :=
  hf.comp (map_continuous φ)

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
lemma continuous_res2 {f : G × G → DiscMod.tauV M} (hf : Continuous f) :
    Continuous (res2 φ f) :=
  hf.comp (((map_continuous φ).comp continuous_fst).prodMk
    ((map_continuous φ).comp continuous_snd))

end Res

/-! ### Cocycle conditions in kernel form, and classes of cochains -/

section Classes

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

omit [IsTopologicalGroup H] in
lemma mem_Z1_iff' {M : Type} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribSMul H M] {f : H → M} : f ∈ Z1 H M ↔ Continuous f ∧ d1 H M f = 0 :=
  AddSubgroup.mem_inf.trans (and_congr mem_C1_iff AddMonoidHom.mem_ker)

omit [IsTopologicalGroup H] in
lemma mem_Z2_iff' {M : Type} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribSMul H M] {f : H × H → M} : f ∈ Z2 H M ↔ Continuous f ∧ d2 H M f = 0 :=
  AddSubgroup.mem_inf.trans (and_congr mem_C2_iff AddMonoidHom.mem_ker)

/-- The class in explicit `H²(H, M)` of a cochain: its class if it is a continuous `2`-cocycle,
and `0` otherwise (only used on cocycles). -/
def cls (M : DiscMod H) (f : H × H → DiscMod.tauV M) : DiscMod.H2 M :=
  haveI := Classical.propDecidable (f ∈ Z2 H (DiscMod.tauV M))
  if hf : f ∈ Z2 H (DiscMod.tauV M) then
    (QuotientAddGroup.mk (⟨f, hf⟩ : Z2 H (DiscMod.tauV M)) : DiscMod.H2 M)
  else 0

variable {M : DiscMod H}

lemma cls_of_mem {f : H × H → DiscMod.tauV M} (hf : f ∈ Z2 H (DiscMod.tauV M)) :
    cls M f = (QuotientAddGroup.mk (⟨f, hf⟩ : Z2 H (DiscMod.tauV M)) : DiscMod.H2 M) :=
  dite_eq_left_of_eq_true (eq_true hf)

lemma cls_eq_of_sub_mem {f g : H × H → DiscMod.tauV M} (hf : f ∈ Z2 H (DiscMod.tauV M))
    (hg : g ∈ Z2 H (DiscMod.tauV M)) (h : f - g ∈ B2 H (DiscMod.tauV M)) : cls M f = cls M g := by
  rw [cls_of_mem hf, cls_of_mem hg]
  exact H2pi_eq_iff.2 h

lemma cls_add {f g : H × H → DiscMod.tauV M} (hf : f ∈ Z2 H (DiscMod.tauV M))
    (hg : g ∈ Z2 H (DiscMod.tauV M)) : cls M (f + g) = cls M f + cls M g := by
  rw [cls_of_mem hf, cls_of_mem hg, cls_of_mem (add_mem hf hg)]
  rfl

lemma cls_neg {f : H × H → DiscMod.tauV M} (hf : f ∈ Z2 H (DiscMod.tauV M)) :
    cls M (-f) = -cls M f := by
  rw [cls_of_mem hf, cls_of_mem (neg_mem hf)]
  rfl

lemma cls_sub {f g : H × H → DiscMod.tauV M} (hf : f ∈ Z2 H (DiscMod.tauV M))
    (hg : g ∈ Z2 H (DiscMod.tauV M)) : cls M (f - g) = cls M f - cls M g := by
  rw [sub_eq_add_neg, cls_add hf (neg_mem hg), cls_neg hg, ← sub_eq_add_neg]

end Classes

/-! ### The torsion submodules `μ[2^m]` -/

section Torsion

variable {G : Type} [Group G] [TopologicalSpace G] (μ : DiscMod G)

/-- `μ[2^m]`, as an additive subgroup. -/
def torsSub (m : ℕ) : AddSubgroup μ.obj.V := (nsmulAddMonoidHom (2 ^ m)).ker

lemma mem_torsSub {m : ℕ} {x : μ.obj.V} : x ∈ torsSub μ m ↔ (2 ^ m : ℕ) • x = 0 := Iff.rfl

/-- The action of `g` on `μ[2^m]`. -/
def torsRho (m : ℕ) (g : G) : torsSub μ m →+ torsSub μ m where
  toFun x := ⟨(μ.obj.ρ g).asHom.hom x, by
    rw [mem_torsSub, ← map_nsmul, (mem_torsSub μ).1 x.2, map_zero]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ _ _)

/-- `μ[2^m]` as a `G`-module. -/
def torsAct (m : ℕ) : Action AddCommGrpCat.{0} G where
  V := AddCommGrpCat.of (torsSub μ m)
  ρ :=
    { toFun := fun g => End.of (AddCommGrpCat.ofHom (torsRho μ m g))
      map_one' := by
        have : torsRho μ m 1 = AddMonoidHom.id _ := AddMonoidHom.ext fun x =>
          Subtype.ext (by
            change (μ.obj.ρ 1).asHom.hom x.1 = x.1
            rw [map_one]
            rfl)
        rw [this]
        rfl
      map_mul' := fun g h => by
        have : torsRho μ m (g * h) = (torsRho μ m g).comp (torsRho μ m h) :=
          AddMonoidHom.ext fun x => Subtype.ext (by
            change (μ.obj.ρ (g * h)).asHom.hom x.1 =
              (μ.obj.ρ g).asHom.hom ((μ.obj.ρ h).asHom.hom x.1)
            rw [map_mul]
            rfl)
        rw [this]
        rfl }

lemma torsAct_isDiscrete (m : ℕ) : IsDiscreteAction G (torsAct μ m) := by
  intro x
  have h : {g : G | ((torsAct μ m).ρ g).asHom.hom x = x} =
      {g : G | (μ.obj.ρ g).asHom.hom ((show torsSub μ m from x) : μ.obj.V) =
        (show torsSub μ m from x)} :=
    Set.ext fun _ => Subtype.ext_iff
  rw [h]
  exact DiscMod.isOpen_stab μ _

/-- **`μ[2^m]` as a discrete `G`-module.** -/
def muTors (m : ℕ) : DiscMod G := DiscMod.mk (torsAct μ m) (torsAct_isDiscrete μ m)

/-- The inclusion `μ[2^m] ⟶ μ`. -/
def torsIncl (m : ℕ) : muTors μ m ⟶ μ :=
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom (torsSub μ m).subtype
      comm := fun _ => rfl }

lemma muTors_isFinTwo (m : ℕ) (hfin : Finite {x : μ.obj.V // (2 ^ m : ℕ) • x = 0}) :
    IsFinTwo (muTors μ m) :=
  ⟨Finite.of_equiv _ (Equiv.subtypeEquivRight fun _ => (mem_torsSub μ).symm),
    ⟨m, fun x => by
      change (2 ^ m : ℕ) • (show torsSub μ m from x) = 0
      exact Subtype.ext ((AddSubgroup.coe_nsmul _ _ _).trans
        ((mem_torsSub μ).1 (show torsSub μ m from x).2))⟩⟩

end Torsion

/-! ### The evaluation pairing `A′ × A → μ` -/

section Pairing

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A μ : DiscMod G) (hA : Finite A.obj.V)

/-- The evaluation pairing `ev : A′ × A → μ`, `A′ = Hom(A, μ)`. -/
def evPair : DiscMod.tauV (dualTwo A hA μ) →+ DiscMod.tauV A →+ DiscMod.tauV μ :=
  AddMonoidHom.mk'
    (fun f => (ZInQ.Contrib.DiscreteTensor.ihomEv (X := A.obj) (M := μ.obj) f).toAddMonoidHom)
    fun _ _ => rfl

lemma evPair_apply (f : DiscMod.tauV (dualTwo A hA μ)) (a : DiscMod.tauV A) :
    evPair A μ hA f a = ZInQ.Contrib.DiscreteTensor.ihomEv (X := A.obj) (M := μ.obj) f a := rfl

/-- `ev` is equivariant: `ev (g • f) (g • a) = g • ev f a`. -/
lemma evPair_smul (g : G) (f : DiscMod.tauV (dualTwo A hA μ)) (a : DiscMod.tauV A) :
    evPair A μ hA (g • f) (g • a) = g • evPair A μ hA f a := by
  have h : g⁻¹ • g • a = a := inv_smul_smul g a
  change (μ.obj.ρ g).asHom.hom (ZInQ.Contrib.DiscreteTensor.ihomEv (X := A.obj) (M := μ.obj) f
    ((A.obj.ρ g⁻¹).asHom.hom ((A.obj.ρ g).asHom.hom a))) =
      (μ.obj.ρ g).asHom.hom (ZInQ.Contrib.DiscreteTensor.ihomEv (X := A.obj) (M := μ.obj) f a)
  exact congrArg _ (congrArg _ h)

/-- The values of `ev` are killed by any `2^k` killing `A`. -/
lemma evPair_kill {k : ℕ} (hk : ∀ a : A.obj.V, (2 ^ k : ℕ) • a = 0)
    (f : DiscMod.tauV (dualTwo A hA μ)) (a : DiscMod.tauV A) :
    (2 ^ k : ℕ) • evPair A μ hA f a = 0 := by
  rw [← map_nsmul]
  exact (congrArg (evPair A μ hA f) (hk a)).trans (map_zero _)

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (φ : H →ₜ* G)

/-- `ev` over `H`, on the pulled-back modules. -/
def evPairRes : DiscMod.tauV ((pullbackDisc φ).obj (dualTwo A hA μ)) →+
    DiscMod.tauV ((pullbackDisc φ).obj A) →+ DiscMod.tauV ((pullbackDisc φ).obj μ) :=
  evPair A μ hA

omit [IsTopologicalGroup H] in
lemma evPairRes_smul (h : H) (f : DiscMod.tauV ((pullbackDisc φ).obj (dualTwo A hA μ)))
    (a : DiscMod.tauV ((pullbackDisc φ).obj A)) :
    evPairRes A μ hA φ (h • f) (h • a) = h • evPairRes A μ hA φ f a :=
  evPair_smul A μ hA (φ h) f a

omit [IsTopologicalGroup H] in
lemma res3_cup12 (x' : G → DiscMod.tauV (dualTwo A hA μ)) (x : G × G → DiscMod.tauV A) :
    res3 φ (cup12 (evPair A μ hA) x' x) = cup12 (evPairRes A μ hA φ) (res1 φ x') (res2 φ x) :=
  rfl

end Pairing

/-! ### Equivariant coefficient maps commute with the differentials -/

section CoeffMap

variable {G : Type} [Group G] {M N : Type} [AddCommGroup M] [AddCommGroup N]
  [DistribMulAction G M] [DistribMulAction G N] (f : M →+ N)
  (hf : ∀ (g : G) (m : M), f (g • m) = g • f m)

include hf in
lemma d2_map (u : G × G → M) : d2 G N (fun q => f (u q)) = fun q => f (d2 G M u q) := by
  funext ⟨g, h, j⟩
  simp only [d2_apply, map_add, map_sub, hf]

include hf in
lemma d3_map (u : G × G × G → M) : d3 G N (fun q => f (u q)) = fun q => f (d3 G M u q) := by
  funext ⟨g, h, j, k⟩
  simp only [d3_apply, map_add, map_sub, hf]

end CoeffMap

/-! ### The local cochains `y′_v ∪ x_v − z_v` -/

section Local

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A μ : DiscMod G) (hA : Finite A.obj.V)

/-- Changing `x′` by `d⁰ a` changes `z` by `a ∪ x`: `d²(z + a ∪ x) = (x′ + d⁰ a) ∪ x`. -/
lemma dz_shift_x' {x' : G → DiscMod.tauV (dualTwo A hA μ)} {x : G × G → DiscMod.tauV A}
    {z : G × G → DiscMod.tauV μ} (hxd : d2 G (DiscMod.tauV A) x = 0)
    (hdz : d2 G (DiscMod.tauV μ) z = cup12 (evPair A μ hA) x' x)
    (a : DiscMod.tauV (dualTwo A hA μ)) :
    d2 G (DiscMod.tauV μ) (z + cup02 (evPair A μ hA) a x) =
      cup12 (evPair A μ hA) (x' + d0 G _ a) x := by
  rw [map_add, hdz, d2_cup02 _ (evPair_smul A μ hA), hxd, map_zero, add_zero, map_add,
    AddMonoidHom.add_apply]

/-- Changing `x` by `d¹ b` changes `z` by `-(x′ ∪ b)`: `d²(z - x′ ∪ b) = x′ ∪ (x + d¹ b)`. -/
lemma dz_shift_x {x' : G → DiscMod.tauV (dualTwo A hA μ)} {x : G × G → DiscMod.tauV A}
    {z : G × G → DiscMod.tauV μ} (hx'd : d1 G _ x' = 0)
    (hdz : d2 G (DiscMod.tauV μ) z = cup12 (evPair A μ hA) x' x)
    (b : G → DiscMod.tauV A) :
    d2 G (DiscMod.tauV μ) (z - cup11 (evPair A μ hA) x' b) =
      cup12 (evPair A μ hA) x' (x + d1 G _ b) := by
  rw [map_sub, hdz, d2_cup11 _ (evPair_smul A μ hA), hx'd, map_zero, AddMonoidHom.zero_apply,
    zero_sub, sub_neg_eq_add, map_add]

variable {H : Type} [Group H] [TopologicalSpace H] (φ : H →ₜ* G)

/-- The local cochain `y′ ∪ x_H − z_H` at the place `φ : H → G` (NSW's `y′_𝔭 ∪ x_𝔭 − z_𝔭`). -/
def bracket (x : G × G → DiscMod.tauV A) (z : G × G → DiscMod.tauV μ)
    (y : DiscMod.tauV ((pullbackDisc φ).obj (dualTwo A hA μ))) : H × H → DiscMod.tauV ((pullbackDisc φ).obj μ) :=
  cup02 (evPairRes A μ hA φ) y (res2 φ x) - res2 φ z

omit [IsTopologicalGroup G] in
lemma res2_mem_Z2 {M : DiscMod G} {u : G × G → DiscMod.tauV M}
    (hu : u ∈ Z2 G (DiscMod.tauV M)) :
    res2 φ u ∈ Z2 H (DiscMod.tauV ((pullbackDisc φ).obj M)) := by
  obtain ⟨huc, hud⟩ := mem_Z2_iff'.1 hu
  refine mem_Z2_iff'.2 ⟨continuous_res2 φ huc, ?_⟩
  rw [d2_res, hud]
  rfl

/-- `y′ ∪ x_H − z_H` is a continuous `2`-cocycle: by (1.4.1),
`d²(y′ ∪ x_H) = d⁰y′ ∪ x_H + y′ ∪ d²x_H = x′_H ∪ x_H = (d² z)_H`. -/
lemma bracket_mem_Z2 {x' : G → DiscMod.tauV (dualTwo A hA μ)} {x : G × G → DiscMod.tauV A}
    {z : G × G → DiscMod.tauV μ} {y : DiscMod.tauV ((pullbackDisc φ).obj (dualTwo A hA μ))}
    (hx : x ∈ Z2 G (DiscMod.tauV A)) (hz : Continuous z)
    (hdz : d2 G (DiscMod.tauV μ) z = cup12 (evPair A μ hA) x' x)
    (hy : d0 H (DiscMod.tauV ((pullbackDisc φ).obj (dualTwo A hA μ))) y = res1 φ x') :
    bracket A μ hA φ x z y ∈ Z2 H (DiscMod.tauV ((pullbackDisc φ).obj μ)) := by
  obtain ⟨hxc, hxd⟩ := mem_Z2_iff'.1 hx
  refine mem_Z2_iff'.2 ⟨(continuous_cup02 (continuous_pairing_of_discrete _) y
    (continuous_res2 φ hxc)).sub (continuous_res2 φ hz), ?_⟩
  rw [bracket, map_sub, d2_cup02 _ (evPairRes_smul A μ hA φ), hy, d2_res, d2_res, hxd, hdz,
    res3_cup12]
  have h0 : res3 φ (0 : G × G × G → DiscMod.tauV A) = 0 := rfl
  rw [h0, map_zero, add_zero, sub_self]

/-- Two choices of `y′` differ by an invariant `t`, and `t ∪ x_H` is a coboundary since `x_H` is
one. -/
lemma bracket_sub_y_mem {x' : G → DiscMod.tauV (dualTwo A hA μ)} {x : G × G → DiscMod.tauV A}
    {z : G × G → DiscMod.tauV μ} {y₁ y₂ : DiscMod.tauV ((pullbackDisc φ).obj (dualTwo A hA μ))}
    (hxB : res2 φ x ∈ B2 H (DiscMod.tauV ((pullbackDisc φ).obj A)))
    (hy₁ : d0 H (DiscMod.tauV ((pullbackDisc φ).obj (dualTwo A hA μ))) y₁ = res1 φ x')
    (hy₂ : d0 H (DiscMod.tauV ((pullbackDisc φ).obj (dualTwo A hA μ))) y₂ = res1 φ x') :
    bracket A μ hA φ x z y₁ - bracket A μ hA φ x z y₂ ∈
      B2 H (DiscMod.tauV ((pullbackDisc φ).obj μ)) := by
  have h1 : d0 H (DiscMod.tauV ((pullbackDisc φ).obj (dualTwo A hA μ))) (y₁ - y₂) = 0 := by
    rw [map_sub, hy₁, hy₂, sub_self]
  have ht : y₁ - y₂ ∈ H0 H (DiscMod.tauV ((pullbackDisc φ).obj (dualTwo A hA μ))) :=
    (FixedPoints.mem_addSubgroup _ _ _).2 fun g => by
      have h2 := congrFun h1 g
      rw [d0_apply] at h2
      exact sub_eq_zero.1 h2
  have e : bracket A μ hA φ x z y₁ - bracket A μ hA φ x z y₂ =
      cup02 (evPairRes A μ hA φ) (y₁ - y₂) (res2 φ x) := by
    simp only [bracket, map_sub, AddMonoidHom.sub_apply]
    abel
  rw [e]
  exact cup02_mem_B2 _ (evPairRes_smul A μ hA φ) (continuous_pairing_of_discrete _) ht hxB

lemma bracket_sub_z (x : G × G → DiscMod.tauV A) (z z' : G × G → DiscMod.tauV μ)
    (y : DiscMod.tauV ((pullbackDisc φ).obj (dualTwo A hA μ))) :
    bracket A μ hA φ x z y - bracket A μ hA φ x z' y = -res2 φ (z - z') := by
  have h : res2 φ (z - z') = res2 φ z - res2 φ z' := rfl
  rw [h, bracket, bracket]
  abel

lemma bracket_shift_x' (x : G × G → DiscMod.tauV A) (z : G × G → DiscMod.tauV μ)
    (y : DiscMod.tauV ((pullbackDisc φ).obj (dualTwo A hA μ))) (a : DiscMod.tauV (dualTwo A hA μ)) :
    bracket A μ hA φ x (z + cup02 (evPair A μ hA) a x) (y + toRes φ a) =
      bracket A μ hA φ x z y := by
  have h : res2 φ (z + cup02 (evPair A μ hA) a x) =
      res2 φ z + cup02 (evPairRes A μ hA φ) (toRes φ a) (res2 φ x) := rfl
  rw [bracket, bracket, h, map_add, AddMonoidHom.add_apply]
  abel

lemma bracket_shift_x {x' : G → DiscMod.tauV (dualTwo A hA μ)} (x : G × G → DiscMod.tauV A)
    (z : G × G → DiscMod.tauV μ) {y : DiscMod.tauV ((pullbackDisc φ).obj (dualTwo A hA μ))}
    (hy : d0 H (DiscMod.tauV ((pullbackDisc φ).obj (dualTwo A hA μ))) y = res1 φ x')
    (b : G → DiscMod.tauV A) :
    bracket A μ hA φ (x + d1 G _ b) (z - cup11 (evPair A μ hA) x' b) y -
      bracket A μ hA φ x z y = d1 H _ (cup01 (evPairRes A μ hA φ) y (res1 φ b)) := by
  rw [d1_cup01 _ (evPairRes_smul A μ hA φ), hy, d1_res]
  have h1 : res2 φ (x + d1 G _ b) = res2 φ x + res2 φ (d1 G _ b) := rfl
  have h2 : res2 φ (z - cup11 (evPair A μ hA) x' b) =
      res2 φ z - cup11 (evPairRes A μ hA φ) (res1 φ x') (res1 φ b) := rfl
  rw [bracket, bracket, h1, h2, map_add]
  abel

lemma bracket_add_left (x : G × G → DiscMod.tauV A) (z₁ z₂ : G × G → DiscMod.tauV μ)
    (y₁ y₂ : DiscMod.tauV ((pullbackDisc φ).obj (dualTwo A hA μ))) :
    bracket A μ hA φ x (z₁ + z₂) (y₁ + y₂) =
      bracket A μ hA φ x z₁ y₁ + bracket A μ hA φ x z₂ y₂ := by
  have h : res2 φ (z₁ + z₂) = res2 φ z₁ + res2 φ z₂ := rfl
  rw [bracket, bracket, bracket, h, map_add, AddMonoidHom.add_apply]
  abel

lemma bracket_add_right (x₁ x₂ : G × G → DiscMod.tauV A) (z₁ z₂ : G × G → DiscMod.tauV μ)
    (y : DiscMod.tauV ((pullbackDisc φ).obj (dualTwo A hA μ))) :
    bracket A μ hA φ (x₁ + x₂) (z₁ + z₂) y =
      bracket A μ hA φ x₁ z₁ y + bracket A μ hA φ x₂ z₂ y := by
  have h : res2 φ (z₁ + z₂) = res2 φ z₁ + res2 φ z₂ := rfl
  have h' : res2 φ (x₁ + x₂) = res2 φ x₁ + res2 φ x₂ := rfl
  rw [bracket, bracket, bracket, h, h', map_add]
  abel

variable [IsTopologicalGroup H] [HasExt.{0} (DiscMod H)] [CompactSpace H] [T2Space H]
  [TotallyDisconnectedSpace H]

/-- The local term `inv[y′ ∪ x_H − z_H]` at the place `φ`, with the invariant map `inv` on
`Ext² = H²`. -/
def locVal (inv : Abelian.Ext.{0} (trivialZDisc H) ((pullbackDisc φ).obj μ) 2 →+ Λ₂)
    (x : G × G → DiscMod.tauV A) (z : G × G → DiscMod.tauV μ)
    (y : DiscMod.tauV ((pullbackDisc φ).obj (dualTwo A hA μ))) : Λ₂ :=
  inv ((ext2Equiv H ((pullbackDisc φ).obj μ)).symm (cls _ (bracket A μ hA φ x z y)))

end Local

section LocVal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A μ : DiscMod G) (hA : Finite A.obj.V)
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (φ : H →ₜ* G)
  [HasExt.{0} (DiscMod H)] [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
  (inv : Abelian.Ext.{0} (trivialZDisc H) ((pullbackDisc φ).obj μ) 2 →+ Λ₂)

/-- Independence of `y′` at one place. -/
lemma locVal_congr_y {x' : G → DiscMod.tauV (dualTwo A hA μ)} {x : G × G → DiscMod.tauV A}
    {z : G × G → DiscMod.tauV μ} {y₁ y₂ : DiscMod.tauV ((pullbackDisc φ).obj (dualTwo A hA μ))}
    (hx : x ∈ Z2 G (DiscMod.tauV A))
    (hxB : res2 φ x ∈ B2 H (DiscMod.tauV ((pullbackDisc φ).obj A))) (hz : Continuous z)
    (hdz : d2 G (DiscMod.tauV μ) z = cup12 (evPair A μ hA) x' x)
    (hy₁ : d0 H (DiscMod.tauV ((pullbackDisc φ).obj (dualTwo A hA μ))) y₁ = res1 φ x')
    (hy₂ : d0 H (DiscMod.tauV ((pullbackDisc φ).obj (dualTwo A hA μ))) y₂ = res1 φ x') :
    locVal A μ hA φ inv x z y₁ = locVal A μ hA φ inv x z y₂ := by
  unfold locVal
  rw [cls_eq_of_sub_mem (bracket_mem_Z2 A μ hA φ hx hz hdz hy₁)
    (bracket_mem_Z2 A μ hA φ hx hz hdz hy₂) (bracket_sub_y_mem A μ hA φ hxB hy₁ hy₂)]

/-- Changing `z` to `z′` changes the local term by `-inv[(z - z′)_H]`. -/
lemma locVal_sub_z {x' : G → DiscMod.tauV (dualTwo A hA μ)} {x : G × G → DiscMod.tauV A}
    {z z' : G × G → DiscMod.tauV μ} {y : DiscMod.tauV ((pullbackDisc φ).obj (dualTwo A hA μ))}
    (hx : x ∈ Z2 G (DiscMod.tauV A)) (hz : Continuous z) (hz' : Continuous z')
    (hdz : d2 G (DiscMod.tauV μ) z = cup12 (evPair A μ hA) x' x)
    (hdz' : d2 G (DiscMod.tauV μ) z' = cup12 (evPair A μ hA) x' x)
    (hy : d0 H (DiscMod.tauV ((pullbackDisc φ).obj (dualTwo A hA μ))) y = res1 φ x')
    (hu : res2 φ (z - z') ∈ Z2 H (DiscMod.tauV ((pullbackDisc φ).obj μ))) :
    locVal A μ hA φ inv x z y - locVal A μ hA φ inv x z' y =
      -inv ((ext2Equiv H ((pullbackDisc φ).obj μ)).symm (cls _ (res2 φ (z - z')))) := by
  unfold locVal
  rw [← map_sub, ← map_sub, ← cls_sub (bracket_mem_Z2 A μ hA φ hx hz hdz hy)
    (bracket_mem_Z2 A μ hA φ hx hz' hdz' hy), bracket_sub_z, cls_neg hu, map_neg, map_neg]

lemma locVal_shift_x' (x : G × G → DiscMod.tauV A) (z : G × G → DiscMod.tauV μ)
    (y : DiscMod.tauV ((pullbackDisc φ).obj (dualTwo A hA μ)))
    (a : DiscMod.tauV (dualTwo A hA μ)) :
    locVal A μ hA φ inv x (z + cup02 (evPair A μ hA) a x) (y + toRes φ a) =
      locVal A μ hA φ inv x z y := by
  unfold locVal
  rw [bracket_shift_x']

/-- Changing `x` by `d¹ b` (and `z` by `-(x′ ∪ b)`) changes the local cochain by the coboundary
`d¹(y′ ∪ b_H)`. -/
lemma locVal_shift_x {x' : G → DiscMod.tauV (dualTwo A hA μ)} {x : G × G → DiscMod.tauV A}
    {z : G × G → DiscMod.tauV μ} {y : DiscMod.tauV ((pullbackDisc φ).obj (dualTwo A hA μ))}
    (hx' : x' ∈ Z1 G (DiscMod.tauV (dualTwo A hA μ))) (hx : x ∈ Z2 G (DiscMod.tauV A))
    (hz : Continuous z) (hdz : d2 G (DiscMod.tauV μ) z = cup12 (evPair A μ hA) x' x)
    (hy : d0 H (DiscMod.tauV ((pullbackDisc φ).obj (dualTwo A hA μ))) y = res1 φ x')
    {b : G → DiscMod.tauV A} (hb : Continuous b) :
    locVal A μ hA φ inv (x + d1 G _ b) (z - cup11 (evPair A μ hA) x' b) y =
      locVal A μ hA φ inv x z y := by
  obtain ⟨hx'c, hx'd⟩ := mem_Z1_iff'.1 hx'
  have hx2 : x + d1 G _ b ∈ Z2 G (DiscMod.tauV A) :=
    add_mem hx (B2_le_Z2 _ _ (mem_B2_iff.2 ⟨b, hb, rfl⟩))
  have hz2 : Continuous (z - cup11 (evPair A μ hA) x' b) :=
    hz.sub (continuous_cup11 (continuous_pairing_of_discrete _) hx'c hb)
  unfold locVal
  rw [cls_eq_of_sub_mem (bracket_mem_Z2 A μ hA φ hx2 hz2 (dz_shift_x A μ hA hx'd hdz b) hy)
    (bracket_mem_Z2 A μ hA φ hx hz hdz hy) (mem_B2_iff.2 ⟨cup01 (evPairRes A μ hA φ) y (res1 φ b),
      continuous_cup01 (continuous_pairing_of_discrete _) y (continuous_res1 φ hb),
      (bracket_shift_x A μ hA φ x z hy b).symm⟩)]

lemma locVal_add_left {x'₁ x'₂ : G → DiscMod.tauV (dualTwo A hA μ)} {x : G × G → DiscMod.tauV A}
    {z₁ z₂ : G × G → DiscMod.tauV μ}
    {y₁ y₂ : DiscMod.tauV ((pullbackDisc φ).obj (dualTwo A hA μ))}
    (hx : x ∈ Z2 G (DiscMod.tauV A)) (hz₁ : Continuous z₁) (hz₂ : Continuous z₂)
    (hdz₁ : d2 G (DiscMod.tauV μ) z₁ = cup12 (evPair A μ hA) x'₁ x)
    (hdz₂ : d2 G (DiscMod.tauV μ) z₂ = cup12 (evPair A μ hA) x'₂ x)
    (hy₁ : d0 H (DiscMod.tauV ((pullbackDisc φ).obj (dualTwo A hA μ))) y₁ = res1 φ x'₁)
    (hy₂ : d0 H (DiscMod.tauV ((pullbackDisc φ).obj (dualTwo A hA μ))) y₂ = res1 φ x'₂) :
    locVal A μ hA φ inv x (z₁ + z₂) (y₁ + y₂) =
      locVal A μ hA φ inv x z₁ y₁ + locVal A μ hA φ inv x z₂ y₂ := by
  unfold locVal
  rw [bracket_add_left, cls_add (bracket_mem_Z2 A μ hA φ hx hz₁ hdz₁ hy₁)
    (bracket_mem_Z2 A μ hA φ hx hz₂ hdz₂ hy₂), map_add, map_add]

lemma locVal_add_right {x' : G → DiscMod.tauV (dualTwo A hA μ)} {x₁ x₂ : G × G → DiscMod.tauV A}
    {z₁ z₂ : G × G → DiscMod.tauV μ} {y : DiscMod.tauV ((pullbackDisc φ).obj (dualTwo A hA μ))}
    (hx₁ : x₁ ∈ Z2 G (DiscMod.tauV A)) (hx₂ : x₂ ∈ Z2 G (DiscMod.tauV A))
    (hz₁ : Continuous z₁) (hz₂ : Continuous z₂)
    (hdz₁ : d2 G (DiscMod.tauV μ) z₁ = cup12 (evPair A μ hA) x' x₁)
    (hdz₂ : d2 G (DiscMod.tauV μ) z₂ = cup12 (evPair A μ hA) x' x₂)
    (hy : d0 H (DiscMod.tauV ((pullbackDisc φ).obj (dualTwo A hA μ))) y = res1 φ x') :
    locVal A μ hA φ inv (x₁ + x₂) (z₁ + z₂) y =
      locVal A μ hA φ inv x₁ z₁ y + locVal A μ hA φ inv x₂ z₂ y := by
  unfold locVal
  rw [bracket_add_right, cls_add (bracket_mem_Z2 A μ hA φ hx₁ hz₁ hdz₁ hy)
    (bracket_mem_Z2 A μ hA φ hx₂ hz₂ hdz₂ hy), map_add, map_add]

end LocVal

/-! ### Comparison with `Ext` on representatives, and representatives of classes -/

section Compare

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (φ : H →ₜ* G)

lemma res1_mem_B1_of {M : DiscMod G} (c : Z1 G (DiscMod.tauV M))
    (h : DiscMod.H1Res φ M (QuotientAddGroup.mk c) = 0) :
    res1 φ (c : G → DiscMod.tauV M) ∈ B1 H (DiscMod.tauV ((pullbackDisc φ).obj M)) := by
  obtain ⟨hcc, hcd⟩ := mem_Z1_iff'.1 c.2
  have hmem : res1 φ (c : G → DiscMod.tauV M) ∈ Z1 H (DiscMod.tauV ((pullbackDisc φ).obj M)) :=
    mem_Z1_iff'.2 ⟨continuous_res1 φ hcc, by rw [d1_res, hcd]; rfl⟩
  exact (H1pi_eq_zero_iff (f := ⟨_, hmem⟩)).1 h

lemma res2_mem_B2_of {M : DiscMod G} (c : Z2 G (DiscMod.tauV M))
    (h : DiscMod.H2Res φ M (QuotientAddGroup.mk c) = 0) :
    res2 φ (c : G × G → DiscMod.tauV M) ∈ B2 H (DiscMod.tauV ((pullbackDisc φ).obj M)) := by
  exact (H2pi_eq_zero_iff (f := ⟨_, res2_mem_Z2 φ c.2⟩)).1 h

variable [HasExt.{0} (DiscMod G)] [HasExt.{0} (DiscMod H)]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]

/-- On a representative `u₀` of `c ∈ Ext²(ℤ, M)`, the class `(ι ∘ u₀)_H` corresponds to
`(φ^* ι)_* (res c)`. -/
lemma symm_cls_res {M N : DiscMod G} (ι : M ⟶ N) (c : Abelian.Ext.{0} (trivialZDisc G) M 2)
    (u₀ : Z2 G (DiscMod.tauV M))
    (hc : ext2Equiv G M c = (QuotientAddGroup.mk u₀ : DiscMod.H2 M)) :
    (ext2Equiv H ((pullbackDisc φ).obj N)).symm (cls _ (res2 φ
      (fun q => (DiscMod.tauMap ι).toAddMonoidHom ((u₀ : G × G → DiscMod.tauV M) q)))) =
      extMap (trivialZDisc H) 2 ((pullbackDisc φ).map ι) (resExt φ M 2 c) := by
  have hZ : (fun q => (DiscMod.tauMap ι).toAddMonoidHom ((u₀ : G × G → DiscMod.tauV M) q)) ∈
      Z2 G (DiscMod.tauV N) := by
    obtain ⟨hc', hd⟩ := mem_Z2_iff'.1 u₀.2
    refine mem_Z2_iff'.2 ⟨continuous_of_discreteTopology.comp hc', ?_⟩
    rw [d2_map (DiscMod.tauMap ι).toAddMonoidHom (fun g m => (DiscMod.tauMap ι).map_smul g m),
      hd]
    funext q
    exact map_zero _
  rw [AddEquiv.symm_apply_eq, ext2Equiv_extMap, ext2Equiv_resExt, hc,
    cls_of_mem (res2_mem_Z2 φ hZ)]
  rfl

end Compare

/-! ### Cochains with values in `μ[2^m]` -/

section TorsVal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (μ : DiscMod G)
  (m : ℕ) {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (φ : H →ₜ* G)

/-- The inclusion `μ[2^m] → μ` of underlying groups. -/
def torsVal : DiscMod.tauV (muTors μ m) →+ DiscMod.tauV μ := (torsSub μ m).subtype

/-- The inclusion `μ[2^m] → μ` on the pulled-back modules. -/
def torsValRes : DiscMod.tauV ((pullbackDisc φ).obj (muTors μ m)) →+
    DiscMod.tauV ((pullbackDisc φ).obj μ) :=
  torsVal μ m

omit [IsTopologicalGroup G] in
lemma torsVal_injective : Function.Injective (torsVal μ m) := Subtype.val_injective

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
lemma torsValRes_injective : Function.Injective (torsValRes μ m φ) := Subtype.val_injective

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
/-- A cochain with values in `μ[2^m]` is continuous as soon as its composite with the inclusion
is (both groups are discrete). -/
lemma continuous_of_torsValRes {X : Type} [TopologicalSpace X]
    {f : X → DiscMod.tauV ((pullbackDisc φ).obj (muTors μ m))}
    (hf : Continuous fun x => torsValRes μ m φ (f x)) : Continuous f :=
  continuous_discrete_rng.2 fun b => by
    have h : f ⁻¹' {b} = (fun x => torsValRes μ m φ (f x)) ⁻¹' {torsValRes μ m φ b} :=
      Set.ext fun _ => (torsValRes_injective μ m φ).eq_iff.symm
    rw [h]
    exact (isOpen_discrete _).preimage hf

omit [IsTopologicalGroup G] in
lemma continuous_of_torsVal {X : Type} [TopologicalSpace X]
    {f : X → DiscMod.tauV (muTors μ m)}
    (hf : Continuous fun x => torsVal μ m (f x)) : Continuous f :=
  continuous_discrete_rng.2 fun b => by
    have h : f ⁻¹' {b} = (fun x => torsVal μ m (f x)) ⁻¹' {torsVal μ m b} :=
      Set.ext fun _ => (torsVal_injective μ m).eq_iff.symm
    rw [h]
    exact (isOpen_discrete _).preimage hf

end TorsVal

end ExplicitSha

open ExplicitSha

namespace GSData

variable (D : GSData)

/-- **NSW (8.6.10)(ii), injectivity half, on explicit cochains.** NSW, p. 489: "Let S be a
nonempty set of primes of a global field k and assume that S ⊇ S_∞ if k is a number field. Let A
be a finite G_S-module of order #A ∈ ℕ(S)." … "(ii) For i ⩾ 3, the restriction map
H^i(G_S, A) —∼→ ⊕_{𝔭∈S_ℝ} H^i(k_𝔭, A) is an isomorphism."

Transcription: cohomology is continuous cochain cohomology (NSW's definition), here in degree
`i = 3` with explicit continuous `3`-cochains `Z3`, `B3`; `S_ℝ` is the single real place, with
decomposition group `G_ℝ`; `A = M` is a finite module of `2`-power order (`2 ∈ S`); only
injectivity is used: a continuous `3`-cocycle of `G_S` whose restriction to `G_ℝ` is a coboundary
is a coboundary. NSW's own justification of the cochain `z` on p. 487 is (8.3.11)(iv)
("H³(G_S, 𝒪_S^×)(p) = 0"); this leaf replaces it. -/
def H3RealInjective : Prop :=
  ∀ M : DiscMod D.G, IsFinTwo M → ∀ c : D.G × D.G × D.G → DiscMod.tauV M,
    c ∈ Z3 D.G (DiscMod.tauV M) →
      res3 D.φR c ∈ B3 D.GR (DiscMod.tauV ((pullbackDisc D.φR).obj M)) →
        c ∈ B3 D.G (DiscMod.tauV M)

/-- The coefficient module `μ` is `2`-primary torsion with finite `2^m`-torsion for every `m`
(true for the `2`-power roots of unity of `K_S`; not a literature statement). -/
def MuTwoPrimary : Prop :=
  (∀ x : D.μ.obj.V, ∃ m : ℕ, (2 ^ m : ℕ) • x = 0) ∧
    ∀ m : ℕ, Finite {x : D.μ.obj.V // (2 ^ m : ℕ) • x = 0}

/-! ### Explicit `Ш` -/

/-- **Explicit `Ш¹`**: classes in continuous `H¹(G, M)` whose restrictions to every `G_v` and to
`G_ℝ` vanish. -/
def ShaH1 (M : DiscMod D.G) : AddSubgroup (DiscMod.H1 M) :=
  (⨅ v, (DiscMod.H1Res (D.φv v) M).ker) ⊓ (DiscMod.H1Res D.φR M).ker

/-- **Explicit `Ш²`**: classes in continuous `H²(G, M)` whose restrictions to every `G_v` and to
`G_ℝ` vanish. -/
def ShaH2 (M : DiscMod D.G) : AddSubgroup (DiscMod.H2 M) :=
  (⨅ v, (DiscMod.H2Res (D.φv v) M).ker) ⊓ (DiscMod.H2Res D.φR M).ker

lemma mem_ShaH1 {M : DiscMod D.G} {y : DiscMod.H1 M} :
    y ∈ D.ShaH1 M ↔ (∀ v, DiscMod.H1Res (D.φv v) M y = 0) ∧ DiscMod.H1Res D.φR M y = 0 := by
  simp only [ShaH1, AddSubgroup.mem_inf, AddSubgroup.mem_iInf, AddMonoidHom.mem_ker]

lemma mem_ShaH2 {M : DiscMod D.G} {y : DiscMod.H2 M} :
    y ∈ D.ShaH2 M ↔ (∀ v, DiscMod.H2Res (D.φv v) M y = 0) ∧ DiscMod.H2Res D.φR M y = 0 := by
  simp only [ShaH2, AddSubgroup.mem_inf, AddSubgroup.mem_iInf, AddMonoidHom.mem_ker]

lemma mem_Sha_iff {q : ℕ} {M : DiscMod D.G} {x : D.H q M} :
    x ∈ D.Sha q M ↔ (∀ v, resExt (D.φv v) M q x = 0) ∧ resExt D.φR M q x = 0 := by
  rw [AddMonoidHom.mem_ker, loc_apply, Prod.mk_eq_zero, funext_iff]
  rfl

/-- The cocycle conditions defining explicit `Ш¹` on representatives: a continuous `1`-cocycle
whose restrictions to every `G_v` and to `G_ℝ` are coboundaries `d⁰ y′`. -/
def ShaZ1 (M : DiscMod D.G) (f : D.G → DiscMod.tauV M) : Prop :=
  f ∈ Z1 D.G (DiscMod.tauV M) ∧
    (∀ v, res1 (D.φv v) f ∈ B1 (D.Gv v) (DiscMod.tauV ((pullbackDisc (D.φv v)).obj M))) ∧
      res1 D.φR f ∈ B1 D.GR (DiscMod.tauV ((pullbackDisc D.φR).obj M))

/-- The cocycle conditions defining explicit `Ш²` on representatives: a continuous `2`-cocycle
whose restrictions to every `G_v` and to `G_ℝ` are coboundaries `d¹ y` of continuous cochains. -/
def ShaZ2 (M : DiscMod D.G) (f : D.G × D.G → DiscMod.tauV M) : Prop :=
  f ∈ Z2 D.G (DiscMod.tauV M) ∧
    (∀ v, res2 (D.φv v) f ∈ B2 (D.Gv v) (DiscMod.tauV ((pullbackDisc (D.φv v)).obj M))) ∧
      res2 D.φR f ∈ B2 D.GR (DiscMod.tauV ((pullbackDisc D.φR).obj M))

lemma shaZ1_add {M : DiscMod D.G} {f g : D.G → DiscMod.tauV M} (hf : D.ShaZ1 M f)
    (hg : D.ShaZ1 M g) : D.ShaZ1 M (f + g) :=
  ⟨add_mem hf.1 hg.1, fun v => add_mem (hf.2.1 v) (hg.2.1 v), add_mem hf.2.2 hg.2.2⟩

lemma shaZ2_add {M : DiscMod D.G} {f g : D.G × D.G → DiscMod.tauV M} (hf : D.ShaZ2 M f)
    (hg : D.ShaZ2 M g) : D.ShaZ2 M (f + g) :=
  ⟨add_mem hf.1 hg.1, fun v => add_mem (hf.2.1 v) (hg.2.1 v), add_mem hf.2.2 hg.2.2⟩

lemma shaZ1_of_mem {M : DiscMod D.G} (c : Z1 D.G (DiscMod.tauV M))
    (h : (QuotientAddGroup.mk c : DiscMod.H1 M) ∈ D.ShaH1 M) :
    D.ShaZ1 M (c : D.G → DiscMod.tauV M) := by
  obtain ⟨hv, hR⟩ := D.mem_ShaH1.1 h
  exact ⟨c.2, fun v => res1_mem_B1_of (D.φv v) c (hv v), res1_mem_B1_of D.φR c hR⟩

lemma shaZ2_of_mem {M : DiscMod D.G} (c : Z2 D.G (DiscMod.tauV M))
    (h : (QuotientAddGroup.mk c : DiscMod.H2 M) ∈ D.ShaH2 M) :
    D.ShaZ2 M (c : D.G × D.G → DiscMod.tauV M) := by
  obtain ⟨hv, hR⟩ := D.mem_ShaH2.1 h
  exact ⟨c.2, fun v => res2_mem_B2_of (D.φv v) c (hv v), res2_mem_B2_of D.φR c hR⟩

variable [CompactSpace D.G] [T2Space D.G] [TotallyDisconnectedSpace D.G]
  [∀ v, CompactSpace (D.Gv v)] [∀ v, T2Space (D.Gv v)] [∀ v, TotallyDisconnectedSpace (D.Gv v)]

lemma ext1_mem_Sha_iff (M : DiscMod D.G) (x : D.H 1 M) :
    x ∈ D.Sha 1 M ↔ ext1Equiv D.G M x ∈ D.ShaH1 M := by
  rw [mem_Sha_iff, mem_ShaH1]
  refine and_congr (forall_congr' fun v => ?_) ?_
  · rw [← ext1Equiv_resExt, AddEquiv.map_eq_zero_iff]
  · rw [← ext1Equiv_resExt, AddEquiv.map_eq_zero_iff]

lemma ext2_mem_Sha_iff (M : DiscMod D.G) (x : D.H 2 M) :
    x ∈ D.Sha 2 M ↔ ext2Equiv D.G M x ∈ D.ShaH2 M := by
  rw [mem_Sha_iff, mem_ShaH2]
  refine and_congr (forall_congr' fun v => ?_) ?_
  · rw [← ext2Equiv_resExt, AddEquiv.map_eq_zero_iff]
  · rw [← ext2Equiv_resExt, AddEquiv.map_eq_zero_iff]

/-- `Ш¹` explicit `≃` `Ш¹` in `Ext`, through `ext1Equiv`. -/
def shaH1Equiv (M : DiscMod D.G) : D.ShaH1 M ≃+ D.Sha 1 M where
  toFun y := ⟨(ext1Equiv D.G M).symm y, (D.ext1_mem_Sha_iff M _).2 (by
    rw [AddEquiv.apply_symm_apply]
    exact y.2)⟩
  invFun x := ⟨ext1Equiv D.G M x, (D.ext1_mem_Sha_iff M _).1 x.2⟩
  left_inv y := Subtype.ext (AddEquiv.apply_symm_apply _ _)
  right_inv x := Subtype.ext (AddEquiv.symm_apply_apply _ _)
  map_add' y y' := Subtype.ext (map_add _ _ _)

/-- `Ш²` explicit `≃` `Ш²` in `Ext`, through `ext2Equiv`. -/
def shaH2Equiv (M : DiscMod D.G) : D.ShaH2 M ≃+ D.Sha 2 M where
  toFun y := ⟨(ext2Equiv D.G M).symm y, (D.ext2_mem_Sha_iff M _).2 (by
    rw [AddEquiv.apply_symm_apply]
    exact y.2)⟩
  invFun x := ⟨ext2Equiv D.G M x, (D.ext2_mem_Sha_iff M _).1 x.2⟩
  left_inv y := Subtype.ext (AddEquiv.apply_symm_apply _ _)
  right_inv x := Subtype.ext (AddEquiv.symm_apply_apply _ _)
  map_add' y y' := Subtype.ext (map_add _ _ _)

/-! ### Reciprocity -/

/-- **Reciprocity** for continuous `2`-cocycles of `μ`: `Σ_v inv_v [u_v] + inv_ℝ [u_ℝ] = 0`.
The cocycle `u` has finite image (continuous on a compact group, discrete values), hence takes
values in `μ[2^m]` for some `m`; its class there lies in `H²(G, μ[2^m])`, whose localization is
killed by `γ²` (`PoitouTate410b`, `Im β² ⊆ Ker γ²`), and `γ²` evaluated at the inclusion
`μ[2^m] → μ` is the sum above. -/
theorem reciprocity (hPT : D.PoitouTate410b) (hμ : D.MuTwoPrimary)
    {u : D.G × D.G → DiscMod.tauV D.μ} (hu : u ∈ Z2 D.G (DiscMod.tauV D.μ)) :
    (∑ v, D.invv v ((ext2Equiv (D.Gv v) ((pullbackDisc (D.φv v)).obj D.μ)).symm
        (cls _ (res2 (D.φv v) u)))) +
      D.invR ((ext2Equiv D.GR ((pullbackDisc D.φR).obj D.μ)).symm
        (cls _ (res2 D.φR u))) = 0 := by
  obtain ⟨huc, -⟩ := mem_Z2_iff'.1 hu
  have hfin : (Set.range u).Finite := (isCompact_range huc).finite_of_discrete
  have htor : ∀ x : DiscMod.tauV D.μ, ∃ n : ℕ, (2 ^ n : ℕ) • x = 0 := hμ.1
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ q, (2 ^ m : ℕ) • u q = 0 := by
    refine ⟨hfin.toFinset.sup fun x => Classical.choose (htor x), fun q => ?_⟩
    have hle : Classical.choose (htor (u q)) ≤ hfin.toFinset.sup fun x =>
        Classical.choose (htor x) :=
      Finset.le_sup (f := fun x => Classical.choose (htor x)) (hfin.mem_toFinset.2 ⟨q, rfl⟩)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    rw [hk, pow_add, mul_comm, mul_smul, Classical.choose_spec (htor (u q)), smul_zero]
  let u₀ : D.G × D.G → DiscMod.tauV (muTors D.μ m) := fun q => ⟨u q, hm q⟩
  have hu₀ : u₀ ∈ Z2 D.G (DiscMod.tauV (muTors D.μ m)) :=
    mem_Z2_of_injective_comp_mem_Z2 (φ := torsVal D.μ m) (torsVal_injective D.μ m)
      (fun _ _ => rfl) (fun _ => rfl) hu
  let c : D.H 2 (muTors D.μ m) :=
    (ext2Equiv D.G (muTors D.μ m)).symm (QuotientAddGroup.mk ⟨u₀, hu₀⟩)
  have hc : ext2Equiv D.G (muTors D.μ m) c = QuotientAddGroup.mk ⟨u₀, hu₀⟩ :=
    AddEquiv.apply_symm_apply _ _
  have hM : IsFinTwo (muTors D.μ m) := muTors_isFinTwo D.μ m (hμ.2 m)
  have h0 : D.gamma2 (muTors D.μ m) (D.loc 2 (muTors D.μ m) c) = 0 :=
    ((hPT _ hM).1 _).2 ⟨c, rfl⟩
  have h1 : D.gamma2 (muTors D.μ m) (D.loc 2 (muTors D.μ m) c) (torsIncl D.μ m) = 0 := by
    rw [h0]
    rfl
  rw [gamma2_apply] at h1
  rw [← h1]
  congr 1
  · exact Finset.sum_congr rfl fun v _ => congrArg (D.invv v)
      (symm_cls_res (D.φv v) (torsIncl D.μ m) c ⟨u₀, hu₀⟩ hc)
  · exact congrArg D.invR (symm_cls_res D.φR (torsIncl D.μ m) c ⟨u₀, hu₀⟩ hc)

/-! ### Admissible choices and the value of the pairing -/

variable (A : DiscMod D.G) (hA : IsFinTwo A)

/-- **Admissible choices** for representatives `x′` of `[x′] ∈ Ш¹(A′)` and `x` of
`[x] ∈ Ш²(A)`: a continuous `2`-cochain `z` of `μ` with `d² z = x′ ∪ x`, and local `0`-cochains
`y′_v`, `y′_ℝ` of `A′` with `d⁰ y′_v = x′_v`, `d⁰ y′_ℝ = x′_ℝ`. -/
def Adm (x' : D.G → DiscMod.tauV (dualTwo A hA.1 D.μ)) (x : D.G × D.G → DiscMod.tauV A)
    (z : D.G × D.G → DiscMod.tauV D.μ)
    (yv : ∀ v, DiscMod.tauV ((pullbackDisc (D.φv v)).obj (dualTwo A hA.1 D.μ)))
    (yR : DiscMod.tauV ((pullbackDisc D.φR).obj (dualTwo A hA.1 D.μ))) : Prop :=
  Continuous z ∧ d2 D.G (DiscMod.tauV D.μ) z = cup12 (evPair A D.μ hA.1) x' x ∧
    (∀ v, d0 (D.Gv v) _ (yv v) = res1 (D.φv v) x') ∧ d0 D.GR _ yR = res1 D.φR x'

/-- The value `Σ_v inv_v[y′_v ∪ x_v − z_v] + inv_ℝ[y′_ℝ ∪ x_ℝ − z_ℝ]` (NSW p. 487, first
expression). -/
def val (x : D.G × D.G → DiscMod.tauV A) (z : D.G × D.G → DiscMod.tauV D.μ)
    (yv : ∀ v, DiscMod.tauV ((pullbackDisc (D.φv v)).obj (dualTwo A hA.1 D.μ)))
    (yR : DiscMod.tauV ((pullbackDisc D.φR).obj (dualTwo A hA.1 D.μ))) : Λ₂ :=
  (∑ v, locVal A D.μ hA.1 (D.φv v) (D.invv v) x z (yv v)) +
    locVal A D.μ hA.1 D.φR D.invR x z yR

omit [CompactSpace D.G] [T2Space D.G] [TotallyDisconnectedSpace D.G]
  [∀ v, CompactSpace (D.Gv v)] [∀ v, T2Space (D.Gv v)] [∀ v, TotallyDisconnectedSpace (D.Gv v)] in
/-- **Existence of admissible choices** (NSW p. 487, with decision (b)): `y′_v`, `y′_ℝ` exist
since `x′` is in `Ш¹`; `z` exists by `H3RealInjective` applied to `x′ ∪ x`, a continuous
`3`-cocycle with values in `μ[2^k]` (`2^k` kills `A`) whose real restriction
`x′_ℝ ∪ x_ℝ = d⁰y′_ℝ ∪ x_ℝ = d²(y′_ℝ ∪ x_ℝ)` is a coboundary. -/
theorem exists_adm (hH3 : D.H3RealInjective) (hμ : D.MuTwoPrimary)
    {x' : D.G → DiscMod.tauV (dualTwo A hA.1 D.μ)} (hx' : D.ShaZ1 _ x')
    {x : D.G × D.G → DiscMod.tauV A} (hx : x ∈ Z2 D.G (DiscMod.tauV A)) :
    ∃ z yv yR, D.Adm A hA x' x z yv yR := by
  obtain ⟨hx'Z, hx'v, hx'R⟩ := hx'
  obtain ⟨hxc, hxd⟩ := mem_Z2_iff'.1 hx
  choose yv hyv using fun v => AddMonoidHom.mem_range.1 (hx'v v)
  obtain ⟨yR, hyR⟩ := AddMonoidHom.mem_range.1 hx'R
  obtain ⟨k, hk⟩ := hA.2
  have hck : ∀ q, (2 ^ k : ℕ) • (cup12 (evPair A D.μ hA.1) x' x q : D.μ.obj.V) = 0 :=
    fun q => evPair_kill A D.μ hA.1 hk _ _
  let ck : D.G × D.G × D.G → DiscMod.tauV (muTors D.μ k) :=
    fun q => ⟨cup12 (evPair A D.μ hA.1) x' x q, hck q⟩
  have hcZ : cup12 (evPair A D.μ hA.1) x' x ∈ Z3 D.G (DiscMod.tauV D.μ) :=
    cup12_mem_Z3 _ (evPair_smul A D.μ hA.1) (continuous_pairing_of_discrete _) hx'Z hx
  obtain ⟨hcc, hcd⟩ := mem_Z3_iff.1 hcZ
  have hckZ : ck ∈ Z3 D.G (DiscMod.tauV (muTors D.μ k)) := by
    refine mem_Z3_iff.2 ⟨continuous_of_torsVal D.μ k hcc, ?_⟩
    funext q
    apply torsVal_injective D.μ k
    rw [← congrFun (d3_map (torsVal D.μ k) (fun _ _ => rfl) ck) q]
    exact (congrFun hcd q).trans (map_zero (torsVal D.μ k)).symm
  have hR : res3 D.φR ck ∈ B3 D.GR (DiscMod.tauV ((pullbackDisc D.φR).obj (muTors D.μ k))) := by
    have he0 : ∀ q, (2 ^ k : ℕ) •
        (cup02 (evPairRes A D.μ hA.1 D.φR) yR (res2 D.φR x) q : D.μ.obj.V) = 0 :=
      fun q => evPair_kill A D.μ hA.1 hk _ _
    let e : D.GR × D.GR → DiscMod.tauV ((pullbackDisc D.φR).obj (muTors D.μ k)) :=
      fun q => ⟨cup02 (evPairRes A D.μ hA.1 D.φR) yR (res2 D.φR x) q, he0 q⟩
    refine mem_B3_iff.2 ⟨e, continuous_of_torsValRes D.μ k D.φR (f := e)
      (continuous_cup02 (continuous_pairing_of_discrete (evPairRes A D.μ hA.1 D.φR)) yR
        (continuous_res2 D.φR hxc)), ?_⟩
    funext q
    apply torsValRes_injective D.μ k D.φR
    rw [← congrFun (d2_map (torsValRes D.μ k D.φR) (fun _ _ => rfl) e) q]
    change d2 D.GR _ (cup02 (evPairRes A D.μ hA.1 D.φR) yR (res2 D.φR x)) q = _
    rw [d2_cup02 _ (evPairRes_smul A D.μ hA.1 D.φR), hyR, d2_res, hxd]
    have h0 : res3 D.φR (0 : D.G × D.G × D.G → DiscMod.tauV A) = 0 := rfl
    rw [h0, map_zero, add_zero]
    rfl
  obtain ⟨zk, hzk, hdzk⟩ :=
    mem_B3_iff.1 (hH3 _ (muTors_isFinTwo D.μ k (hμ.2 k)) ck hckZ hR)
  refine ⟨fun q => torsVal D.μ k (zk q), yv, yR, continuous_of_discreteTopology.comp hzk, ?_,
    hyv, hyR⟩
  rw [d2_map (torsVal D.μ k) (fun _ _ => rfl), hdzk]
  rfl

/-- **Independence of `z`, `y′_v`, `y′_ℝ`.** Two choices of `y′_v` differ by an invariant `t`,
and `t ∪ x_v = d¹(t ∪ y_v)` for `x_v = d¹ y_v` (here the cochains `y_v` of NSW enter); two choices
of `z` differ by a continuous `2`-cocycle `u` of `μ`, and the values differ by
`-(Σ_v inv_v [u_v] + inv_ℝ [u_ℝ]) = 0` (`reciprocity`). -/
theorem val_indep (hPT : D.PoitouTate410b) (hμ : D.MuTwoPrimary)
    {x' : D.G → DiscMod.tauV (dualTwo A hA.1 D.μ)} {x : D.G × D.G → DiscMod.tauV A}
    {z z' : D.G × D.G → DiscMod.tauV D.μ}
    {yv yv' : ∀ v, DiscMod.tauV ((pullbackDisc (D.φv v)).obj (dualTwo A hA.1 D.μ))}
    {yR yR' : DiscMod.tauV ((pullbackDisc D.φR).obj (dualTwo A hA.1 D.μ))}
    (hx : D.ShaZ2 A x) (h₁ : D.Adm A hA x' x z yv yR) (h₂ : D.Adm A hA x' x z' yv' yR') :
    D.val A hA x z yv yR = D.val A hA x z' yv' yR' := by
  obtain ⟨hxZ, hxv, hxR⟩ := hx
  obtain ⟨hz, hdz, hyv, hyR⟩ := h₁
  obtain ⟨hz', hdz', hyv', hyR'⟩ := h₂
  have hu : z - z' ∈ Z2 D.G (DiscMod.tauV D.μ) :=
    mem_Z2_iff'.2 ⟨hz.sub hz', by rw [map_sub, hdz, hdz', sub_self]⟩
  have step1 : D.val A hA x z yv yR = D.val A hA x z yv' yR' := by
    unfold val
    congr 1
    · exact Finset.sum_congr rfl fun v _ => locVal_congr_y A D.μ hA.1 (D.φv v) (D.invv v)
        hxZ (hxv v) hz hdz (hyv v) (hyv' v)
    · exact locVal_congr_y A D.μ hA.1 D.φR D.invR hxZ hxR hz hdz hyR hyR'
  have step2 : D.val A hA x z yv' yR' - D.val A hA x z' yv' yR' =
      -((∑ v, D.invv v ((ext2Equiv (D.Gv v) ((pullbackDisc (D.φv v)).obj D.μ)).symm
        (cls _ (res2 (D.φv v) (z - z'))))) +
      D.invR ((ext2Equiv D.GR ((pullbackDisc D.φR).obj D.μ)).symm
        (cls _ (res2 D.φR (z - z'))))) := by
    unfold val
    rw [add_sub_add_comm, ← Finset.sum_sub_distrib, neg_add, ← Finset.sum_neg_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun v _ => locVal_sub_z A D.μ hA.1 (D.φv v) (D.invv v)
        hxZ hz hz' hdz hdz' (hyv' v) (res2_mem_Z2 _ hu)
    · exact locVal_sub_z A D.μ hA.1 D.φR D.invR hxZ hz hz' hdz hdz' hyR' (res2_mem_Z2 _ hu)
  rw [D.reciprocity hPT hμ hu, neg_zero] at step2
  rw [step1]
  exact sub_eq_zero.1 step2

omit [CompactSpace D.G] in
/-- **Independence of the representative `x′`**: replacing `x′` by `x′ + d⁰ a` and the choices
by `z + a ∪ x`, `y′ + a` gives admissible choices with the same value. -/
theorem adm_shift_x' {x' : D.G → DiscMod.tauV (dualTwo A hA.1 D.μ)}
    {x : D.G × D.G → DiscMod.tauV A} {z : D.G × D.G → DiscMod.tauV D.μ}
    {yv : ∀ v, DiscMod.tauV ((pullbackDisc (D.φv v)).obj (dualTwo A hA.1 D.μ))}
    {yR : DiscMod.tauV ((pullbackDisc D.φR).obj (dualTwo A hA.1 D.μ))}
    (hx : x ∈ Z2 D.G (DiscMod.tauV A)) (h : D.Adm A hA x' x z yv yR)
    (a : DiscMod.tauV (dualTwo A hA.1 D.μ)) :
    D.Adm A hA (x' + d0 D.G _ a) x (z + cup02 (evPair A D.μ hA.1) a x)
        (fun v => yv v + toRes (D.φv v) a) (yR + toRes D.φR a) ∧
      D.val A hA x (z + cup02 (evPair A D.μ hA.1) a x) (fun v => yv v + toRes (D.φv v) a)
        (yR + toRes D.φR a) = D.val A hA x z yv yR := by
  obtain ⟨hxc, hxd⟩ := mem_Z2_iff'.1 hx
  obtain ⟨hz, hdz, hyv, hyR⟩ := h
  refine ⟨⟨hz.add (continuous_cup02 (continuous_pairing_of_discrete _) a hxc),
    dz_shift_x' A D.μ hA.1 hxd hdz a, fun v => ?_, ?_⟩, ?_⟩
  · rw [map_add, hyv v, d0_res]
    rfl
  · rw [map_add, hyR, d0_res]
    rfl
  · simp only [val, locVal_shift_x']

omit [CompactSpace D.G] in
/-- **Independence of the representative `x`**: replacing `x` by `x + d¹ b` (`b` continuous) and
`z` by `z - x′ ∪ b` gives admissible choices with the same value, the local cochains changing by
the coboundaries `d¹(y′_v ∪ b_v)`. -/
theorem adm_shift_x {x' : D.G → DiscMod.tauV (dualTwo A hA.1 D.μ)}
    {x : D.G × D.G → DiscMod.tauV A} {z : D.G × D.G → DiscMod.tauV D.μ}
    {yv : ∀ v, DiscMod.tauV ((pullbackDisc (D.φv v)).obj (dualTwo A hA.1 D.μ))}
    {yR : DiscMod.tauV ((pullbackDisc D.φR).obj (dualTwo A hA.1 D.μ))}
    (hx' : x' ∈ Z1 D.G (DiscMod.tauV (dualTwo A hA.1 D.μ))) (hx : x ∈ Z2 D.G (DiscMod.tauV A))
    (h : D.Adm A hA x' x z yv yR) {b : D.G → DiscMod.tauV A} (hb : Continuous b) :
    D.Adm A hA x' (x + d1 D.G _ b) (z - cup11 (evPair A D.μ hA.1) x' b) yv yR ∧
      D.val A hA (x + d1 D.G _ b) (z - cup11 (evPair A D.μ hA.1) x' b) yv yR =
        D.val A hA x z yv yR := by
  obtain ⟨hx'c, hx'd⟩ := mem_Z1_iff'.1 hx'
  obtain ⟨hz, hdz, hyv, hyR⟩ := h
  refine ⟨⟨hz.sub (continuous_cup11 (continuous_pairing_of_discrete _) hx'c hb),
    dz_shift_x A D.μ hA.1 hx'd hdz b, hyv, hyR⟩, ?_⟩
  unfold val
  congr 1
  · exact Finset.sum_congr rfl fun v _ => locVal_shift_x A D.μ hA.1 (D.φv v) (D.invv v)
      hx' hx hz hdz (hyv v) hb
  · exact locVal_shift_x A D.μ hA.1 D.φR D.invR hx' hx hz hdz hyR hb

omit [CompactSpace D.G] in
/-- Additivity in `x′`: choices for `x′₁` and `x′₂` add up to choices for `x′₁ + x′₂`. -/
theorem adm_add_left {x'₁ x'₂ : D.G → DiscMod.tauV (dualTwo A hA.1 D.μ)}
    {x : D.G × D.G → DiscMod.tauV A} {z₁ z₂ : D.G × D.G → DiscMod.tauV D.μ}
    {yv₁ yv₂ : ∀ v, DiscMod.tauV ((pullbackDisc (D.φv v)).obj (dualTwo A hA.1 D.μ))}
    {yR₁ yR₂ : DiscMod.tauV ((pullbackDisc D.φR).obj (dualTwo A hA.1 D.μ))}
    (hx : x ∈ Z2 D.G (DiscMod.tauV A)) (h₁ : D.Adm A hA x'₁ x z₁ yv₁ yR₁)
    (h₂ : D.Adm A hA x'₂ x z₂ yv₂ yR₂) :
    D.Adm A hA (x'₁ + x'₂) x (z₁ + z₂) (fun v => yv₁ v + yv₂ v) (yR₁ + yR₂) ∧
      D.val A hA x (z₁ + z₂) (fun v => yv₁ v + yv₂ v) (yR₁ + yR₂) =
        D.val A hA x z₁ yv₁ yR₁ + D.val A hA x z₂ yv₂ yR₂ := by
  obtain ⟨hz₁, hdz₁, hyv₁, hyR₁⟩ := h₁
  obtain ⟨hz₂, hdz₂, hyv₂, hyR₂⟩ := h₂
  refine ⟨⟨hz₁.add hz₂, by rw [map_add, hdz₁, hdz₂, map_add, AddMonoidHom.add_apply],
    fun v => by rw [map_add, hyv₁ v, hyv₂ v]; rfl, by rw [map_add, hyR₁, hyR₂]; rfl⟩, ?_⟩
  unfold val
  rw [add_add_add_comm, ← Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun v _ => locVal_add_left A D.μ hA.1 (D.φv v) (D.invv v)
      hx hz₁ hz₂ hdz₁ hdz₂ (hyv₁ v) (hyv₂ v)
  · exact locVal_add_left A D.μ hA.1 D.φR D.invR hx hz₁ hz₂ hdz₁ hdz₂ hyR₁ hyR₂

omit [CompactSpace D.G] in
/-- Additivity in `x`: choices for `x₁` and `x₂` (with common `y′`) add up to choices for
`x₁ + x₂`. -/
theorem adm_add_right {x' : D.G → DiscMod.tauV (dualTwo A hA.1 D.μ)}
    {x₁ x₂ : D.G × D.G → DiscMod.tauV A} {z₁ z₂ : D.G × D.G → DiscMod.tauV D.μ}
    {yv : ∀ v, DiscMod.tauV ((pullbackDisc (D.φv v)).obj (dualTwo A hA.1 D.μ))}
    {yR : DiscMod.tauV ((pullbackDisc D.φR).obj (dualTwo A hA.1 D.μ))}
    (hx₁ : x₁ ∈ Z2 D.G (DiscMod.tauV A)) (hx₂ : x₂ ∈ Z2 D.G (DiscMod.tauV A))
    (h₁ : D.Adm A hA x' x₁ z₁ yv yR) (h₂ : D.Adm A hA x' x₂ z₂ yv yR) :
    D.Adm A hA x' (x₁ + x₂) (z₁ + z₂) yv yR ∧
      D.val A hA (x₁ + x₂) (z₁ + z₂) yv yR = D.val A hA x₁ z₁ yv yR + D.val A hA x₂ z₂ yv yR := by
  obtain ⟨hz₁, hdz₁, hyv, hyR⟩ := h₁
  obtain ⟨hz₂, hdz₂, -, -⟩ := h₂
  refine ⟨⟨hz₁.add hz₂, by rw [map_add, hdz₁, hdz₂, map_add], hyv, hyR⟩, ?_⟩
  unfold val
  rw [add_add_add_comm, ← Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun v _ => locVal_add_right A D.μ hA.1 (D.φv v) (D.invv v)
      hx₁ hx₂ hz₁ hz₂ hdz₁ hdz₂ (hyv v)
  · exact locVal_add_right A D.μ hA.1 D.φR D.invR hx₁ hx₂ hz₁ hz₂ hdz₁ hdz₂ hyR

/-! ### The pairing on representatives and on classes -/

/-- The type of choices `(z, (y′_v)_v, y′_ℝ)`. -/
abbrev Choice : Type :=
  (D.G × D.G → DiscMod.tauV D.μ) ×
    (∀ v, DiscMod.tauV ((pullbackDisc (D.φv v)).obj (dualTwo A hA.1 D.μ))) ×
      DiscMod.tauV ((pullbackDisc D.φR).obj (dualTwo A hA.1 D.μ))

/-- The pairing on representatives: the value on some admissible choice (chosen), `0` if there is
none. -/
def cocPair (x' : D.G → DiscMod.tauV (dualTwo A hA.1 D.μ)) (x : D.G × D.G → DiscMod.tauV A) :
    Λ₂ :=
  haveI := Classical.propDecidable (∃ w : D.Choice A hA, D.Adm A hA x' x w.1 w.2.1 w.2.2)
  if h : ∃ w : D.Choice A hA, D.Adm A hA x' x w.1 w.2.1 w.2.2 then
    D.val A hA x h.choose.1 h.choose.2.1 h.choose.2.2
  else 0

theorem cocPair_eq (hPT : D.PoitouTate410b) (hμ : D.MuTwoPrimary)
    {x' : D.G → DiscMod.tauV (dualTwo A hA.1 D.μ)} {x : D.G × D.G → DiscMod.tauV A}
    {z : D.G × D.G → DiscMod.tauV D.μ}
    {yv : ∀ v, DiscMod.tauV ((pullbackDisc (D.φv v)).obj (dualTwo A hA.1 D.μ))}
    {yR : DiscMod.tauV ((pullbackDisc D.φR).obj (dualTwo A hA.1 D.μ))}
    (hx : D.ShaZ2 A x) (h : D.Adm A hA x' x z yv yR) :
    D.cocPair A hA x' x = D.val A hA x z yv yR := by
  have hex : ∃ w : D.Choice A hA, D.Adm A hA x' x w.1 w.2.1 w.2.2 := ⟨(z, yv, yR), h⟩
  unfold cocPair
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact D.val_indep A hA hPT hμ hx (Classical.choose_spec hex) h

/-- The pairing on representatives depends only on the classes. -/
theorem cocPair_congr (hH3 : D.H3RealInjective) (hPT : D.PoitouTate410b) (hμ : D.MuTwoPrimary)
    {x'₁ x'₂ : D.G → DiscMod.tauV (dualTwo A hA.1 D.μ)} {x₁ x₂ : D.G × D.G → DiscMod.tauV A}
    (hx'₁ : D.ShaZ1 _ x'₁) (hx'₂ : D.ShaZ1 _ x'₂) (hx₁ : D.ShaZ2 A x₁) (hx₂ : D.ShaZ2 A x₂)
    (h' : x'₁ - x'₂ ∈ B1 D.G (DiscMod.tauV (dualTwo A hA.1 D.μ)))
    (h : x₁ - x₂ ∈ B2 D.G (DiscMod.tauV A)) :
    D.cocPair A hA x'₁ x₁ = D.cocPair A hA x'₂ x₂ := by
  obtain ⟨z, yv, yR, hadm⟩ := D.exists_adm A hA hH3 hμ hx'₂ hx₂.1
  obtain ⟨a, ha⟩ := AddMonoidHom.mem_range.1 h'
  obtain ⟨b, hb, hbx⟩ := mem_B2_iff.1 h
  have e1 : x'₁ = x'₂ + d0 D.G _ a := by
    rw [ha]
    abel
  have e2 : x₁ = x₂ + d1 D.G _ b := by
    rw [hbx]
    abel
  have hZ : x'₂ + d0 D.G _ a ∈ Z1 D.G (DiscMod.tauV (dualTwo A hA.1 D.μ)) := by
    rw [← e1]
    exact hx'₁.1
  have hS : D.ShaZ2 A (x₂ + d1 D.G _ b) := by
    rw [← e2]
    exact hx₁
  obtain ⟨hA1, hv1⟩ := D.adm_shift_x' A hA hx₂.1 hadm a
  obtain ⟨hA2, hv2⟩ := D.adm_shift_x A hA hZ hx₂.1 hA1 hb
  rw [D.cocPair_eq A hA hPT hμ hx₂ hadm, e1, e2, D.cocPair_eq A hA hPT hμ hS hA2, hv2, hv1]

theorem cocPair_add_left (hH3 : D.H3RealInjective) (hPT : D.PoitouTate410b)
    (hμ : D.MuTwoPrimary) {x'₁ x'₂ : D.G → DiscMod.tauV (dualTwo A hA.1 D.μ)}
    {x : D.G × D.G → DiscMod.tauV A} (hx'₁ : D.ShaZ1 _ x'₁) (hx'₂ : D.ShaZ1 _ x'₂)
    (hx : D.ShaZ2 A x) :
    D.cocPair A hA (x'₁ + x'₂) x = D.cocPair A hA x'₁ x + D.cocPair A hA x'₂ x := by
  obtain ⟨z₁, yv₁, yR₁, h₁⟩ := D.exists_adm A hA hH3 hμ hx'₁ hx.1
  obtain ⟨z₂, yv₂, yR₂, h₂⟩ := D.exists_adm A hA hH3 hμ hx'₂ hx.1
  obtain ⟨h, hv⟩ := D.adm_add_left A hA hx.1 h₁ h₂
  rw [D.cocPair_eq A hA hPT hμ hx h, D.cocPair_eq A hA hPT hμ hx h₁,
    D.cocPair_eq A hA hPT hμ hx h₂, hv]

theorem cocPair_add_right (hH3 : D.H3RealInjective) (hPT : D.PoitouTate410b)
    (hμ : D.MuTwoPrimary) {x' : D.G → DiscMod.tauV (dualTwo A hA.1 D.μ)}
    {x₁ x₂ : D.G × D.G → DiscMod.tauV A} (hx' : D.ShaZ1 _ x') (hx₁ : D.ShaZ2 A x₁)
    (hx₂ : D.ShaZ2 A x₂) :
    D.cocPair A hA x' (x₁ + x₂) = D.cocPair A hA x' x₁ + D.cocPair A hA x' x₂ := by
  obtain ⟨z₁, yv, yR, h₁⟩ := D.exists_adm A hA hH3 hμ hx' hx₁.1
  obtain ⟨z₂, yv₂, yR₂, h₂⟩ := D.exists_adm A hA hH3 hμ hx' hx₂.1
  have h₂' : D.Adm A hA x' x₂ z₂ yv yR := ⟨h₂.1, h₂.2.1, h₁.2.2.1, h₁.2.2.2⟩
  obtain ⟨h, hv⟩ := D.adm_add_right A hA hx₁.1 hx₂.1 h₁ h₂'
  rw [D.cocPair_eq A hA hPT hμ (D.shaZ2_add hx₁ hx₂) h, D.cocPair_eq A hA hPT hμ hx₁ h₁,
    D.cocPair_eq A hA hPT hμ hx₂ h₂', hv]

variable {A} in
/-- A chosen representative cocycle of a class in explicit `H¹`. -/
def rep1 {M : DiscMod D.G} (X : DiscMod.H1 M) : Z1 D.G (DiscMod.tauV M) :=
  (QuotientAddGroup.mk_surjective X).choose

omit [CompactSpace D.G] [T2Space D.G] [TotallyDisconnectedSpace D.G]
  [∀ v, CompactSpace (D.Gv v)] [∀ v, T2Space (D.Gv v)] [∀ v, TotallyDisconnectedSpace (D.Gv v)] in
lemma rep1_spec {M : DiscMod D.G} (X : DiscMod.H1 M) :
    (QuotientAddGroup.mk (D.rep1 X) : DiscMod.H1 M) = X :=
  (QuotientAddGroup.mk_surjective X).choose_spec

/-- A chosen representative cocycle of a class in explicit `H²`. -/
def rep2 {M : DiscMod D.G} (X : DiscMod.H2 M) : Z2 D.G (DiscMod.tauV M) :=
  (QuotientAddGroup.mk_surjective X).choose

omit [CompactSpace D.G] [T2Space D.G] [TotallyDisconnectedSpace D.G]
  [∀ v, CompactSpace (D.Gv v)] [∀ v, T2Space (D.Gv v)] [∀ v, TotallyDisconnectedSpace (D.Gv v)] in
lemma rep2_spec {M : DiscMod D.G} (X : DiscMod.H2 M) :
    (QuotientAddGroup.mk (D.rep2 X) : DiscMod.H2 M) = X :=
  (QuotientAddGroup.mk_surjective X).choose_spec

omit [CompactSpace D.G] [T2Space D.G] [TotallyDisconnectedSpace D.G]
  [∀ v, CompactSpace (D.Gv v)] [∀ v, T2Space (D.Gv v)] [∀ v, TotallyDisconnectedSpace (D.Gv v)] in
lemma shaZ1_rep {M : DiscMod D.G} (X : D.ShaH1 M) : D.ShaZ1 M (D.rep1 X.1 : D.G → _) :=
  D.shaZ1_of_mem _ (by rw [rep1_spec]; exact X.2)

omit [CompactSpace D.G] [T2Space D.G] [TotallyDisconnectedSpace D.G]
  [∀ v, CompactSpace (D.Gv v)] [∀ v, T2Space (D.Gv v)] [∀ v, TotallyDisconnectedSpace (D.Gv v)] in
lemma shaZ2_rep {M : DiscMod D.G} (X : D.ShaH2 M) : D.ShaZ2 M (D.rep2 X.1 : D.G × D.G → _) :=
  D.shaZ2_of_mem _ (by rw [rep2_spec]; exact X.2)

lemma cocPair_rep_add_left (hH3 : D.H3RealInjective) (hPT : D.PoitouTate410b)
    (hμ : D.MuTwoPrimary) (X'₁ X'₂ : D.ShaH1 (dualTwo A hA.1 D.μ)) (X : D.ShaH2 A) :
    D.cocPair A hA (D.rep1 (X'₁ + X'₂).1 : D.G → _) (D.rep2 X.1 : D.G × D.G → _) =
      D.cocPair A hA (D.rep1 X'₁.1 : D.G → _) (D.rep2 X.1 : D.G × D.G → _) +
        D.cocPair A hA (D.rep1 X'₂.1 : D.G → _) (D.rep2 X.1 : D.G × D.G → _) := by
  have hcls : (QuotientAddGroup.mk (D.rep1 (X'₁ + X'₂).1) : DiscMod.H1 _) =
      QuotientAddGroup.mk (D.rep1 X'₁.1 + D.rep1 X'₂.1) := by
    rw [QuotientAddGroup.mk_add, rep1_spec, rep1_spec, rep1_spec]
    rfl
  rw [D.cocPair_congr A hA hH3 hPT hμ (D.shaZ1_rep _) (D.shaZ1_add (D.shaZ1_rep X'₁)
    (D.shaZ1_rep X'₂)) (D.shaZ2_rep X) (D.shaZ2_rep X) (H1pi_eq_iff.1 hcls)
    (by rw [sub_self]; exact zero_mem _), D.cocPair_add_left A hA hH3 hPT hμ (D.shaZ1_rep X'₁)
    (D.shaZ1_rep X'₂) (D.shaZ2_rep X)]

lemma cocPair_rep_add_right (hH3 : D.H3RealInjective) (hPT : D.PoitouTate410b)
    (hμ : D.MuTwoPrimary) (X' : D.ShaH1 (dualTwo A hA.1 D.μ)) (X₁ X₂ : D.ShaH2 A) :
    D.cocPair A hA (D.rep1 X'.1 : D.G → _) (D.rep2 (X₁ + X₂).1 : D.G × D.G → _) =
      D.cocPair A hA (D.rep1 X'.1 : D.G → _) (D.rep2 X₁.1 : D.G × D.G → _) +
        D.cocPair A hA (D.rep1 X'.1 : D.G → _) (D.rep2 X₂.1 : D.G × D.G → _) := by
  have hcls : (QuotientAddGroup.mk (D.rep2 (X₁ + X₂).1) : DiscMod.H2 A) =
      QuotientAddGroup.mk (D.rep2 X₁.1 + D.rep2 X₂.1) := by
    rw [QuotientAddGroup.mk_add, rep2_spec, rep2_spec, rep2_spec]
    rfl
  rw [D.cocPair_congr A hA hH3 hPT hμ (D.shaZ1_rep X') (D.shaZ1_rep X') (D.shaZ2_rep _)
    (D.shaZ2_add (D.shaZ2_rep X₁) (D.shaZ2_rep X₂)) (by rw [sub_self]; exact zero_mem _)
    (H2pi_eq_iff.1 hcls), D.cocPair_add_right A hA hH3 hPT hμ (D.shaZ1_rep X')
    (D.shaZ2_rep X₁) (D.shaZ2_rep X₂)]

/-- The pairing with a fixed class of `Ш¹(A′)`. -/
def shaPairingRight (hH3 : D.H3RealInjective) (hPT : D.PoitouTate410b) (hμ : D.MuTwoPrimary)
    (X' : D.ShaH1 (dualTwo A hA.1 D.μ)) : D.ShaH2 A →+ Λ₂ :=
  AddMonoidHom.mk'
    (fun X => D.cocPair A hA (D.rep1 X'.1 : D.G → _) (D.rep2 X.1 : D.G × D.G → _))
    fun X₁ X₂ => D.cocPair_rep_add_right A hA hH3 hPT hμ X' X₁ X₂

/-- **The explicit Poitou–Tate pairing** `Ш¹(G_S, A′) × Ш²(G_S, A) → Λ₂` of NSW p. 487:
`[x′] ⊔ [x] = Σ_v inv_v[y′_v ∪ x_v − z_v] + inv_ℝ[y′_ℝ ∪ x_ℝ − z_ℝ]` for any representatives and
any admissible choices (`shaPairing_apply`). -/
def shaPairing (hH3 : D.H3RealInjective) (hPT : D.PoitouTate410b) (hμ : D.MuTwoPrimary) :
    D.ShaH1 (dualTwo A hA.1 D.μ) →+ D.ShaH2 A →+ Λ₂ :=
  AddMonoidHom.mk' (fun X' => D.shaPairingRight A hA hH3 hPT hμ X')
    fun X'₁ X'₂ => AddMonoidHom.ext fun X => D.cocPair_rep_add_left A hA hH3 hPT hμ X'₁ X'₂ X

/-- **The value of the pairing** on representatives `x′`, `x` and arbitrary admissible choices
`z`, `y′_v`, `y′_ℝ` (NSW p. 487, first expression):
`⟨[x′], [x]⟩ = Σ_v inv_v[y′_v ∪ x_v − z_v] + inv_ℝ[y′_ℝ ∪ x_ℝ − z_ℝ]`. -/
theorem shaPairing_apply (hH3 : D.H3RealInjective) (hPT : D.PoitouTate410b)
    (hμ : D.MuTwoPrimary) (x' : Z1 D.G (DiscMod.tauV (dualTwo A hA.1 D.μ)))
    (hx' : (QuotientAddGroup.mk x' : DiscMod.H1 _) ∈ D.ShaH1 (dualTwo A hA.1 D.μ))
    (x : Z2 D.G (DiscMod.tauV A)) (hx : (QuotientAddGroup.mk x : DiscMod.H2 A) ∈ D.ShaH2 A)
    {z : D.G × D.G → DiscMod.tauV D.μ}
    {yv : ∀ v, DiscMod.tauV ((pullbackDisc (D.φv v)).obj (dualTwo A hA.1 D.μ))}
    {yR : DiscMod.tauV ((pullbackDisc D.φR).obj (dualTwo A hA.1 D.μ))}
    (h : D.Adm A hA x' x z yv yR) :
    D.shaPairing A hA hH3 hPT hμ ⟨_, hx'⟩ ⟨_, hx⟩ =
      (∑ v, D.invv v ((ext2Equiv (D.Gv v) ((pullbackDisc (D.φv v)).obj D.μ)).symm
        (cls _ (cup02 (evPairRes A D.μ hA.1 (D.φv v)) (yv v) (res2 (D.φv v) x) -
          res2 (D.φv v) z)))) +
      D.invR ((ext2Equiv D.GR ((pullbackDisc D.φR).obj D.μ)).symm
        (cls _ (cup02 (evPairRes A D.μ hA.1 D.φR) yR (res2 D.φR x) - res2 D.φR z))) := by
  change D.cocPair A hA (D.rep1 (QuotientAddGroup.mk x') : D.G → _)
    (D.rep2 (QuotientAddGroup.mk x) : D.G × D.G → _) = _
  rw [D.cocPair_congr A hA hH3 hPT hμ (D.shaZ1_rep ⟨_, hx'⟩) (D.shaZ1_of_mem x' hx')
    (D.shaZ2_rep ⟨_, hx⟩) (D.shaZ2_of_mem x hx) (H1pi_eq_iff.1 (D.rep1_spec _))
    (H2pi_eq_iff.1 (D.rep2_spec _)), D.cocPair_eq A hA hPT hμ (D.shaZ2_of_mem x hx) h]
  rfl

/-- **NSW (8.6.7) with (8.6.8): the explicit pairing is perfect.** NSW, p. 485: "(8.6.7) Theorem
(Poitou-Tate Duality). Let A be a finitely generated G_S-module with #tor(A) ∈ ℕ(S). Then there is
a perfect pairing*) Ш¹(G_S, A′) × Ш²(G_S, A) → ℚ/ℤ of finite groups, which is induced by the
cup-product, …" with the footnote "*) A pairing A × B → ℚ/ℤ is perfect if it induces isomorphisms
A ⥲ B^∨ and B ⥲ A^∨."; p. 487: "(8.6.8) Proposition. The pairing defined above coincides with the
pairing obtained in (8.6.7)."

Transcription: for every finite `A` of `2`-power order, both maps induced by `shaPairing`,
`Ш²(A) → Hom(Ш¹(A′), Λ₂)` and `Ш¹(A′) → Hom(Ш²(A), Λ₂)`, are bijective (the groups are
`2`-primary, so `ℚ/ℤ` may be replaced by `Λ₂ = ℚ₂/ℤ₂`). NSW with the canonical local invariants
`inv_𝔭` satisfies this leaf, as it does every conjunct of the joint invariant hypothesis, so that
existential hypothesis is implied by NSW; the witness it provides need not be the canonical one. -/
def ShaPairingPerfect : Prop :=
  ∀ (hH3 : D.H3RealInjective) (hPT : D.PoitouTate410b) (hμ : D.MuTwoPrimary)
    (A : DiscMod D.G) (hA : IsFinTwo A),
    Function.Bijective (D.shaPairing A hA hH3 hPT hμ).flip ∧
      Function.Bijective (D.shaPairing A hA hH3 hPT hμ)

end GSData

end ZInQ.Contrib.GaloisPT
