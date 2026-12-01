import ZInQKernel.Contrib.OneProof.GaloisKummerLocal

/-! # Poitou–Tate in degree one and the finite-level identification of `X₁`

Over an abstract `D : GSData` (in the application `G = G_S`), for a finite module `A` with dual
`A^D = Hom(A, μ)` (`dualTwo`):

* **Native local pairings in degree one** (`pairGen`, `pairLoc`, `pairR`):
  `H¹(G_v, A) × H¹(G_v, A^D) → Λ₂`, `(x, y) ↦ inv_v(pair₁₁(x, y'))`, where `y'` is the transport
  of `y` along `φ_v^* Hom(A, μ) ≅ Hom(φ_v^* A, φ_v^* μ)` (`ihomPullbackIso`) and `pair₁₁` is the
  cup product into `A ⊗ Hom(A, μ)` followed by evaluation; likewise at the real place with `inv_ℝ`.
  Their sum is the pairing `⟪·,·⟫ : P¹(A) × P¹(A^D) → Λ₂` (`plocPair`), and
  `γ¹ : P¹(A) → H¹(G, A^D)^∨`, `x ↦ (y ↦ ⟪x, β¹ y⟫)` (`gamma1`).
  Naturality (`pairGen_natural`, `plocPair_natural`, `gamma1_natural`): for `u : A' ⟶ A` with dual
  `u^D : A^D ⟶ A'^D`, `⟪u_* x, y⟫ = ⟪x, u^D_* y⟫` and `γ¹_A(u_* x) = γ¹_{A'}(x) ∘ u^D_*`; this comes
  from `pair₁₁_extMap` and the naturality of `resExt`.
* **Literature statements** (`Prop`s, consumed as hypotheses): `PoitouTate410b_one` (Milne ADT I
  Thm 4.10(b) at `r = 1`: `Im β¹ = Ker γ¹`), `LocalDualityH1` (NSW (7.2.6) at `i = 1`: the local
  pairing is perfect) and its real analogue `LocalDualityH1R`.
* **Linear algebra of a pairing into `Λ₂`** (`annPair`, `annPair_inf`, `selDualEquiv`): for a
  pairing `B : P × Q → Λ₂` with `P → Q^∨` onto, `ann(V₁ ∩ V₂) = ann V₁ + ann V₂`; and for
  `λ : H → Q` and `L ⊆ Q`, with `Sel = λ⁻¹ L` and `Ш = ker λ`,
  `ker(Sel^∨ → Ш^∨) ≅ P / ann(λ(H) ∩ L)`.
* **The finite-level identification** (`GSTower.x1Equiv`): for local conditions `L n` whose
  annihilator is `W n`, `ker σ_n ≅ P¹(A_n) / (W_n + Im β¹)`, i.e.
  `(Sel_n / Ш¹_n)^∨ ≅ P¹(A_n)/(W_n + Im β¹(A_n))`; the inverse sends the class of `x` to
  `s ↦ ⟪x, β¹ s⟫` (`x1Equiv_symm_mk`). The isomorphisms commute with the transitions
  (`x1Equiv_compat`): on the left the dual of `Sel_n → Sel_{n+1}`, on the right the map induced
  by `u_n : A_{n+1} → A_n`. Hence they form a morphism of systems (`x1Hom`), and on the limits
  `ker(lim σ) ≅ lim_n P¹(A_n)/(W_n + Im β¹)` (`x1LimEquiv`, `kerσLimEquiv`); `ker ψ = ker(lim σ)`
  for `ψ = θ ∘ σ` (`ker_θσ`).
-/

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.TopDegreeDescent ZInQ.Contrib.DiscreteTensor

noncomputable section

namespace ZInQ.Contrib.GaloisPT

/-! ## Linear algebra of a pairing into `Λ₂` -/

section Annihilator

variable {P Q : Type} [AddCommGroup P] [AddCommGroup Q] (B : P →+ Q →+ Λ₂)

/-- The annihilator `{x ∈ P | ⟪x, V⟫ = 0}` of a subgroup `V ⊆ Q` under `B : P × Q → Λ₂`. -/
def annPair (V : AddSubgroup Q) : AddSubgroup P where
  carrier := {x | ∀ y ∈ V, B x y = 0}
  zero_mem' := fun y _ => by rw [map_zero, AddMonoidHom.zero_apply]
  add_mem' := fun {a b} ha hb y hy => by
    rw [map_add, AddMonoidHom.add_apply, ha y hy, hb y hy, add_zero]
  neg_mem' := fun {a} ha y hy => by rw [map_neg, AddMonoidHom.neg_apply, ha y hy, neg_zero]

lemma mem_annPair {V : AddSubgroup Q} {x : P} : x ∈ annPair B V ↔ ∀ y ∈ V, B x y = 0 :=
  Iff.rfl

lemma mem_annPair_map {Q' : Type} [AddCommGroup Q'] (K : AddSubgroup Q') (w : Q' →+ Q) (x : P) :
    x ∈ annPair B (K.map w) ↔ ∀ y ∈ K, B x (w y) = 0 := by
  constructor
  · intro h y hy
    exact h _ ⟨y, hy, rfl⟩
  · rintro h _ ⟨y, hy, rfl⟩
    exact h y hy

lemma annPair_antitone {V V' : AddSubgroup Q} (h : V ≤ V') : annPair B V' ≤ annPair B V :=
  fun _ hx y hy => hx y (h hy)

/-- **`ann(V₁ ∩ V₂) = ann V₁ + ann V₂`** when `x ↦ ⟪x, ·⟫ : P → Q^∨` is onto. For `x` killing
`V₁ ∩ V₂`, the character `⟪x, ·⟫|_{V₂}` vanishes on the kernel of `V₂ → Q/V₁`, so it is
`ψ ∘ (V₂ → Q/V₁)` for some `ψ ∈ (Q/V₁)^∨` (exactness of duality, `dual_exact`); writing
`ψ ∘ (Q → Q/V₁) = ⟪x₁, ·⟫`, one has `x₁ ∈ ann V₁` and `x - x₁ ∈ ann V₂`. -/
theorem annPair_inf (hB : Function.Surjective B) (V₁ V₂ : AddSubgroup Q) :
    annPair B (V₁ ⊓ V₂) = annPair B V₁ ⊔ annPair B V₂ := by
  refine le_antisymm ?_
    (sup_le (annPair_antitone B inf_le_left) (annPair_antitone B inf_le_right))
  intro x hx
  let j : V₂ →+ Q ⧸ V₁ := (QuotientAddGroup.mk' V₁).comp V₂.subtype
  let f : ↥(V₁ ⊓ V₂) →+ V₂ := AddSubgroup.inclusion inf_le_right
  have hjf : j.ker = f.range := by
    ext b
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
    constructor
    · intro hb
      have hb1 : (b : Q) ∈ V₁ := (QuotientAddGroup.eq_zero_iff _).mp hb
      exact ⟨⟨b, hb1, b.2⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact (QuotientAddGroup.eq_zero_iff _).mpr a.2.1
  have hχ : (B x).comp V₂.subtype ∈ (dualMap f).ker := by
    rw [AddMonoidHom.mem_ker]
    ext a
    exact hx (a : Q) a.2
  rw [dual_exact hjf] at hχ
  obtain ⟨ψ, hψ⟩ := hχ
  obtain ⟨x₁, hx₁⟩ := hB (ψ.comp (QuotientAddGroup.mk' V₁))
  have h1 : x₁ ∈ annPair B V₁ := fun y hy => by
    rw [hx₁, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
      (QuotientAddGroup.eq_zero_iff _).mpr hy, map_zero]
  have h2 : x - x₁ ∈ annPair B V₂ := fun y hy => by
    have h := DFunLike.congr_fun hψ ⟨y, hy⟩
    rw [map_sub, AddMonoidHom.sub_apply, hx₁, sub_eq_zero]
    exact h.symm
  have hx' : x = x₁ + (x - x₁) := by abel
  rw [hx']
  exact AddSubgroup.add_mem_sup h1 h2

variable {H : Type} [AddCommGroup H] (lam : H →+ Q) (L : AddSubgroup Q)

lemma ker_le_comap : lam.ker ≤ L.comap lam := fun y hy => by
  change lam y ∈ L
  rw [AddMonoidHom.mem_ker.mp hy]
  exact zero_mem _

/-- `x ↦ (s ↦ ⟪x, λ s⟫) : P → Sel^∨`, `Sel = λ⁻¹ L`. -/
def selPair : P →+ dual (L.comap lam) := (dualMap (lam.comp (L.comap lam).subtype)).comp B

lemma selPair_apply (x : P) (s : L.comap lam) : selPair B lam L x s = B x (lam s) := rfl

/-- `selPair` lands in `ker(Sel^∨ → Ш^∨)`, `Ш = ker λ`. -/
lemma selPair_mem (x : P) :
    selPair B lam L x ∈ (dualMap (AddSubgroup.inclusion (ker_le_comap lam L))).ker := by
  rw [AddMonoidHom.mem_ker]
  ext s
  change B x (lam s) = 0
  rw [AddMonoidHom.mem_ker.mp s.2, map_zero]

/-- `selPair` as a map to `ker(Sel^∨ → Ш^∨)`. -/
def selPairK : P →+ (dualMap (AddSubgroup.inclusion (ker_le_comap lam L))).ker :=
  (selPair B lam L).codRestrict _ (selPair_mem B lam L)

/-- `selPairK` is onto: a character of `Sel` killing `Ш` is `χ ∘ λ` (exactness of duality for
`Ш → Sel → Q`), and `χ = ⟪x, ·⟫`. -/
theorem selPairK_surjective (hB : Function.Surjective B) :
    Function.Surjective (selPairK B lam L) := by
  rintro ⟨φ, hφ⟩
  have hex : (lam.comp (L.comap lam).subtype).ker =
      (AddSubgroup.inclusion (ker_le_comap lam L)).range := by
    ext s
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
    constructor
    · intro hs
      exact ⟨⟨s, hs⟩, rfl⟩
    · rintro ⟨t, rfl⟩
      exact t.2
  rw [dual_exact hex] at hφ
  obtain ⟨χ, rfl⟩ := hφ
  obtain ⟨x, rfl⟩ := hB χ
  exact ⟨x, rfl⟩

/-- The kernel of `selPairK` is the annihilator of `λ(H) ∩ L = λ(Sel)`. -/
theorem ker_selPairK : (selPairK B lam L).ker = annPair B (lam.range ⊓ L) := by
  ext x
  rw [AddMonoidHom.mem_ker, mem_annPair]
  constructor
  · intro hx y hy
    obtain ⟨⟨s, rfl⟩, hs⟩ := hy
    have h := DFunLike.congr_fun (congrArg Subtype.val hx) ⟨s, hs⟩
    exact h
  · intro hx
    apply Subtype.ext
    ext s
    exact hx (lam s) ⟨⟨s, rfl⟩, s.2⟩

/-- **`ker(Sel^∨ → Ш^∨) ≅ P/(W + R)`** for `R = ann λ(H)`, `W = ann L`, when `P → Q^∨` is onto:
`selPairK` is onto with kernel `ann(λ(H) ∩ L) = ann λ(H) + ann L` (`annPair_inf`). -/
def selDualEquiv (hB : Function.Surjective B) (W R : AddSubgroup P)
    (hR : annPair B lam.range = R) (hW : W = annPair B L) :
    (dualMap (AddSubgroup.inclusion (ker_le_comap lam L))).ker ≃+ P ⧸ (W ⊔ R) :=
  (QuotientAddGroup.quotientKerEquivOfSurjective _ (selPairK_surjective B lam L hB)).symm.trans
    (QuotientAddGroup.quotientAddEquivOfEq (by
      rw [ker_selPairK, annPair_inf B hB, hR, hW, sup_comm]))

lemma selDualEquiv_symm_mk (hB : Function.Surjective B) (W R : AddSubgroup P)
    (hR : annPair B lam.range = R) (hW : W = annPair B L) (x : P) :
    ((selDualEquiv B lam L hB W R hR hW).symm (QuotientAddGroup.mk x)).1 =
      selPair B lam L x := rfl

end Annihilator

/-! ## Morphisms of systems: kernels -/

namespace FinSys

variable {S T' : FinSys}

/-- The system of kernels `n ↦ ker φ_n` of a morphism of systems. -/
def kerSys (φ : Hom S T') : FinSys where
  X n := (φ.f n).ker
  t n := ((S.t n).comp (φ.f (n + 1)).ker.subtype).codRestrict _ fun x => by
    rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, ← φ.comm, AddSubgroup.coe_subtype,
      AddMonoidHom.mem_ker.mp x.2, map_zero]
  k := S.k
  hk n x := Subtype.ext (S.hk n x.1)
  fin n := by
    have := S.fin n
    exact Subtype.finite

/-- The inclusion of the kernel system. -/
def kerIncl (φ : Hom S T') : Hom (kerSys φ) S where
  f n := (φ.f n).ker.subtype
  comm _ _ := rfl

lemma kerIncl_lim_injective (φ : Hom S T') : Function.Injective (kerIncl φ).lim :=
  Hom.injective _ fun _ => Subtype.val_injective

/-- `ker (lim φ) = lim (ker φ_n)` (as the range of the injective `lim (kerIncl φ)`). -/
lemma ker_lim_eq (φ : Hom S T') : LinearMap.ker φ.lim = LinearMap.range (kerIncl φ).lim :=
  Hom.exact (kerIncl φ) φ fun _ => (AddSubgroup.range_subtype _).symm

end FinSys

/-! ## The native pairings in degree one -/

namespace GSData

variable (D : GSData)

section Generic

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [HasExt.{0} (DiscMod H)]
  (φ : H →ₜ* D.G) (inv : Ext.{0} (trivialZDisc H) ((pullbackDisc φ).obj D.μ) 2 →+ Λ₂)

omit [HasExt.{0} (DiscMod H)] in
/-- `φ^* A^D ≅ Hom(φ^* A, φ^* μ)` (the identity on `Hom(A, μ)`, `ihomPullbackIso`), with its
source written through `dualTwo`. -/
def dualPullbackIso (A : DiscMod D.G) (hA : Finite A.obj.V) :
    haveI := hA
    (pullbackDisc φ).obj (dualTwo A hA D.μ) ≅
      ihomObj ((pullbackDisc φ).obj A) ((pullbackDisc φ).obj D.μ) :=
  haveI := hA
  ihomPullbackIso φ A D.μ

/-- **The degree-one pairing along `φ : H → G`**:
`H¹(H, φ^* A) × H¹(H, φ^* A^D) → Λ₂`, `(x, y) ↦ inv(pair₁₁(x, y'))`, `y'` the transport of `y`
along `φ^* Hom(A, μ) ≅ Hom(φ^* A, φ^* μ)` (as in `weilCupLoc`). -/
def pairGen (A : DiscMod D.G) (hA : Finite A.obj.V) :
    Ext.{0} (trivialZDisc H) ((pullbackDisc φ).obj A) 1 →+
      Ext.{0} (trivialZDisc H) ((pullbackDisc φ).obj (dualTwo A hA D.μ)) 1 →+ Λ₂ :=
  haveI := hA
  AddMonoidHom.mk'
    (fun x => AddMonoidHom.mk'
      (fun y => inv (pair₁₁ ((pullbackDisc φ).obj D.μ) x
        (extMap (trivialZDisc H) 1 (D.dualPullbackIso φ A hA).hom y)))
      (fun y y' => by rw [map_add, pair₁₁_add_right, map_add]))
    (fun x x' => AddMonoidHom.ext fun y => by
      rw [AddMonoidHom.add_apply, AddMonoidHom.mk'_apply, AddMonoidHom.mk'_apply,
        AddMonoidHom.mk'_apply, pair₁₁_add_left, map_add])

lemma pairGen_apply (A : DiscMod D.G) (hA : Finite A.obj.V) [Module.Finite ℤ A.obj.V]
    (x : Ext.{0} (trivialZDisc H) ((pullbackDisc φ).obj A) 1)
    (y : Ext.{0} (trivialZDisc H) ((pullbackDisc φ).obj (dualTwo A hA D.μ)) 1) :
    D.pairGen φ inv A hA x y = inv (pair₁₁ ((pullbackDisc φ).obj D.μ) x
      (extMap (trivialZDisc H) 1 (D.dualPullbackIso φ A hA).hom y)) := rfl

omit [HasExt.{0} (DiscMod H)] in
/-- The transports along `ihomPullbackIso` intertwine `(φ^* u)^D` and `φ^*(u^D)`. -/
lemma dualPullbackIso_dualModMap {A A' : DiscMod D.G} (hA : Finite A.obj.V)
    (hA' : Finite A'.obj.V) [Module.Finite ℤ A.obj.V] [Module.Finite ℤ A'.obj.V] (u : A' ⟶ A) :
    (D.dualPullbackIso φ A hA).hom ≫
        ihomPre (μ := (pullbackDisc φ).obj D.μ) ((pullbackDisc φ).map u) =
      (pullbackDisc φ).map (D.dualModMap hA hA' u) ≫ (D.dualPullbackIso φ A' hA').hom :=
  DiscMod.hom_ext fun _ => ihom_ext fun _ => rfl

/-- **Naturality of the degree-one pairing**: for `u : A' ⟶ A`,
`⟪u_* x, y⟫_A = ⟪x, (u^D)_* y⟫_{A'}` (from `pair₁₁_extMap`). -/
theorem pairGen_natural {A A' : DiscMod D.G} (hA : Finite A.obj.V) (hA' : Finite A'.obj.V)
    (u : A' ⟶ A) (x : Ext.{0} (trivialZDisc H) ((pullbackDisc φ).obj A') 1)
    (y : Ext.{0} (trivialZDisc H) ((pullbackDisc φ).obj (dualTwo A hA D.μ)) 1) :
    D.pairGen φ inv A hA (extMap (trivialZDisc H) 1 ((pullbackDisc φ).map u) x) y =
      D.pairGen φ inv A' hA' x
        (extMap (trivialZDisc H) 1 ((pullbackDisc φ).map (D.dualModMap hA hA' u)) y) := by
  have := hA
  have := hA'
  rw [pairGen_apply, pairGen_apply, pair₁₁_extMap,
    extMap_square y (D.dualPullbackIso_dualModMap φ hA hA' u)]

end Generic

/-- **The local pairing in degree one** at a finite place `v`:
`H¹(G_v, A) × H¹(G_v, A^D) → Λ₂`, `(x, y) ↦ inv_v(pair₁₁(x, y'))`. -/
def pairLoc (A : DiscMod D.G) (hA : Finite A.obj.V) (v : D.ι) :
    D.Hv v 1 A →+ D.Hv v 1 (dualTwo A hA D.μ) →+ Λ₂ :=
  D.pairGen (D.φv v) (D.invv v) A hA

/-- **The real pairing in degree one** `H¹(G_ℝ, A) × H¹(G_ℝ, A^D) → Λ₂`,
`(x, y) ↦ inv_ℝ(pair₁₁(x, y'))`. -/
def pairR (A : DiscMod D.G) (hA : Finite A.obj.V) :
    D.HR 1 A →+ D.HR 1 (dualTwo A hA D.μ) →+ Λ₂ :=
  D.pairGen D.φR D.invR A hA

/-- **The sum of the local pairings** `⟪x, y⟫ = Σ_v pairLoc(x_v, y_v) + pairR(x_ℝ, y_ℝ)` on
`P¹(A) × P¹(A^D)`. -/
def plocPair (A : DiscMod D.G) (hA : Finite A.obj.V) :
    D.Ploc 1 A →+ D.Ploc 1 (dualTwo A hA D.μ) →+ Λ₂ :=
  AddMonoidHom.mk'
    (fun x => AddMonoidHom.mk'
      (fun y => (∑ v, D.pairLoc A hA v (x.1 v) (y.1 v)) + D.pairR A hA x.2 y.2)
      (fun y y' => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, Finset.sum_add_distrib]
        abel))
    (fun x x' => AddMonoidHom.ext fun y => by
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, Prod.fst_add, Prod.snd_add,
        Pi.add_apply, map_add, Finset.sum_add_distrib]
      abel)

lemma plocPair_apply (A : DiscMod D.G) (hA : Finite A.obj.V) (x : D.Ploc 1 A)
    (y : D.Ploc 1 (dualTwo A hA D.μ)) :
    D.plocPair A hA x y = (∑ v, D.pairLoc A hA v (x.1 v) (y.1 v)) + D.pairR A hA x.2 y.2 := rfl

/-- **Native `γ¹ : P¹(A) → H¹(G, A^D)^∨`**, `x ↦ (y ↦ Σ_v pairLoc(x_v, res_v y) +
pairR(x_ℝ, res_ℝ y))`. -/
def gamma1 (A : DiscMod D.G) (hA : Finite A.obj.V) :
    D.Ploc 1 A →+ dual (D.H 1 (dualTwo A hA D.μ)) :=
  (dualMap (D.loc 1 (dualTwo A hA D.μ))).comp (D.plocPair A hA)

lemma gamma1_apply (A : DiscMod D.G) (hA : Finite A.obj.V) (x : D.Ploc 1 A)
    (y : D.H 1 (dualTwo A hA D.μ)) :
    D.gamma1 A hA x y = D.plocPair A hA x (D.loc 1 (dualTwo A hA D.μ) y) := rfl

lemma gamma1_apply' (A : DiscMod D.G) (hA : Finite A.obj.V) (x : D.Ploc 1 A)
    (y : D.H 1 (dualTwo A hA D.μ)) :
    D.gamma1 A hA x y = (∑ v, D.pairLoc A hA v (x.1 v) (resExt (D.φv v) _ 1 y)) +
      D.pairR A hA x.2 (resExt D.φR _ 1 y) := rfl

variable {D}

/-- Naturality of the local pairing: `pairLoc(u_* x, y) = pairLoc(x, (u^D)_* y)`. -/
theorem pairLoc_natural {A A' : DiscMod D.G} (hA : Finite A.obj.V) (hA' : Finite A'.obj.V)
    (u : A' ⟶ A) (v : D.ι) (x : D.Hv v 1 A') (y : D.Hv v 1 (dualTwo A hA D.μ)) :
    D.pairLoc A hA v (extMap (trivialZDisc (D.Gv v)) 1 ((pullbackDisc (D.φv v)).map u) x) y =
      D.pairLoc A' hA' v x
        (extMap (trivialZDisc (D.Gv v)) 1 ((pullbackDisc (D.φv v)).map (D.dualModMap hA hA' u)) y) :=
  D.pairGen_natural (D.φv v) (D.invv v) hA hA' u x y

/-- Naturality of the real pairing. -/
theorem pairR_natural {A A' : DiscMod D.G} (hA : Finite A.obj.V) (hA' : Finite A'.obj.V)
    (u : A' ⟶ A) (x : D.HR 1 A') (y : D.HR 1 (dualTwo A hA D.μ)) :
    D.pairR A hA (extMap (trivialZDisc D.GR) 1 ((pullbackDisc D.φR).map u) x) y =
      D.pairR A' hA' x
        (extMap (trivialZDisc D.GR) 1 ((pullbackDisc D.φR).map (D.dualModMap hA hA' u)) y) :=
  D.pairGen_natural D.φR D.invR hA hA' u x y

/-- **Naturality of `⟪·,·⟫`**: `⟪u_* x, y⟫_A = ⟪x, (u^D)_* y⟫_{A'}` on `P¹`. -/
theorem plocPair_natural {A A' : DiscMod D.G} (hA : Finite A.obj.V) (hA' : Finite A'.obj.V)
    (u : A' ⟶ A) (x : D.Ploc 1 A') (y : D.Ploc 1 (dualTwo A hA D.μ)) :
    D.plocPair A hA (D.plocMap 1 u x) y =
      D.plocPair A' hA' x (D.plocMap 1 (D.dualModMap hA hA' u) y) := by
  rw [plocPair_apply, plocPair_apply]
  congr 1
  · exact Finset.sum_congr rfl fun v _ => pairLoc_natural hA hA' u v (x.1 v) (y.1 v)
  · exact pairR_natural hA hA' u x.2 y.2

/-- **Naturality of `γ¹`**: `γ¹_A(u_* x) = γ¹_{A'}(x) ∘ (u^D)_*` (from `plocPair_natural` and
the naturality of localization `loc_extMap`). -/
theorem gamma1_natural {A A' : DiscMod D.G} (hA : Finite A.obj.V) (hA' : Finite A'.obj.V)
    (u : A' ⟶ A) (x : D.Ploc 1 A') :
    D.gamma1 A hA (D.plocMap 1 u x) =
      (D.gamma1 A' hA' x).comp (extMap (trivialZDisc D.G) 1 (D.dualModMap hA hA' u)) := by
  ext y
  rw [AddMonoidHom.comp_apply, gamma1_apply, gamma1_apply, plocPair_natural hA hA',
    D.loc_extMap]

variable (D)

/-! ### Literature statements in degree one -/

/-- **Milne, ADT I Thm 4.10(b), `r = 1`**: for a finite `G_S`-module `A` of `2`-power order,
`Im β¹(A) = Ker γ¹`. Milne's text (the same statement as for `PoitouTate410b`):
"(b) The map β⁰_S(K, M) is injective and γ²_S(K, M^D) is surjective; for r = 0, 1, 2,
Im(β^r_S(K, M)) = Ker(γ^r_S(K, M^D))". Here `γ¹ = gamma1` is Milne's `γ¹(M^D)`: the local
duality isomorphisms `P¹(M) ≅ P¹(M^D)^∨` followed by the dual of `β¹(M^D)`; the local pairings
are the cup products followed by `inv_v` (our order of the factors differs from the printed one by
the sign of graded commutativity, which does not change the kernel). Only `r = 1` is recorded. -/
def PoitouTate410b_one : Prop :=
  ∀ (A : DiscMod D.G) (hA : IsFinTwo A), ∀ x : D.Ploc 1 A,
    D.gamma1 A hA.1 x = 0 ↔ x ∈ (D.loc 1 A).range

/-- **Local duality in degree one** at the finite place `v`: NSW, *Cohomology of Number Fields*,
2nd ed., (7.2.6) Theorem, p. 380: "Let k be a p-adic local field. Let A be a finite G_k-module
and set A′ = Hom(A, μ). Then the cup-product H^i(k, A′) × H^{2−i}(k, A) —∪→ H²(k, μ) ≅ ℚ/ℤ
induces for 0 ≤ i ≤ 2 an isomorphism of finite abelian groups H^i(k, A′) ⥲ H^{2−i}(k, A)^*. …"
Used at `i = 1`, for `A` and for `A′` (with `A″ = A`): both maps
`H¹(G_v, A) → H¹(G_v, A^D)^∨` and `H¹(G_v, A^D) → H¹(G_v, A)^∨` induced by `pairLoc` are
bijective. Identifications of ours: the order of the cup-product factors (a sign), `A″ = A`, and
`ℚ/ℤ`-duals of `2`-primary groups are `Λ₂ = ℚ₂/ℤ₂`-duals (through `inv_v`). -/
def LocalDualityH1 (v : D.ι) : Prop :=
  ∀ (A : DiscMod D.G) (hA : IsFinTwo A),
    Function.Bijective (D.pairLoc A hA.1 v) ∧ Function.Bijective (D.pairLoc A hA.1 v).flip

/-- **Local duality in degree one at the real place.** NSW, *Cohomology of Number Fields*,
2nd ed. (v2.3), (7.2.17), p. 390: "Let G = G(ℂ|ℝ). Let A be a finitely generated G-module and
set A′ = Hom(A, ℂ^×). Then H²(G, ℂ^×) ≅ ½ℤ/ℤ, and the cup-product
Ĥ^i(G, A′) × Ĥ^{2−i}(G, A) —∪→ H²(G, ℂ^×) induces for all i ∈ ℤ an isomorphism
Ĥ^i(G, A′) ⥲ Ĥ^{2−i}(G, A)^*." Equivalently Milne, *Arithmetic Duality Theorems*, 2nd ed.,
I Theorem 2.13(a), p. 35: "Let G = Gal(ℂ/ℝ). For any finitely generated G-module M with dual
M^D = Hom(M, ℂ^×), cup-product defines a nondegenerate pairing
H^r_T(G, M^D) × H^{2−r}_T(G, M) → H²(G, ℂ^×) ≃ ½ℤ/ℤ of finite groups for all r."
Used at `i = r = 1`, where Tate cohomology is ordinary `H¹` (our identification, as are the
order of the factors, `A″ = A`, and `ℚ/ℤ`-duals of `2`-primary groups being `Λ₂`-duals):
both maps induced by `pairR` are bijective. -/
def LocalDualityH1R : Prop :=
  ∀ (A : DiscMod D.G) (hA : IsFinTwo A),
    Function.Bijective (D.pairR A hA.1) ∧ Function.Bijective (D.pairR A hA.1).flip

variable {D}

/-- **`P¹(A) → P¹(A^D)^∨` is onto** (from local duality at every place: a character of the
product is the sum of its restrictions to the factors). -/
theorem plocPair_surjective (hLD : ∀ v, D.LocalDualityH1 v) (hLDR : D.LocalDualityH1R)
    (A : DiscMod D.G) (hA : IsFinTwo A) : Function.Surjective (D.plocPair A hA.1) := by
  classical
  intro χ
  let iL := AddMonoidHom.inl (∀ v, D.Hv v 1 (dualTwo A hA.1 D.μ)) (D.HR 1 (dualTwo A hA.1 D.μ))
  let iR := AddMonoidHom.inr (∀ v, D.Hv v 1 (dualTwo A hA.1 D.μ)) (D.HR 1 (dualTwo A hA.1 D.μ))
  choose xv hxv using fun v =>
    (hLD v A hA).1.2 (χ.comp (iL.comp
      (AddMonoidHom.single (fun v => D.Hv v 1 (dualTwo A hA.1 D.μ)) v)))
  obtain ⟨xR, hxR⟩ := (hLDR A hA).1.2 (χ.comp iR)
  refine ⟨(xv, xR), AddMonoidHom.ext fun y => ?_⟩
  have hy : y = (∑ v, iL (Pi.single v (y.1 v))) + iR y.2 := by
    refine Prod.ext ?_ ?_
    · simp [iL, iR, Prod.fst_sum, Finset.univ_sum_single]
    · simp [iL, iR, Prod.snd_sum]
  rw [plocPair_apply]
  conv_rhs => rw [hy]
  rw [map_add, map_sum]
  congr 1
  · exact Finset.sum_congr rfl fun v _ => DFunLike.congr_fun (hxv v) (y.1 v)
  · exact DFunLike.congr_fun hxR y.2

/-- **The annihilator of product local conditions is the product of the local annihilators**:
for `L = ∏_v L_v × L_ℝ ⊆ P¹(A^D)`, `ann L = ∏_v ann_v(L_v) × ann_ℝ(L_ℝ)` (test against elements
supported at one place). For the Kummer conditions `L_v = w(K_v)` (`kummerConds`), the local
annihilator `ann_v(w(K_v)) = {x | ∀ y ∈ K_v, ⟪x, w y⟫_v = 0}` (`mem_annPair_map`) is the set
appearing in `KummerSelfAnnihilating`. -/
theorem annPair_prod (A : DiscMod D.G) (hA : Finite A.obj.V)
    (Lv : ∀ v, AddSubgroup (D.Hv v 1 (dualTwo A hA D.μ)))
    (LR : AddSubgroup (D.HR 1 (dualTwo A hA D.μ))) :
    annPair (D.plocPair A hA) ((AddSubgroup.pi Set.univ Lv).prod LR) =
      (AddSubgroup.pi Set.univ fun v => annPair (D.pairLoc A hA v) (Lv v)).prod
        (annPair (D.pairR A hA) LR) := by
  classical
  ext x
  rw [AddSubgroup.mem_prod, mem_annPair]
  constructor
  · intro hx
    refine ⟨fun v _ y hy => ?_, fun y hy => ?_⟩
    · have hmem : ((Pi.single v y, 0) : D.Ploc 1 (dualTwo A hA D.μ)) ∈
          (AddSubgroup.pi Set.univ Lv).prod LR := by
        refine AddSubgroup.mem_prod.mpr ⟨fun w _ => ?_, zero_mem _⟩
        change (Pi.single v y : ∀ v, D.Hv v 1 (dualTwo A hA D.μ)) w ∈ Lv w
        by_cases hw : w = v
        · subst hw
          rw [Pi.single_eq_same]
          exact hy
        · rw [Pi.single_eq_of_ne hw]
          exact zero_mem _
      have h := hx _ hmem
      simp only [plocPair_apply, map_zero, add_zero] at h
      rw [Finset.sum_eq_single v (fun w _ hw => by rw [Pi.single_eq_of_ne hw, map_zero])
        (fun h => absurd (Finset.mem_univ v) h), Pi.single_eq_same] at h
      exact h
    · have h := hx (0, y) (AddSubgroup.mem_prod.mpr ⟨zero_mem _, hy⟩)
      simpa [plocPair_apply] using h
  · rintro ⟨hx1, hx2⟩ y hy
    obtain ⟨hy1, hy2⟩ := AddSubgroup.mem_prod.mp hy
    rw [plocPair_apply, hx2 _ hy2, add_zero]
    exact Finset.sum_eq_zero fun v _ => hx1 v (Set.mem_univ v) _ (hy1 v (Set.mem_univ v))

/-- **`ann(β¹ H¹(A^D)) = Im β¹(A)`** (Poitou–Tate in degree one). -/
theorem annPair_range_loc (hPT : D.PoitouTate410b_one) (A : DiscMod D.G) (hA : IsFinTwo A) :
    annPair (D.plocPair A hA.1) (D.loc 1 (dualTwo A hA.1 D.μ)).range = (D.loc 1 A).range := by
  ext x
  rw [← hPT A hA x, mem_annPair]
  constructor
  · intro hx
    ext y
    exact hx _ ⟨y, rfl⟩
  · rintro hx _ ⟨y, rfl⟩
    exact DFunLike.congr_fun hx y

end GSData

/-! ## The finite-level identification along a tower -/

namespace GSTower

variable {D : GSData} (T : GSTower D)

/-- **Naturality of `γ¹` along the tower**: `γ¹_n(u_* x) = γ¹_{n+1}(x) ∘ (u^D)_*`. -/
theorem gamma1_tower (n : ℕ) (x : D.Ploc 1 (T.A (n + 1))) :
    D.gamma1 (T.A n) (T.hA n).1 (D.plocMap 1 (T.u n) x) =
      (D.gamma1 (T.A (n + 1)) (T.hA (n + 1)).1 x).comp (extMap (trivialZDisc D.G) 1 (T.uD n)) :=
  GSData.gamma1_natural (T.hA n).1 (T.hA (n + 1)).1 (T.u n) x

/-- **Naturality of the pairing along the tower**: `⟪u_* x, y⟫_n = ⟪x, (u^D)_* y⟫_{n+1}`. -/
theorem plocPair_tower (n : ℕ) (x : D.Ploc 1 (T.A (n + 1))) (y : D.Ploc 1 (T.AD n)) :
    D.plocPair (T.A n) (T.hA n).1 (D.plocMap 1 (T.u n) x) y =
      D.plocPair (T.A (n + 1)) (T.hA (n + 1)).1 x (D.plocMap 1 (T.uD n) y) :=
  GSData.plocPair_natural (T.hA n).1 (T.hA (n + 1)).1 (T.u n) x y

variable {T} (LC : T.LocalConds) (W : ∀ n, AddSubgroup (D.Ploc 1 (T.A n)))
  (hann : ∀ n, W n = annPair (D.plocPair (T.A n) (T.hA n).1) (LC.L n))

include hann in
/-- The transitions preserve the annihilators: `u_*(W_{n+1}) ⊆ W_n` (from `plocPair_tower` and
`(u^D)_*(L_n) ⊆ L_{n+1}`). -/
theorem W_compat (n : ℕ) (x : D.Ploc 1 (T.A (n + 1))) (hx : x ∈ W (n + 1)) :
    D.plocMap 1 (T.u n) x ∈ W n := by
  rw [hann] at hx ⊢
  intro y hy
  rw [T.plocPair_tower]
  exact hx _ (LC.compat n y hy)

variable (h1 : D.FiniteCohGS) (μfin : ∀ k : ℕ, Finite {x : D.μ.obj.V // (2 ^ k : ℕ) • x = 0})
  (hPT : D.PoitouTate410b_one) (hLD : ∀ v, D.LocalDualityH1 v) (hLDR : D.LocalDualityH1R)

/-- **The finite-level identification of `X₁`**:
`ker σ_n = (Sel_n/Ш¹_n)^∨ ≅ P¹(A_n) / (W_n + Im β¹(A_n))`, where `W_n` is the annihilator of the
local conditions `L_n`. The map `P¹(A_n) → Sel_n^∨`, `x ↦ (s ↦ ⟪x, β¹ s⟫)`, is onto
`ker σ_n` (a character of `Sel_n/Ш¹_n ≅ β¹(Sel_n)` extends to `P¹(A_n^D)` and is represented by
local duality), with kernel `ann(β¹ H¹(A^D) ∩ L_n) = ann β¹H¹(A^D) + ann L_n = Im β¹(A_n) + W_n`
(Poitou–Tate in degree one). -/
def x1Equiv (n : ℕ) :
    ((T.σ h1 μfin LC).f n).ker ≃+ D.Ploc 1 (T.A n) ⧸ (W n ⊔ (D.loc 1 (T.A n)).range) :=
  selDualEquiv (D.plocPair (T.A n) (T.hA n).1) (D.loc 1 (T.AD n)) (LC.L n)
    (GSData.plocPair_surjective hLD hLDR (T.A n) (T.hA n)) (W n) (D.loc 1 (T.A n)).range
    (GSData.annPair_range_loc hPT (T.A n) (T.hA n)) (hann n)

/-- The inverse of `x1Equiv` on the class of `x`: `s ↦ ⟪x, β¹ s⟫` (`selPair_apply`). -/
theorem x1Equiv_symm_mk (n : ℕ) (x : D.Ploc 1 (T.A n)) :
    ((x1Equiv LC W hann h1 μfin hPT hLD hLDR n).symm (QuotientAddGroup.mk x)).1 =
      selPair (D.plocPair (T.A n) (T.hA n).1) (D.loc 1 (T.AD n)) (LC.L n) x := rfl

include hann in
lemma quot_le (n : ℕ) : W (n + 1) ⊔ (D.loc 1 (T.A (n + 1))).range ≤
    (W n ⊔ (D.loc 1 (T.A n)).range).comap (D.plocMap 1 (T.u n)) := by
  refine sup_le (fun x hx => ?_) ?_
  · exact AddSubgroup.mem_sup_left (W_compat LC W hann n x hx)
  · rintro _ ⟨z, rfl⟩
    refine AddSubgroup.mem_sup_right ⟨extMap (trivialZDisc D.G) 1 (T.u n) z, ?_⟩
    exact D.loc_extMap 1 (T.u n) z

/-- The transition `P¹(A_{n+1})/(W_{n+1} + Im β¹) → P¹(A_n)/(W_n + Im β¹)` induced by `u_n`. -/
def quotMap (n : ℕ) :
    D.Ploc 1 (T.A (n + 1)) ⧸ (W (n + 1) ⊔ (D.loc 1 (T.A (n + 1))).range) →+
      D.Ploc 1 (T.A n) ⧸ (W n ⊔ (D.loc 1 (T.A n)).range) :=
  QuotientAddGroup.map _ _ (D.plocMap 1 (T.u n)) (quot_le LC W hann n)

lemma quotMap_mk (n : ℕ) (x : D.Ploc 1 (T.A (n + 1))) :
    quotMap LC W hann n (x : D.Ploc 1 (T.A (n + 1)) ⧸ (W (n + 1) ⊔ (D.loc 1 (T.A (n + 1))).range)) =
      ((D.plocMap 1 (T.u n) x : D.Ploc 1 (T.A n)) :
        D.Ploc 1 (T.A n) ⧸ (W n ⊔ (D.loc 1 (T.A n)).range)) := rfl

/-- The transition on `ker σ`: the dual of `Sel_n → Sel_{n+1}`, restricted to the kernels. -/
abbrev kerMap (n : ℕ) : ((T.σ h1 μfin LC).f (n + 1)).ker →+ ((T.σ h1 μfin LC).f n).ker :=
  (FinSys.kerSys (T.σ h1 μfin LC)).t n

/-- **Compatibility with the transitions** (inverse form):
`x1Equiv_n⁻¹ (u_* q) = (Sel_n → Sel_{n+1})^∨ (x1Equiv_{n+1}⁻¹ q)`. On a class `x` both sides are
`s ↦ ⟪u_* x, β¹ s⟫_n = ⟪x, β¹((u^D)_* s)⟫_{n+1}` (naturality of the pairing and of `β¹`). -/
theorem x1Equiv_symm_compat (n : ℕ)
    (q : D.Ploc 1 (T.A (n + 1)) ⧸ (W (n + 1) ⊔ (D.loc 1 (T.A (n + 1))).range)) :
    (x1Equiv LC W hann h1 μfin hPT hLD hLDR n).symm (quotMap LC W hann n q) =
      kerMap LC h1 μfin n ((x1Equiv LC W hann h1 μfin hPT hLD hLDR (n + 1)).symm q) := by
  induction q using QuotientAddGroup.induction_on with
  | H x =>
    refine Subtype.ext (AddMonoidHom.ext fun s => ?_)
    rw [quotMap_mk]
    change D.plocPair (T.A n) (T.hA n).1 (D.plocMap 1 (T.u n) x) (D.loc 1 (T.AD n) s) =
      D.plocPair (T.A (n + 1)) (T.hA (n + 1)).1 x
        (D.loc 1 (T.AD (n + 1)) (extMap (trivialZDisc D.G) 1 (T.uD n) s))
    rw [T.plocPair_tower, D.loc_extMap]

/-- **Compatibility with the transitions**: `x1Equiv_n ∘ (Sel_n → Sel_{n+1})^∨ =
(u_n)_* ∘ x1Equiv_{n+1}` on `ker σ_{n+1}`. -/
theorem x1Equiv_compat (n : ℕ) (φ : ((T.σ h1 μfin LC).f (n + 1)).ker) :
    x1Equiv LC W hann h1 μfin hPT hLD hLDR n (kerMap LC h1 μfin n φ) =
      quotMap LC W hann n (x1Equiv LC W hann h1 μfin hPT hLD hLDR (n + 1) φ) := by
  apply (x1Equiv LC W hann h1 μfin hPT hLD hLDR n).symm.injective
  rw [AddEquiv.symm_apply_apply, x1Equiv_symm_compat, AddEquiv.symm_apply_apply]

variable (h2 : D.FiniteCohLocal) (h3 : D.FiniteCohReal)

lemma ploc_kill (n : ℕ) (x : D.Ploc 1 (T.A n)) : (2 ^ T.k n : ℕ) • x = 0 :=
  Prod.ext (funext fun v => T.ext_kill (D.φv v) n 1 (x.1 v)) (T.ext_kill D.φR n 1 x.2)

/-- The system `n ↦ P¹(A_n) / (W_n + Im β¹(A_n))`. -/
def sysQW : FinSys where
  X n := D.Ploc 1 (T.A n) ⧸ (W n ⊔ (D.loc 1 (T.A n)).range)
  t n := quotMap LC W hann n
  k := T.k
  hk n q := by
    induction q using QuotientAddGroup.induction_on with
    | H x => rw [← QuotientAddGroup.mk_nsmul, ploc_kill, QuotientAddGroup.mk_zero]
  fin n := by
    have := fun v => h2 v _ (T.hA n) 1
    have := h3 _ (T.hA n) 1
    exact Finite.of_surjective (QuotientAddGroup.mk' _) (QuotientAddGroup.mk'_surjective _)

/-- **The identifications as a morphism of systems** `ker σ_• → P¹(A_•)/(W_• + Im β¹)`. -/
def x1Hom : FinSys.Hom (FinSys.kerSys (T.σ h1 μfin LC)) (sysQW LC W hann h2 h3) where
  f n := (x1Equiv LC W hann h1 μfin hPT hLD hLDR n).toAddMonoidHom
  comm n φ := (x1Equiv_compat LC W hann h1 μfin hPT hLD hLDR n φ).symm

/-- **The identification on the limits**: `lim_n ker σ_n ≅ lim_n P¹(A_n)/(W_n + Im β¹(A_n))`
(levelwise bijective morphism of systems of finite groups). -/
def x1LimEquiv :
    (FinSys.kerSys (T.σ h1 μfin LC)).L ≃ₗ[ℤ_[2]] (sysQW LC W hann h2 h3).L :=
  LinearEquiv.ofBijective (x1Hom LC W hann h1 μfin hPT hLD hLDR h2 h3).lim
    ⟨FinSys.Hom.injective _ fun n => (x1Equiv LC W hann h1 μfin hPT hLD hLDR n).injective,
      FinSys.Hom.surjective _ fun n => (x1Equiv LC W hann h1 μfin hPT hLD hLDR n).surjective⟩

/-- **`ker (lim σ) ≅ lim_n P¹(A_n)/(W_n + Im β¹(A_n))`**: `ker (lim σ)` is the limit of the
kernels (`FinSys.ker_lim_eq`), then `x1LimEquiv`. -/
def kerσLimEquiv :
    LinearMap.ker (T.σ h1 μfin LC).lim ≃ₗ[ℤ_[2]] (sysQW LC W hann h2 h3).L :=
  (LinearEquiv.ofEq _ _ (FinSys.ker_lim_eq (T.σ h1 μfin LC))).trans
    ((LinearEquiv.ofInjective _ (FinSys.kerIncl_lim_injective (T.σ h1 μfin LC))).symm.trans
      (x1LimEquiv LC W hann h1 μfin hPT hLD hLDR h2 h3))

include LC in
/-- **`ker ψ = ker (lim σ)`** for `ψ = lim θ ∘ lim σ` (the map of `PTLevels.ψ`, `θ` injective). -/
theorem ker_θσ (e : ∀ n, D.Sha 2 (T.A n) ≃+ (D.Sha 1 (dualTwo (T.A n) (T.hA n).1 D.μ) →+ Λ₂))
    (he : D.ShaPairingNatural T.A T.hA T.u e) :
    LinearMap.ker ((T.θ h1 μfin e he).lim ∘ₗ (T.σ h1 μfin LC).lim) =
      LinearMap.ker (T.σ h1 μfin LC).lim :=
  LinearMap.ker_comp_of_ker_eq_bot _
    (LinearMap.ker_eq_bot.mpr (FinSys.Hom.injective _ (T.θ_inj h1 μfin e he)))

end GSTower

end ZInQ.Contrib.GaloisPT
