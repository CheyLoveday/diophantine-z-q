import ZInQKernel.Contrib.OneProof.TopDegreeCoinvariants
import ZInQKernel.Contrib.OneProof.TopDegreeDescentLimit
import ZInQKernel.Contrib.OneProof.DiscreteModuleTensorHom

/-! # Top-degree local Iwasawa descent at `p = 2`: limit and finiteness

**(d) Limit.** Let `Γ n` be finite discrete groups with continuous `q n : G →* Γ n`
(`Γ n = G / U_n`), `A n` finite discrete `G`-modules of `2`-power order, transition maps
`τ n : A_{n+1} ⊗ ℤ[Γ_{n+1}] → A_n ⊗ ℤ[Γ_n]` and `a n : A_{n+1} → A_n` compatible with the
augmentations (`DescentSystem`). Write `X_n = H²(G, A_n ⊗ ℤ[Γ_n])` and `Y_n = H²(G, A_n)`.
Under `TopDegreeVanishing G` and finiteness of the `X_n`, **`descentEquiv`**:
`(lim_n X_n) ⧸ (closed augmentation submodule) ≃+ lim_n H²(G, A_n)`, where the closed
augmentation submodule `levelSub (augSub …)` consists of the compatible families whose
`n`-th term lies in `I_{Γ_n} X_n` for every `n` (the closure, in the inverse-limit
topology, of the augmentation ideal of `lim ℤ/2ⁿ[Γ_n]` times `lim X_n`).

**(e) Finiteness.** Literature hypotheses, each stated once:
* `LocalTateDualityOrder G μ` (NSW (7.2.6), `i = 0`, dualized, in the consumed form of an
  equality of orders),
* `WeilPairing A μ` (Silverman AEC III Prop. 8.1, to be read; stated minimally as an
  equivariant perfect pairing `A × A → μ`), with `weilPairing_of_twist` for a quadratic twist,
* `MilneLattice EF` (Milne ADT I Lemma 3.3),
and an injection `H⁰(G, A_n) ↪ E(F)_tors` as input. Then (`h2_card_le`)
`|H²(G, A_n)| ≤ |E(F)_tors|` uniformly in `n`, and (`descent_quotient_finite`) the
quotient in (d) is finite of order `≤ |E(F)_tors|`.
-/

universe w w' u v

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.ProcyclicCohomology
  ZInQ.Contrib.DiscreteTensor

noncomputable section

namespace ZInQ.Contrib.TopDegreeDescent

section Limit

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- An inverse system of levels: groups `Γ n = G/U_n`, modules `A n`, and transition maps
of `A_n ⊗ ℤ[Γ_n]` and of `A_n` compatible with the augmentations. -/
structure DescentSystem (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] where
  /-- the finite quotients -/
  Γ : ℕ → Type u
  [group : ∀ n, Group (Γ n)]
  [top : ∀ n, TopologicalSpace (Γ n)]
  [disc : ∀ n, DiscreteTopology (Γ n)]
  [fin : ∀ n, Fintype (Γ n)]
  /-- the projections -/
  q : ∀ n, G →* Γ n
  hq : ∀ n, Continuous (q n)
  /-- the coefficient modules -/
  A : ℕ → DiscMod G
  hA : ∀ n, IsFinTwo (A n)
  /-- transition on `A ⊗ ℤ[Γ]` (e.g. corestriction) -/
  τ : ∀ n, (coindT (q (n + 1)) (hq (n + 1))).obj (A (n + 1)) ⟶ (coindT (q n) (hq n)).obj (A n)
  /-- transition on `A` -/
  a : ∀ n, A (n + 1) ⟶ A n
  comm : ∀ n, τ n ≫ augm (q n) (hq n) (A n) = augm (q (n + 1)) (hq (n + 1)) (A (n + 1)) ≫ a n

attribute [instance] DescentSystem.group DescentSystem.top DescentSystem.disc DescentSystem.fin

variable (D : DescentSystem G) [HasExt.{w'} (DiscMod G)]

/-- `X_n = H²(G, A_n ⊗ ℤ[Γ_n])`. -/
abbrev DescentSystem.X (n : ℕ) : Type w' :=
  Ext.{w'} (trivialZDisc G) ((coindT (D.q n) (D.hq n)).obj (D.A n)) 2

/-- `Y_n = H²(G, A_n)`. -/
abbrev DescentSystem.Y (n : ℕ) : Type w' := Ext.{w'} (trivialZDisc G) (D.A n) 2

/-- Transitions of `X`. -/
def DescentSystem.tX (n : ℕ) : D.X (n + 1) →+ D.X n := extMap _ 2 (D.τ n)

/-- Transitions of `Y`. -/
def DescentSystem.tY (n : ℕ) : D.Y (n + 1) →+ D.Y n := extMap _ 2 (D.a n)

/-- `H²(augm)` at level `n`. -/
def DescentSystem.s (n : ℕ) : D.X n →+ D.Y n := extMap _ 2 (augm (D.q n) (D.hq n) (D.A n))

lemma DescentSystem.s_comm (n : ℕ) (x : D.X (n + 1)) :
    D.tY n (D.s (n + 1) x) = D.s n (D.tX n x) := by
  simp only [DescentSystem.tY, DescentSystem.s, DescentSystem.tX]
  rw [← extMap_comp, ← extMap_comp, D.comm]

/-- The closed augmentation submodule of `lim X_n`. -/
def DescentSystem.augClosed : AddSubgroup (invLim D.X D.tX) :=
  levelSub (t := D.tX) (fun n => augSub (D.q n) (D.hq n) (D.A n) 2)

variable (hTop : ∀ B : DiscMod G, IsFinTwo B → ∀ y : Ext.{w'} (trivialZDisc G) B 3, y = 0)
  (hfin : ∀ n, Finite (D.X n))

/-- **Descent (d)**: `(lim_n H²(G, A_n ⊗ ℤ[Γ_n])) ⧸ (closed augmentation) ≃+ lim_n H²(G, A_n)`. -/
def descentEquiv : invLim D.X D.tX ⧸ D.augClosed ≃+ invLim D.Y D.tY :=
  invLimQuotEquivOfLevel D.s D.s_comm
    (fun n => coinv_surjective (D.q n) (D.hq n) hTop (D.A n) (D.hA n)) hfin
    (fun n => augSub (D.q n) (D.hq n) (D.A n) 2)
    (fun n => (coinv_ker (D.q n) (D.hq n) hTop (D.A n) (D.hA n)).symm)

lemma descentEquiv_mk (x : invLim D.X D.tX) (n : ℕ) :
    ((descentEquiv D hTop hfin (QuotientAddGroup.mk x) : invLim D.Y D.tY) : ∀ n, D.Y n) n =
      D.s n ((x : ∀ n, D.X n) n) := rfl

end Limit

section Duality

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- `Hom(B, μ)` with the action `(g φ)(x) = g φ(g⁻¹ x)`, for finite `B`. -/
def dualTwo (B : DiscMod G) (hB : Finite B.obj.V) (μ : DiscMod G) : DiscMod G :=
  haveI := hB
  ihomObj B μ

variable [HasDerivedCategory.{w} AddCommGrpCat.{u}]

variable (G) in
/-- **Local Tate duality, consumed form.** NSW, *Cohomology of Number Fields*, 2nd ed.,
(7.2.6) Theorem, p. 380: "Let k be a p-adic local field. Let A be a finite G_k-module and set
A′ = Hom(A, μ). Then the cup-product H^i(k, A′) × H^{2−i}(k, A) —∪→ H²(k, μ) ≅ ℚ/ℤ induces for
0 ≤ i ≤ 2 an isomorphism of finite abelian groups H^i(k, A′) ⥲ H^{2−i}(k, A)^*. …"
Used with `i = 0`, dualized: `H²(k, B) ≅ H⁰(k, B′)^*`. A finite abelian group and its
Pontryagin dual have the same order, so the consumed form is: `H²(G, B)` is finite and
`|H²(G, B)| = |H⁰(G, Hom(B, μ))|` for finite `B` of `2`-power order. -/
def LocalTateDualityOrder (μ : DiscMod G) : Prop :=
  ∀ (B : DiscMod G) (hB : IsFinTwo B), Finite (groupCoh G 2 B) ∧
    Nat.card (groupCoh G 2 B) = Nat.card (groupCoh G 0 (dualTwo B hB.1 μ))

/-- **Weil pairing, consumed form**: a `G`-equivariant perfect pairing `e : A × A → μ`
(`x ↦ e(x, ·)` bijective onto `Hom(A, μ)`, and `e(g x, g y) = g e(x, y)`).

Literature hypothesis, locator: Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed.,
III §8, Prop. 8.1 — to be read. Cross-check only (unrefereed): Milne, *Abelian Varieties*,
v2.0, 2008, §13, p. 57: "For an elliptic curve A over a field k, and an integer m not
divisible by the characteristic of k, one has a canonical pairing
A(k^al)_m × A(k^al)_m → μ_m(k^al) … This pairing is nondegenerate, skew-symmetric, and
commutes with the action of Gal(k^al/k)." Only nondegeneracy (for finite groups: the map
to `Hom(A, μ)` is bijective) and Galois equivariance are used; alternation is not. -/
def WeilPairing (A μ : DiscMod G) : Prop :=
  ∃ e : A.obj.V →+ (A.obj.V →+ μ.obj.V), Function.Bijective e ∧
    ∀ (g : G) (x y : A.obj.V),
      e ((A.obj.ρ g).asHom.hom x) ((A.obj.ρ g).asHom.hom y) = (μ.obj.ρ g).asHom.hom (e x y)

omit [IsTopologicalGroup G] [HasDerivedCategory.{w} AddCommGrpCat.{u}] in
/-- **Quadratic twist**: if `A` has the underlying group of `E` with the action twisted by a
sign character `χ` (`φ (g • x) = χ(g) • g • φ x`), a Weil pairing on `E` gives one on `A`. -/
lemma weilPairing_of_twist {A E μ : DiscMod G} (φ : A.obj.V ≃+ E.obj.V) (χ : G → ℤˣ)
    (hφ : ∀ (g : G) (x : A.obj.V),
      φ ((A.obj.ρ g).asHom.hom x) = (χ g : ℤ) • (E.obj.ρ g).asHom.hom (φ x))
    (hE : WeilPairing E μ) : WeilPairing A μ := by
  obtain ⟨e, hbij, hequiv⟩ := hE
  let φh : A.obj.V →+ E.obj.V := φ.toAddMonoidHom
  let eA : A.obj.V →+ (A.obj.V →+ μ.obj.V) :=
    AddMonoidHom.mk' (fun x => (e (φ x)).comp φh) (fun x y => by
      ext z
      simp only [map_add, AddMonoidHom.add_apply, AddMonoidHom.comp_apply])
  have heA : ∀ x y, eA x y = e (φ x) (φ y) := fun _ _ => rfl
  refine ⟨eA, ⟨fun x x' h => ?_, fun ψ => ?_⟩, fun g x y => ?_⟩
  · apply φ.injective
    apply hbij.1
    ext z
    have := DFunLike.congr_fun h (φ.symm z)
    rw [heA, heA, AddEquiv.apply_symm_apply] at this
    exact this
  · obtain ⟨z, hz⟩ := hbij.2 (ψ.comp φ.symm.toAddMonoidHom)
    refine ⟨φ.symm z, ?_⟩
    ext y
    rw [heA, AddEquiv.apply_symm_apply, hz]
    change ψ (φ.symm (φ y)) = ψ y
    rw [AddEquiv.symm_apply_apply]
  · rw [heA, hφ, hφ, map_zsmul, map_zsmul, AddMonoidHom.smul_apply, smul_smul,
      ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul, hequiv, heA]

/-- A Weil pairing gives `Hom(A, μ) ≅ A` as discrete `G`-modules. -/
def weilIso {A μ : DiscMod G} (hA : Finite A.obj.V) (e : A.obj.V →+ (A.obj.V →+ μ.obj.V))
    (hbij : Function.Bijective e)
    (hequiv : ∀ (g : G) (x y : A.obj.V),
      e ((A.obj.ρ g).asHom.hom x) ((A.obj.ρ g).asHom.hom y) = (μ.obj.ρ g).asHom.hom (e x y)) :
    A ≅ dualTwo A hA μ := by
  haveI := hA
  let e' : A.obj.V →+ (A.obj.V →ₗ[ℤ] μ.obj.V) :=
    { toFun := fun x => (e x).toIntLinearMap
      map_zero' := by
        ext y
        simp only [map_zero, AddMonoidHom.zero_apply, AddMonoidHom.coe_toIntLinearMap,
          LinearMap.zero_apply]
      map_add' := fun x y => by
        ext z
        simp only [map_add, AddMonoidHom.add_apply, AddMonoidHom.coe_toIntLinearMap,
          LinearMap.add_apply] }
  have hbij' : Function.Bijective e' := by
    refine ⟨fun x y h => hbij.1 (AddMonoidHom.ext fun z => LinearMap.congr_fun h z), fun ψ => ?_⟩
    obtain ⟨x, hx⟩ := hbij.2 ψ.toAddMonoidHom
    exact ⟨x, LinearMap.ext fun z => DFunLike.congr_fun hx z⟩
  exact ObjectProperty.isoMk _ (Action.mkIso (M := A.obj) (N := (dualTwo A hA μ).obj)
    (AddEquiv.ofBijective e' hbij').toAddCommGrpIso (fun g => by
      ext x
      apply ihom_ext
      intro y
      change e ((A.obj.ρ g).asHom.hom x) y =
        (μ.obj.ρ g).asHom.hom (e x ((A.obj.ρ g⁻¹).asHom.hom y))
      rw [← hequiv g x, ← rho_mul_apply, mul_inv_cancel, rho_one_apply]))

omit [HasDerivedCategory.{w} AddCommGrpCat.{u}] in
/-- Cardinality is invariant under isomorphisms in `AddCommGrpCat`. -/
lemma natCard_eq_of_iso {X Y : AddCommGrpCat.{u}} (e : X ≅ Y) : Nat.card X = Nat.card Y :=
  Nat.card_congr e.addCommGroupIsoToAddEquiv.toEquiv

/-- **Finite local torsion, consumed form.** Milne, *Arithmetic Duality Theorems*, 2nd ed.,
I Lemma 3.3, p. 41: "In the situation of the theorem, A(K) contains an open subgroup of
finite index isomorphic to R^{dim(A)}; …". Here `EF` stands for `A(K)` (`K` a `p`-adic
field, `R` its ring of integers, a domain of characteristic zero). Since `R^{dim A}` is
torsion-free, `A(K)_tors` is finite (`addTorsion_finite_of_equiv_pi_ring`). -/
def MilneLattice (EF : Type v) [AddCommGroup EF] : Prop :=
  ∃ (H : AddSubgroup EF) (d : ℕ) (R : Type v) (_ : Ring R) (_ : IsDomain R) (_ : CharZero R),
    H.FiniteIndex ∧ Nonempty (H ≃+ (Fin d → R))

omit [HasDerivedCategory.{w} AddCommGrpCat.{u}] in
lemma MilneLattice.torsion_finite {EF : Type v} [AddCommGroup EF] (h : MilneLattice EF) :
    Finite (AddCommGroup.torsion EF) := by
  obtain ⟨H, d, R, _, _, _, hH, ⟨e⟩⟩ := h
  exact (addTorsion_finite_of_equiv_pi_ring H e).1

/-- **(e) Uniform bound**: `|H²(G, A)| ≤ |E(F)_tors|`, from local Tate duality, a Weil
pairing on `A`, Milne's lattice, and an injection `H⁰(G, A) = A^G ↪ E(F)_tors`. -/
theorem h2_card_le {μ : DiscMod G} (hTate : LocalTateDualityOrder G μ) (A : DiscMod G)
    (hA : IsFinTwo A) (hW : WeilPairing A μ) {EF : Type v} [AddCommGroup EF]
    (hM : MilneLattice EF) (f : (invariantsTop G).obj A →+ AddCommGroup.torsion EF)
    (hf : Function.Injective f) :
    Finite (groupCoh G 2 A) ∧ Nat.card (groupCoh G 2 A) ≤ Nat.card (AddCommGroup.torsion EF) := by
  obtain ⟨hfin, hcard⟩ := hTate A hA
  refine ⟨hfin, ?_⟩
  obtain ⟨e, hbij, hequiv⟩ := hW
  have h0 : Nat.card (groupCoh G 0 (dualTwo A hA.1 μ)) = Nat.card ((invariantsTop G).obj A) :=
    (natCard_eq_of_iso (groupCohMapIso 0 (weilIso hA.1 e hbij hequiv).symm)).trans
      (natCard_eq_of_iso (groupCohZeroIso G A))
  have := hM.torsion_finite
  rw [hcard, h0]
  exact Nat.card_le_card_of_injective f hf

/-- `H²` finite in `Ext` form from local Tate duality. -/
lemma ext2_finite [HasExt.{w'} (DiscMod G)] {μ : DiscMod G} (hTate : LocalTateDualityOrder G μ)
    (B : DiscMod G) (hB : IsFinTwo B) : Finite (Ext.{w'} (trivialZDisc G) B 2) :=
  haveI := (hTate B hB).1
  Finite.of_equiv _ (groupCohExtEquiv G B 2).toEquiv.symm

end Duality

section Final

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [HasDerivedCategory.{w} AddCommGrpCat.{u}] [HasExt.{w'} (DiscMod G)]

/-- **The descended quotient is finite**: for a descent system with `TopDegreeVanishing G`,
`LocalTateDualityOrder G μ`, a Weil pairing on each `A_n`, `MilneLattice EF` and injections
`A_n^G ↪ E(F)_tors`, the quotient `(lim_n H²(G, A_n ⊗ ℤ[Γ_n])) ⧸ (closed augmentation)`
is finite of order at most `|E(F)_tors|`. -/
theorem descent_quotient_finite (D : DescentSystem G) (hTop : TopDegreeVanishing G)
    {μ : DiscMod G} (hTate : LocalTateDualityOrder G μ) (hW : ∀ n, WeilPairing (D.A n) μ)
    {EF : Type v} [AddCommGroup EF] (hM : MilneLattice EF)
    (f : ∀ n, (invariantsTop G).obj (D.A n) →+ AddCommGroup.torsion EF)
    (hf : ∀ n, Function.Injective (f n)) :
    Finite (invLim D.X D.tX ⧸ D.augClosed) ∧
      Nat.card (invLim D.X D.tX ⧸ D.augClosed) ≤ Nat.card (AddCommGroup.torsion EF) := by
  let e := descentEquiv D (ext3_eq_zero hTop)
    (fun n => ext2_finite hTate _ (coindT_isFinTwo (D.q n) (D.hq n) (D.A n) (D.hA n)))
  have hY : ∀ n, Finite (D.Y n) := fun n => ext2_finite hTate _ (D.hA n)
  have hC : ∀ n, Nat.card (D.Y n) ≤ Nat.card (AddCommGroup.torsion EF) := fun n => by
    rw [Nat.card_congr (groupCohExtEquiv G (D.A n) 2).toEquiv]
    exact (h2_card_le hTate (D.A n) (D.hA n) (hW n) hM (f n) (hf n)).2
  obtain ⟨hfinL, hcardL⟩ := invLim_finite_of_card_le (u := D.tY) hY hC
  exact ⟨Finite.of_equiv _ e.toEquiv.symm, (Nat.card_congr e.toEquiv).trans_le hcardL⟩

end Final

end ZInQ.Contrib.TopDegreeDescent
