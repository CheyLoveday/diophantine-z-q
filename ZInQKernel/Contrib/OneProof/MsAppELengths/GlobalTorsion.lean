import ZInQKernel.Contrib.OneProof.MsAppELengths.PosDegreeZero

/-!
# The torsion of global `H¹`: `ℓ (H¹(ℚ_S, T))_tors = ℓ E^h(ℚ)[2^∞]`

Manuscript App. E, tex 7648–7651: the torsion of `H¹(ℚ_S, T)`, `T = T₂(E^h)`, is
`H⁰(ℚ, D) = E^h(ℚ)[2^∞]`, `D = T ⊗ ℚ₂/ℤ₂`. This file proves lane F's leaf
`GlobalH1TorsionLength` on the genuine objects (`HGlob 1 = lim_i H¹(G_{ℚ,S}, M_{2,i})`,
`H0D = E^h(ℚ)[2^∞]`), by the long exact sequence of the coefficient sequences

`0 → M_{2,i} → M_{2,n+i} → M_{2,n} → 0` (inclusion `E[2^i] ⊆ E[2^{n+i}]`, then `P ↦ 2^i P`),

which at the limit over `i` is `0 → T --2^n--> T → T/2^n → 0`:

* `sesC n i` and `sesC_shortExact` — the sequence of continuous cochain complexes is short exact
  (surjectivity of `P ↦ 2^i P` on `E(ℚ_S)[2^{n+i}]` by counting points with
  `HasFullTwoTorsion`, and `contCochainsMap_surjective`); PROVED;
* `deltaLim n : H⁰(G_{ℚ,S}, M_{2,n}) → H¹(ℚ_S, T)`, the limit of Mathlib's connecting maps;
  PROVED injective (`deltaLim_injective`, from the finiteness of `E^h(ℚ)[2^∞]`);
* every torsion class of `H¹(ℚ_S, T)` is killed by a power of `2` and lies in the image of
  `deltaLim n` for some `n` (inverse limits of exact sequences with finite sources are exact,
  `limit_exact_at`), hence in the image of `deltaLim a`, `a = #E^h(ℚ)[2^∞]`; PROVED;
* `H⁰(G_{ℚ,S}, M_{2,a}) ≅ E^h(ℚ)[2^∞]` (`h0Equiv`); PROVED;
* headline `globalH1TorsionLength_proof`, and `gTors_ne_top`.

Kinds: definitions and PROVED. Inputs: `[E.IsElliptic]`, `[HasFullTwoTorsion ℚ S E]`,
`[Finite (H0Dloc E fam hN x placeTwo)]` (lane F's leaf: finiteness of `E^h(ℚ₂)[2^∞]`).
-/

open CategoryTheory Limits HomologicalComplex
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.AppEK1 ZInQ.Manuscript.RC.Even
open ZInQ.Manuscript.RC.AppEK1 ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.CoefModules
open NumberField IsDedekindDomain Module

noncomputable section

namespace ZInQ.Manuscript.MsAppELengths

/-! ### Generic facts on continuous cochains with discrete coefficients -/

section Generic

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Every invariant element is the value of a `0`-cocycle**: `ev0` maps `H⁰(G, N)` onto the
invariants. PROVED. -/
theorem exists_ev0 (N : Type) [AddCommGroup N] [DistribMulAction G N] [TopologicalSpace N]
    [DiscreteTopology N] [ContinuousAdd N] [ContinuousSMul G N] (m : N)
    (hm : ∀ g : G, g • m = m) : ∃ y : (contCochains ℤ G N).homology 0, ev0 N y = m := by
  let b₀ : (groupCohomology.inhomogeneousCochains (rep ℤ G N)).X 0 :=
    show (Fin 0 → G) → N from fun _ => m
  have hb₀ : b₀ ∈ contCochain ℤ G N 0 := continuous_const
  let c : (contCochains ℤ G N).X 0 := (contSubCx ℤ G N).ofSub ⟨b₀, hb₀⟩
  have hd : ((contCochains ℤ G N).d 0 1).hom c = 0 := by
    apply Subtype.ext
    funext g
    change (inhomogeneousCochains.d (rep ℤ G N) 0).hom b₀ g = 0
    rw [inhomogeneousCochains.d_hom_apply, Fin.sum_univ_one]
    have hρ : ((rep ℤ G N).ρ (g 0)) (b₀ fun i => g i.succ) = g 0 • m := rfl
    rw [hρ, hm]
    simp only [Fin.val_zero, zero_add, pow_one]
    show m + (-1 : ℤ) • m = 0
    simp
  refine ⟨((contCochains ℤ G N).homologyπ 0).hom
    ((contCochains ℤ G N).cyclesMk (C := ModuleCat ℤ) (i := 0) c 1 (by simp) hd), ?_⟩
  rw [ev0_π]
  have this : ((contCochains ℤ G N).iCycles 0).hom
      ((contCochains ℤ G N).cyclesMk (C := ModuleCat ℤ) (i := 0) c 1 (by simp) hd) = c :=
    (contCochains ℤ G N).i_cyclesMk (C := ModuleCat ℤ) (i := 0) c 1 (by simp) hd
  rw [this]
  rfl

/-- An additive map is `ℤ`-linear for any `ℤ`-module structures. -/
def addToLin {M M' : Type} [AddCommGroup M] [AddCommGroup M'] [Module ℤ M] [Module ℤ M']
    (f : M →+ M') : M →ₗ[ℤ] M' where
  toFun := f
  map_add' := f.map_add
  map_smul' r y :=
    (congrArg f (int_smul_eq_zsmul ‹Module ℤ M› r y)).trans
      ((map_zsmul f r y).trans (int_smul_eq_zsmul ‹Module ℤ M'› r (f y)).symm)

end Generic

/-! ### Maps of the central modules defined on points -/

section Points

variable (E : WeierstrassCurve ℚ) {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)
  (x : Fin fam.b → ZMod 2)

theorem cpt_smul (j : ℕ) (σ : GKS ℚ (familyPlaces fam)) (m : posCM E fam hN x j) :
    cpt E fam hN x j (σ • m) = twAct E fam hN x σ (cpt E fam hN x j m) :=
  congrArg Subtype.val (centralCollapse_smul E fam hN x j σ m)

/-- `P ↦ c P`, `E(ℚ_S)[2^a] → E(ℚ_S)[2^b]`, when `2^a ∣ 2^b c`. -/
def levMul (a b c : ℕ) (h : 2 ^ a ∣ 2 ^ b * c) :
    Lev ℚ (familyPlaces fam) E a →+ Lev ℚ (familyPlaces fam) E b where
  toFun P := ⟨c • (P : Pts E fam), by
    refine (Submodule.mem_torsionBy_iff (R := ℤ) _ _).2 ?_
    have hP := (Submodule.mem_torsionBy_iff (R := ℤ) _ _).1 P.2
    obtain ⟨d, hd⟩ := h
    have hP' : (2 ^ a : ℕ) • (P : Pts E fam) = 0 := by exact_mod_cast hP
    have e : ((2 ^ b : ℕ) : ℤ) • (c • (P : Pts E fam)) = (d * 2 ^ a : ℕ) • (P : Pts E fam) := by
      rw [natCast_zsmul, smul_smul, mul_comm d, ← hd]
    change ((2 ^ b : ℕ) : ℤ) • (c • (P : Pts E fam)) = 0
    rw [e, mul_smul, hP', smul_zero]⟩
  map_zero' := Subtype.ext (smul_zero _)
  map_add' P Q := Subtype.ext (smul_add _ _ _)

/-- The map `M_{2,a} → M_{2,b}` given on points by `P ↦ c P`. -/
def ptLin (a b c : ℕ) (h : 2 ^ a ∣ 2 ^ b * c) : posCM E fam hN x a →ₗ[ℤ] posCM E fam hN x b :=
  ((centralCollapse E fam hN x b).symm.toAddMonoidHom.comp
    ((levMul E fam a b c h).comp (centralCollapse E fam hN x a).toAddMonoidHom)).toIntLinearMap

theorem cpt_ptLin (a b c : ℕ) (h : 2 ^ a ∣ 2 ^ b * c) (m : posCM E fam hN x a) :
    cpt E fam hN x b (ptLin E fam hN x a b c h m) = c • cpt E fam hN x a m := by
  change (((centralCollapse E fam hN x b) ((centralCollapse E fam hN x b).symm _) :
    Lev ℚ (familyPlaces fam) E b) : Pts E fam) = _
  rw [AddEquiv.apply_symm_apply]
  rfl

theorem cpt_symm (j : ℕ) (L : Lev ℚ (familyPlaces fam) E j) :
    cpt E fam hN x j (show posCM E fam hN x j from (centralCollapse E fam hN x j).symm L) =
      (L : Pts E fam) := by
  change (((centralCollapse E fam hN x j) ((centralCollapse E fam hN x j).symm L) :
    Lev ℚ (familyPlaces fam) E j) : Pts E fam) = _
  rw [AddEquiv.apply_symm_apply]

theorem ptLin_smul (a b c : ℕ) (h : 2 ^ a ∣ 2 ^ b * c) (σ : GKS ℚ (familyPlaces fam))
    (m : posCM E fam hN x a) : ptLin E fam hN x a b c h (σ • m) = σ • ptLin E fam hN x a b c h m := by
  apply cpt_injective E fam hN x b
  rw [cpt_ptLin, cpt_smul, cpt_smul, cpt_ptLin, map_nsmul]

theorem ptLin_eq_of_cpt {a b : ℕ} (f g : posCM E fam hN x a →ₗ[ℤ] posCM E fam hN x b)
    (hfg : ∀ m, cpt E fam hN x b (f m) = cpt E fam hN x b (g m)) : f = g :=
  LinearMap.ext fun m => cpt_injective E fam hN x b (hfg m)

theorem cpt_prec' (i : ℕ) (m : posCM E fam hN x (i + 1)) :
    cpt E fam hN x i ((primTower E fam hN x).prec 0 i m) = 2 • cpt E fam hN x (i + 1) m :=
  cpt_prec E fam hN x i m

end Points

/-! ### Cochain maps along equivariant coefficient maps -/

section Cochains

variable (E : WeierstrassCurve ℚ) {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)
  (x : Fin fam.b → ZMod 2)

/-- The map of continuous cochain complexes `C(G_{ℚ,S}, M_{2,a}) → C(G_{ℚ,S}, M_{2,b})`. -/
abbrev cm {a b : ℕ} (f : posCM E fam hN x a →ₗ[ℤ] posCM E fam hN x b)
    (hf : ∀ (σ : GKS ℚ (familyPlaces fam)) m, f (σ • m) = σ • f m) :
    KG (familyPlaces fam) (posCM E fam hN x a) ⟶ KG (familyPlaces fam) (posCM E fam hN x b) :=
  contCochainsMap (ContinuousMonoidHom.id _) f continuous_of_discreteTopology (idCompat hf)

theorem cm_apply {a b : ℕ} (f : posCM E fam hN x a →ₗ[ℤ] posCM E fam hN x b)
    (hf : ∀ (σ : GKS ℚ (familyPlaces fam)) m, f (σ • m) = σ • f m) (q : ℕ)
    (c : (KG (familyPlaces fam) (posCM E fam hN x a)).X q) (y : Fin q → GKS ℚ (familyPlaces fam)) :
    (show contCochain ℤ (GKS ℚ (familyPlaces fam)) (posCM E fam hN x b) q from
      ((cm E fam hN x f hf).f q).hom c).1 y =
      f ((show contCochain ℤ (GKS ℚ (familyPlaces fam)) (posCM E fam hN x a) q from c).1 y) := rfl

theorem cm_comp {a b d : ℕ} (f : posCM E fam hN x a →ₗ[ℤ] posCM E fam hN x b)
    (hf : ∀ (σ : GKS ℚ (familyPlaces fam)) m, f (σ • m) = σ • f m)
    (g : posCM E fam hN x b →ₗ[ℤ] posCM E fam hN x d)
    (hg : ∀ (σ : GKS ℚ (familyPlaces fam)) m, g (σ • m) = σ • g m)
    (h : posCM E fam hN x a →ₗ[ℤ] posCM E fam hN x d)
    (hh : ∀ (σ : GKS ℚ (familyPlaces fam)) m, h (σ • m) = σ • h m) (he : h = g ∘ₗ f) :
    cm E fam hN x h hh = cm E fam hN x f hf ≫ cm E fam hN x g hg := by
  subst he
  refine HomologicalComplex.hom_ext _ _ fun q => ModuleCat.hom_ext (LinearMap.ext fun c => ?_)
  apply Subtype.ext
  funext y
  rfl

theorem cm_congr {a b : ℕ} (f g : posCM E fam hN x a →ₗ[ℤ] posCM E fam hN x b)
    (hf : ∀ (σ : GKS ℚ (familyPlaces fam)) m, f (σ • m) = σ • f m)
    (hg : ∀ (σ : GKS ℚ (familyPlaces fam)) m, g (σ • m) = σ • g m) (h : f = g) :
    cm E fam hN x f hf = cm E fam hN x g hg := by
  subst h; rfl

theorem compSmul {a b d : ℕ} (f : posCM E fam hN x a →ₗ[ℤ] posCM E fam hN x b)
    (hf : ∀ (σ : GKS ℚ (familyPlaces fam)) m, f (σ • m) = σ • f m)
    (g : posCM E fam hN x b →ₗ[ℤ] posCM E fam hN x d)
    (hg : ∀ (σ : GKS ℚ (familyPlaces fam)) m, g (σ • m) = σ • g m) :
    ∀ (σ : GKS ℚ (familyPlaces fam)) m, (g ∘ₗ f) (σ • m) = σ • (g ∘ₗ f) m := fun σ m => by
  rw [LinearMap.comp_apply, hf, hg]; rfl

theorem hmap_comp {a b d : ℕ} (f : posCM E fam hN x a →ₗ[ℤ] posCM E fam hN x b)
    (hf : ∀ (σ : GKS ℚ (familyPlaces fam)) m, f (σ • m) = σ • f m)
    (g : posCM E fam hN x b →ₗ[ℤ] posCM E fam hN x d)
    (hg : ∀ (σ : GKS ℚ (familyPlaces fam)) m, g (σ • m) = σ • g m)
    (h : posCM E fam hN x a →ₗ[ℤ] posCM E fam hN x d)
    (hh : ∀ (σ : GKS ℚ (familyPlaces fam)) m, h (σ • m) = σ • h m) (he : h = g ∘ₗ f) (q : ℕ)
    (w : (KG (familyPlaces fam) (posCM E fam hN x a)).homology q) :
    (homologyMap (cm E fam hN x h hh) q).hom w =
      (homologyMap (cm E fam hN x g hg) q).hom ((homologyMap (cm E fam hN x f hf) q).hom w) := by
  rw [cm_comp E fam hN x f hf g hg h hh he, homologyMap_comp]
  rfl

/-- A coefficient map acting as `m ↦ c m` acts as `c` on cohomology. PROVED. -/
theorem hmap_nsmul {a : ℕ} (f : posCM E fam hN x a →ₗ[ℤ] posCM E fam hN x a)
    (hf : ∀ (σ : GKS ℚ (familyPlaces fam)) m, f (σ • m) = σ • f m) (c : ℕ)
    (hc : ∀ m, f m = c • m) (q : ℕ) (w : (KG (familyPlaces fam) (posCM E fam hN x a)).homology q) :
    (homologyMap (cm E fam hN x f hf) q).hom w = c • w := by
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective
    ((KG (familyPlaces fam) (posCM E fam hN x a)).homologyπ q)).1 inferInstance w
  rw [homologyMap_π_apply, ← map_nsmul]
  congr 1
  apply (ModuleCat.mono_iff_injective ((KG (familyPlaces fam) (posCM E fam hN x a)).iCycles q)).1
    inferInstance
  rw [iCycles_cyclesMap_apply, map_nsmul]
  apply Subtype.ext
  funext y
  exact hc _

/-- The cohomology of `M_{2,a}` is killed by `2^a`. PROVED. -/
theorem two_pow_smul_H (a q : ℕ) (w : (KG (familyPlaces fam) (posCM E fam hN x a)).homology q) :
    (2 ^ a : ℕ) • w = 0 := by
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective
    ((KG (familyPlaces fam) (posCM E fam hN x a)).homologyπ q)).1 inferInstance w
  rw [← map_nsmul]
  have : (2 ^ a : ℕ) • z = 0 := by
    apply (ModuleCat.mono_iff_injective ((KG (familyPlaces fam) (posCM E fam hN x a)).iCycles q)).1
      inferInstance
    rw [map_nsmul, map_zero]
    apply Subtype.ext
    funext y
    have := two_pow_smul_CM E fam hN x a
      ((show contCochain ℤ (GKS ℚ (familyPlaces fam)) (posCM E fam hN x a) q from
        ((KG (familyPlaces fam) (posCM E fam hN x a)).iCycles q).hom z).1 y)
    rw [← natCast_zsmul]
    exact_mod_cast this
  rw [this, map_zero]

end Cochains

/-! ### The coefficient sequence `0 → M_{2,i} → M_{2,n+i} → M_{2,n} → 0` -/

section Sequence

variable (E : WeierstrassCurve ℚ) {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)
  (x : Fin fam.b → ZMod 2)

theorem dvd_inc (n i l : ℕ) (hl : l = n + i) : 2 ^ i ∣ 2 ^ l * 1 := by
  subst hl; rw [mul_one]; exact pow_dvd_pow 2 (Nat.le_add_left i n)

theorem dvd_mul (n i l : ℕ) (hl : l = n + i) : 2 ^ l ∣ 2 ^ n * 2 ^ i := by
  subst hl; rw [pow_add]

/-- The inclusion `M_{2,i} → M_{2,l}`, `l = n + i` (`E[2^i] ⊆ E[2^{n+i}]`, i.e. `2^n` on `T`). -/
abbrev incL (n i l : ℕ) (hl : l = n + i) : posCM E fam hN x i →ₗ[ℤ] posCM E fam hN x l :=
  ptLin E fam hN x i l 1 (dvd_inc n i l hl)

/-- `M_{2,l} → M_{2,n}`, `P ↦ 2^i P`, `l = n + i`. -/
abbrev mulL (n i l : ℕ) (hl : l = n + i) : posCM E fam hN x l →ₗ[ℤ] posCM E fam hN x n :=
  ptLin E fam hN x l n (2 ^ i) (dvd_mul n i l hl)

theorem incL_injective (n i l : ℕ) (hl : l = n + i) :
    Function.Injective (incL E fam hN x n i l hl) := fun m m' h => by
  apply cpt_injective E fam hN x i
  have := congrArg (cpt E fam hN x l) h
  rwa [cpt_ptLin, cpt_ptLin, one_smul, one_smul] at this

theorem mulL_incL (n i l : ℕ) (hl : l = n + i) (m : posCM E fam hN x i) :
    mulL E fam hN x n i l hl (incL E fam hN x n i l hl m) = 0 := by
  apply cpt_injective E fam hN x n
  rw [cpt_ptLin, cpt_ptLin, one_smul, cpt_two_pow, cpt_zero]

theorem exists_incL (n i l : ℕ) (hl : l = n + i) (m : posCM E fam hN x l)
    (hm : mulL E fam hN x n i l hl m = 0) : ∃ m', incL E fam hN x n i l hl m' = m := by
  have h0 : (2 ^ i : ℕ) • cpt E fam hN x l m = 0 := by
    have := congrArg (cpt E fam hN x n) hm
    rwa [cpt_ptLin, cpt_zero] at this
  let P : Lev ℚ (familyPlaces fam) E i := ⟨cpt E fam hN x l m, by
    refine (Submodule.mem_torsionBy_iff (R := ℤ) _ _).2 ?_
    change ((2 ^ i : ℕ) : ℤ) • cpt E fam hN x l m = 0
    rw [natCast_zsmul]; exact h0⟩
  refine ⟨show posCM E fam hN x i from (centralCollapse E fam hN x i).symm P,
    cpt_injective E fam hN x l ?_⟩
  rw [cpt_ptLin, one_smul, cpt_symm]

/-- **The cochain sequence** `0 → C(G_{ℚ,S}, M_{2,i}) → C(G_{ℚ,S}, M_{2,l}) → C(G_{ℚ,S}, M_{2,n}) → 0`,
`l = n + i`. -/
def sesC (n i l : ℕ) (hl : l = n + i) : ShortComplex (CochainComplex (ModuleCat.{0} ℤ) ℕ) :=
  ShortComplex.mk (cm E fam hN x (incL E fam hN x n i l hl) (ptLin_smul E fam hN x _ _ _ _))
    (cm E fam hN x (mulL E fam hN x n i l hl) (ptLin_smul E fam hN x _ _ _ _)) (by
      refine HomologicalComplex.hom_ext _ _ fun q => ModuleCat.hom_ext (LinearMap.ext fun c => ?_)
      apply Subtype.ext
      funext y
      exact mulL_incL E fam hN x n i l hl _)

end Sequence

section Counting

variable (E : WeierstrassCurve ℚ) {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)
  (x : Fin fam.b → ZMod 2)

variable [E.IsElliptic] [HasFullTwoTorsion ℚ (familyPlaces fam) E]

omit [E.IsElliptic] in
theorem card_Lev (j : ℕ) : Nat.card (Lev ℚ (familyPlaces fam) E j) = (2 ^ j) ^ 2 :=
  HasFullTwoTorsion.full (K := ℚ) (S := familyPlaces fam) (W := E) j

/-- **`P ↦ 2^i P` maps `E(ℚ_S)[2^{n+i}]` onto `E(ℚ_S)[2^n]`**, by counting points
(`#E(ℚ_S)[2^j] = 4^j`). PROVED. -/
theorem levMul_surjective (n i : ℕ) :
    Function.Surjective (levMul E fam (n + i) n (2 ^ i) (dvd_mul n i (n + i) rfl)) := by
  set φ := levMul E fam (n + i) n (2 ^ i) (dvd_mul n i (n + i) rfl)
  have hfin : ∀ j, Finite (Lev ℚ (familyPlaces fam) E j) := fun j =>
    (E.baseChange (KS ℚ (familyPlaces fam))).finite_torsionBy (by positivity)
  -- the kernel injects into `E(ℚ_S)[2^i]`
  let κ : φ.ker → Lev ℚ (familyPlaces fam) E i := fun P => ⟨((P : Lev ℚ (familyPlaces fam) E (n + i)) :
      Pts E fam), by
    refine (Submodule.mem_torsionBy_iff (R := ℤ) _ _).2 ?_
    have hP : φ P = 0 := P.2
    have := congrArg (fun Q : Lev ℚ (familyPlaces fam) E n => (Q : Pts E fam)) hP
    change ((2 ^ i : ℕ) • ((P : Lev ℚ (familyPlaces fam) E (n + i)) : Pts E fam)) = 0 at this
    change ((2 ^ i : ℕ) : ℤ) • ((P : Lev ℚ (familyPlaces fam) E (n + i)) : Pts E fam) = 0
    rw [natCast_zsmul]; exact this⟩
  have hκ : Function.Injective κ := fun P Q h => by
    have h' := congrArg (fun R : Lev ℚ (familyPlaces fam) E i => (R : Pts E fam)) h
    exact Subtype.ext (Subtype.ext h')
  have hker : Nat.card φ.ker ≤ (2 ^ i) ^ 2 := by
    rw [← card_Lev E fam i]; exact Nat.card_le_card_of_injective κ hκ
  have htot := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker
  rw [card_Lev E fam (n + i), Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv]
    at htot
  have hrange : (2 ^ n) ^ 2 ≤ Nat.card φ.range := by
    have hpos : 0 < (2 ^ i) ^ 2 := by positivity
    have h1 : (2 ^ (n + i)) ^ 2 = (2 ^ n) ^ 2 * (2 ^ i) ^ 2 := by rw [pow_add, mul_pow]
    have h2 : (2 ^ n) ^ 2 * (2 ^ i) ^ 2 ≤ Nat.card φ.range * (2 ^ i) ^ 2 := by
      rw [← h1, htot]; exact Nat.mul_le_mul_left _ hker
    exact Nat.le_of_mul_le_mul_right h2 hpos
  have hbij : Function.Bijective (Subtype.val : φ.range → Lev ℚ (familyPlaces fam) E n) :=
    Subtype.val_injective.bijective_of_nat_card_le (by rw [card_Lev E fam n]; exact hrange)
  intro Q
  obtain ⟨⟨_, ⟨P, rfl⟩⟩, hP⟩ := hbij.2 Q
  exact ⟨P, hP⟩

theorem mulL_surjective (n i l : ℕ) (hl : l = n + i) :
    Function.Surjective (mulL E fam hN x n i l hl) := by
  subst hl
  intro m
  obtain ⟨P, hP⟩ := levMul_surjective E fam n i (centralCollapse E fam hN x n m)
  refine ⟨show posCM E fam hN x (n + i) from (centralCollapse E fam hN x (n + i)).symm P,
    cpt_injective E fam hN x n ?_⟩
  rw [cpt_ptLin, cpt_symm]
  exact congrArg (fun R : Lev ℚ (familyPlaces fam) E n => (R : Pts E fam)) hP

/-- **The cochain sequence is short exact.** PROVED. -/
theorem sesC_shortExact (n i l : ℕ) (hl : l = n + i) : (sesC E fam hN x n i l hl).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun q => ?_
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    intro c
    constructor
    · intro hc
      have hval : ∀ y, mulL E fam hN x n i l hl
          ((show contCochain ℤ (GKS ℚ (familyPlaces fam)) (posCM E fam hN x l) q from c).1 y) = 0 :=
        fun y => congrArg (fun w => (show contCochain ℤ (GKS ℚ (familyPlaces fam))
          (posCM E fam hN x n) q from w).1 y) hc
      let b₀ : (groupCohomology.inhomogeneousCochains
          (rep ℤ (GKS ℚ (familyPlaces fam)) (posCM E fam hN x i))).X q :=
        show (Fin q → GKS ℚ (familyPlaces fam)) → posCM E fam hN x i from
          fun y => (exists_incL E fam hN x n i l hl _ (hval y)).choose
      have hb : ∀ y, incL E fam hN x n i l hl (b₀ y) =
          (show contCochain ℤ (GKS ℚ (familyPlaces fam)) (posCM E fam hN x l) q from c).1 y :=
        fun y => (exists_incL E fam hN x n i l hl _ (hval y)).choose_spec
      have hcont : Continuous (asFun ℤ (GKS ℚ (familyPlaces fam)) (posCM E fam hN x l)
          (show contCochain ℤ (GKS ℚ (familyPlaces fam)) (posCM E fam hN x l) q from c).1) :=
        (show contCochain ℤ (GKS ℚ (familyPlaces fam)) (posCM E fam hN x l) q from c).2
      have hb₀ : b₀ ∈ contCochain ℤ (GKS ℚ (familyPlaces fam)) (posCM E fam hN x i) q := by
        change Continuous (asFun ℤ (GKS ℚ (familyPlaces fam)) (posCM E fam hN x i) b₀)
        refine continuous_discrete_rng.2 fun m => ?_
        have : asFun ℤ (GKS ℚ (familyPlaces fam)) (posCM E fam hN x i) b₀ ⁻¹' {m} =
            asFun ℤ (GKS ℚ (familyPlaces fam)) (posCM E fam hN x l)
              (show contCochain ℤ (GKS ℚ (familyPlaces fam)) (posCM E fam hN x l) q from c).1 ⁻¹'
              {incL E fam hN x n i l hl m} := by
          ext y
          change b₀ y = m ↔ (show contCochain ℤ (GKS ℚ (familyPlaces fam)) (posCM E fam hN x l)
            q from c).1 y = incL E fam hN x n i l hl m
          rw [← hb y]
          exact (incL_injective E fam hN x n i l hl).eq_iff.symm
        rw [this]
        exact continuous_discrete_rng.1 hcont _
      refine ⟨(contSubCx ℤ (GKS ℚ (familyPlaces fam)) (posCM E fam hN x i)).ofSub ⟨b₀, hb₀⟩, ?_⟩
      apply Subtype.ext
      funext y
      exact hb y
    · rintro ⟨c', rfl⟩
      apply Subtype.ext
      funext y
      exact mulL_incL E fam hN x n i l hl _
  · rw [ModuleCat.mono_iff_injective]
    intro c c' h
    apply Subtype.ext
    funext y
    exact incL_injective E fam hN x n i l hl (congrArg (fun w => (show contCochain ℤ
      (GKS ℚ (familyPlaces fam)) (posCM E fam hN x l) q from w).1 y) h)
  · rw [ModuleCat.epi_iff_surjective]
    exact contCochainsMap_surjective _ (mulL_surjective E fam hN x n i l hl) _ q

/-- **The connecting map** `H⁰(G_{ℚ,S}, M_{2,n}) → H¹(G_{ℚ,S}, M_{2,i})`. -/
abbrev deltaI (n i l : ℕ) (hl : l = n + i) :
    (KG (familyPlaces fam) (posCM E fam hN x n)).homology 0 ⟶
      (KG (familyPlaces fam) (posCM E fam hN x i)).homology 1 :=
  (sesC_shortExact E fam hN x n i l hl).δ 0 1 (by simp)

theorem deltaI_congr (n i l l' : ℕ) (hl : l = n + i) (hl' : l' = n + i)
    (y : (KG (familyPlaces fam) (posCM E fam hN x n)).homology 0) :
    (deltaI E fam hN x n i l hl).hom y = (deltaI E fam hN x n i l' hl').hom y := by
  subst hl; subst hl'; rfl

theorem succ_eq {n i l : ℕ} (hl : l = n + i) : l + 1 = n + (i + 1) := by omega

omit [E.IsElliptic] [HasFullTwoTorsion ℚ (familyPlaces fam) E] in
theorem comm_inc (n i l : ℕ) (hl : l = n + i) :
    cm E fam hN x ((primTower E fam hN x).prec 0 i) ((primTower E fam hN x).prec_smul 0 i) ≫
      cm E fam hN x (incL E fam hN x n i l hl) (ptLin_smul E fam hN x _ _ _ _) =
    cm E fam hN x (incL E fam hN x n (i + 1) (l + 1) (succ_eq hl)) (ptLin_smul E fam hN x _ _ _ _) ≫
      cm E fam hN x ((primTower E fam hN x).prec 0 l) ((primTower E fam hN x).prec_smul 0 l) := by
  refine HomologicalComplex.hom_ext _ _ fun q => ModuleCat.hom_ext (LinearMap.ext fun c => ?_)
  apply Subtype.ext
  funext y
  have key : ∀ m : posCM E fam hN x (i + 1),
      incL E fam hN x n i l hl ((primTower E fam hN x).prec 0 i m) =
        (primTower E fam hN x).prec 0 l (incL E fam hN x n (i + 1) (l + 1) (succ_eq hl) m) := by
    intro m
    apply cpt_injective E fam hN x l
    rw [cpt_prec', cpt_ptLin, cpt_ptLin, cpt_prec', one_smul, one_smul]
  exact key _

omit [E.IsElliptic] [HasFullTwoTorsion ℚ (familyPlaces fam) E] in
theorem comm_mul (n i l : ℕ) (hl : l = n + i) :
    cm E fam hN x (mulL E fam hN x n (i + 1) (l + 1) (succ_eq hl)) (ptLin_smul E fam hN x _ _ _ _) =
    cm E fam hN x ((primTower E fam hN x).prec 0 l) ((primTower E fam hN x).prec_smul 0 l) ≫
      cm E fam hN x (mulL E fam hN x n i l hl) (ptLin_smul E fam hN x _ _ _ _) := by
  refine HomologicalComplex.hom_ext _ _ fun q => ModuleCat.hom_ext (LinearMap.ext fun c => ?_)
  apply Subtype.ext
  funext y
  have key : ∀ m : posCM E fam hN x (l + 1),
      mulL E fam hN x n (i + 1) (l + 1) (succ_eq hl) m =
        mulL E fam hN x n i l hl ((primTower E fam hN x).prec 0 l m) := by
    intro m
    apply cpt_injective E fam hN x n
    rw [cpt_ptLin, cpt_ptLin, cpt_prec', smul_smul, pow_succ]
  exact key _

/-- The morphism of coefficient sequences from precision `i + 1` to precision `i`. -/
def sesPrec (n i l : ℕ) (hl : l = n + i) :
    sesC E fam hN x n (i + 1) (l + 1) (succ_eq hl) ⟶ sesC E fam hN x n i l hl where
  τ₁ := cm E fam hN x ((primTower E fam hN x).prec 0 i) ((primTower E fam hN x).prec_smul 0 i)
  τ₂ := cm E fam hN x ((primTower E fam hN x).prec 0 l) ((primTower E fam hN x).prec_smul 0 l)
  τ₃ := 𝟙 _
  comm₁₂ := comm_inc E fam hN x n i l hl
  comm₂₃ := (comm_mul E fam hN x n i l hl).symm.trans (Category.comp_id _).symm

theorem deltaI_prec (n i l : ℕ) (hl : l = n + i)
    (y : (KG (familyPlaces fam) (posCM E fam hN x n)).homology 0) :
    (primTower E fam hN x).precH 1 0 i ((deltaI E fam hN x n (i + 1) (l + 1) (succ_eq hl)).hom y) =
      (deltaI E fam hN x n i l hl).hom y := by
  have h := HomologySequence.δ_naturality (sesPrec E fam hN x n i l hl)
    (sesC_shortExact E fam hN x n (i + 1) (l + 1) (succ_eq hl)) (sesC_shortExact E fam hN x n i l hl)
    0 1 (by simp)
  have h2 := congrArg (fun f => ModuleCat.Hom.hom f y) h
  change (homologyMap (sesPrec E fam hN x n i l hl).τ₁ 1).hom _ = _
  refine h2.trans ?_
  change (deltaI E fam hN x n i l hl).hom
    ((homologyMap (𝟙 (KG (familyPlaces fam) (posCM E fam hN x n))) 0).hom y) = _
  rw [homologyMap_id]
  rfl

theorem deltaI_prec' (n i : ℕ) (y : (KG (familyPlaces fam) (posCM E fam hN x n)).homology 0) :
    (primTower E fam hN x).precH 1 0 i ((deltaI E fam hN x n (i + 1) (n + (i + 1)) rfl).hom y) =
      (deltaI E fam hN x n i (n + i) rfl).hom y :=
  (congrArg _ (deltaI_congr E fam hN x n (i + 1) _ _ rfl (succ_eq rfl) y)).trans
    (deltaI_prec E fam hN x n i (n + i) rfl y)

/-- **`δ : H⁰(G_{ℚ,S}, M_{2,n}) → H¹(ℚ_S, T)`**, the limit over `i` of the connecting maps (the
connecting map of `0 → T --2^n--> T → M_{2,n} → 0`). -/
def deltaLim (n : ℕ) :
    (KG (familyPlaces fam) (posCM E fam hN x n)).homology 0 →+ HGlob E fam hN x 1 where
  toFun y := ⟨fun i => (deltaI E fam hN x n i (n + i) rfl).hom y,
    fun i => deltaI_prec' E fam hN x n i y⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)

instance finite_H0_CM (k : ℕ) : Finite ((KG (familyPlaces fam) (posCM E fam hN x k)).homology 0) :=
  finite_H0 (G := GKS ℚ (familyPlaces fam)) (posCM E fam hN x k)

/-! ### The image of `δ` is the torsion -/

omit [E.IsElliptic] [HasFullTwoTorsion ℚ (familyPlaces fam) E] in
theorem finite_H0D_of_loc [Finite (H0Dloc E fam hN x placeTwo)] : Finite (H0D E fam hN x) :=
  Finite.of_injective _ (resD_injective E fam hN x placeTwo)

omit [E.IsElliptic] [HasFullTwoTorsion ℚ (familyPlaces fam) E] in
/-- **`E^h(ℚ)[2^∞]` is killed by `2^a`, `a = #E^h(ℚ)[2^∞]`.** PROVED. -/
theorem two_pow_card_smul_H0D [Finite (H0Dloc E fam hN x placeTwo)] (P : Pts E fam)
    (hP : P ∈ H0D E fam hN x) : (2 ^ Nat.card (H0D E fam hN x)) • P = 0 := by
  have := finite_H0D_of_loc E fam hN x
  obtain ⟨k, hk⟩ := AddCommMonoid.mem_primaryComponent.1 hP.1
  have h1 : addOrderOf P ∣ 2 ^ k := addOrderOf_dvd_of_nsmul_eq_zero hk
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h1
  have h2 : addOrderOf P ∣ Nat.card (H0D E fam hN x) := by
    have := addOrderOf_dvd_natCard (⟨P, hP⟩ : H0D E fam hN x)
    rwa [AddSubgroup.addOrderOf_mk] at this
  have hpos : 0 < Nat.card (H0D E fam hN x) := Nat.card_pos
  have h3 : 2 ^ m ≤ Nat.card (H0D E fam hN x) := Nat.le_of_dvd hpos (hm ▸ h2)
  have h4 : m ≤ Nat.card (H0D E fam hN x) :=
    le_of_lt (lt_of_lt_of_le (Nat.lt_two_pow_self) h3)
  apply addOrderOf_dvd_iff_nsmul_eq_zero.1
  rw [hm]
  exact pow_dvd_pow 2 h4

omit [E.IsElliptic] [HasFullTwoTorsion ℚ (familyPlaces fam) E] in
theorem cpt_ev0_mem (j : ℕ) (y : (KG (familyPlaces fam) (posCM E fam hN x j)).homology 0) :
    cpt E fam hN x j (ev0 (G := GKS ℚ (familyPlaces fam)) (posCM E fam hN x j) y) ∈ H0D E fam hN x :=
  cpt_mem_H0D E fam hN x j _ (fun σ => smul_ev0 (G := GKS ℚ (familyPlaces fam)) _ σ y)

omit [E.IsElliptic] [HasFullTwoTorsion ℚ (familyPlaces fam) E] in
theorem ev0_hmap {a b : ℕ} (f : posCM E fam hN x a →ₗ[ℤ] posCM E fam hN x b)
    (hf : ∀ (σ : GKS ℚ (familyPlaces fam)) m, f (σ • m) = σ • f m)
    (y : (KG (familyPlaces fam) (posCM E fam hN x a)).homology 0) :
    ev0 (G := GKS ℚ (familyPlaces fam)) (posCM E fam hN x b) ((homologyMap (cm E fam hN x f hf) 0).hom y) =
      f (ev0 (G := GKS ℚ (familyPlaces fam)) (posCM E fam hN x a) y) :=
  ev0_natural (G := GKS ℚ (familyPlaces fam)) (H := GKS ℚ (familyPlaces fam)) _
    (ContinuousMonoidHom.id _) f (idCompat hf) y

/-- **`δ` is injective** (`H⁰(ℚ_S, T) / 2^n = 0`): a class of `H⁰(M_{2,n})` killed by `δ` at
precision `a = #E^h(ℚ)[2^∞]` is `2^a` times a global `2`-primary point. PROVED. -/
theorem deltaLim_injective [Finite (H0Dloc E fam hN x placeTwo)] (n : ℕ) :
    Function.Injective (deltaLim E fam hN x n) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  set a := Nat.card (H0D E fam hN x)
  have hya : (deltaI E fam hN x n a (n + a) rfl).hom y = 0 := congrArg (fun z => z.1 a) hy
  have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((sesC_shortExact E fam hN x n a (n + a) rfl).homology_exact₃ 0 1 (by simp))
  obtain ⟨w, hw⟩ := (hex y).1 hya
  have hw' : (homologyMap (cm E fam hN x (mulL E fam hN x n a (n + a) rfl)
      (ptLin_smul E fam hN x _ _ _ _)) 0).hom w = y := hw
  have key := ev0_hmap E fam hN x (mulL E fam hN x n a (n + a) rfl) (ptLin_smul E fam hN x _ _ _ _) w
  rw [hw'] at key
  apply ev0_injective (G := GKS ℚ (familyPlaces fam)) (posCM E fam hN x n)
  refine (key.trans ?_).trans (map_zero _).symm
  apply cpt_injective E fam hN x n
  rw [cpt_ptLin, cpt_zero]
  exact two_pow_card_smul_H0D E fam hN x _ (cpt_ev0_mem E fam hN x (n + a) w)

theorem deltaLim_mem_torsion (n : ℕ) (y : (KG (familyPlaces fam) (posCM E fam hN x n)).homology 0) :
    deltaLim E fam hN x n y ∈ Submodule.torsion ℤ (HGlob E fam hN x 1) := by
  rw [Submodule.mem_torsion_iff]
  refine ⟨⟨2 ^ n, mem_nonZeroDivisors_of_ne_zero (by positivity)⟩, ?_⟩
  have h : (2 ^ n : ℕ) • deltaLim E fam hN x n y = 0 := by
    rw [← map_nsmul, two_pow_smul_H E fam hN x n 0 y, map_zero]
  change ((2 : ℤ) ^ n) • deltaLim E fam hN x n y = 0
  rw [show ((2 : ℤ) ^ n) = ((2 ^ n : ℕ) : ℤ) by push_cast; rfl, natCast_zsmul]
  exact h

omit [E.IsElliptic] [HasFullTwoTorsion ℚ (familyPlaces fam) E] in
/-- The precision-`l` component of a compatible family maps to its precision-`j` component under
`P ↦ 2^d P`, `l = j + d`. PROVED. -/
theorem hmap_ptLin_lim (z : HGlob E fam hN x 1) (d j l : ℕ) (hl : l = j + d)
    (h : 2 ^ l ∣ 2 ^ j * 2 ^ d) :
    (homologyMap (cm E fam hN x (ptLin E fam hN x l j (2 ^ d) h)
      (ptLin_smul E fam hN x _ _ _ _)) 1).hom (z.1 l) = z.1 j := by
  subst hl
  induction d with
  | zero =>
    rw [hmap_nsmul E fam hN x _ _ 1 (fun m => ?_), one_smul]
    · rfl
    · apply cpt_injective E fam hN x j
      rw [cpt_ptLin, pow_zero, one_smul, one_smul]
      exact rfl
  | succ d ih =>
    rw [hmap_comp E fam hN x ((primTower E fam hN x).prec 0 (j + d))
      ((primTower E fam hN x).prec_smul 0 (j + d))
      (ptLin E fam hN x (j + d) j (2 ^ d) (by rw [pow_add]))
      (ptLin_smul E fam hN x _ _ _ _) _ _ ?_]
    · have hz : (primTower E fam hN x).precH 1 0 (j + d) (z.1 (j + d + 1)) = z.1 (j + d) :=
        z.2 (j + d)
      exact (congrArg (homologyMap (cm E fam hN x (ptLin E fam hN x (j + d) j (2 ^ d)
        (by rw [pow_add])) (ptLin_smul E fam hN x _ _ _ _)) 1).hom hz).trans (ih _)
    · apply ptLin_eq_of_cpt
      intro m
      change _ = cpt E fam hN x j (ptLin E fam hN x (j + d) j (2 ^ d) _
        ((primTower E fam hN x).prec 0 (j + d) m))
      rw [cpt_ptLin, cpt_ptLin, cpt_prec', smul_smul, pow_succ]
      rfl

/-- A family killed by `2^k` is in the image of `δ` at level `k`. PROVED. -/
theorem mem_range_deltaLim_of_two_pow (k : ℕ) (z : HGlob E fam hN x 1)
    (hz : (2 ^ k : ℕ) • z = 0) : ∃ y, deltaLim E fam hN x k y = z := by
  have hgb : ∀ i, (homologyMap (cm E fam hN x (incL E fam hN x k i (k + i) rfl)
      (ptLin_smul E fam hN x _ _ _ _)) 1).hom (z.1 i) = 0 := by
    intro i
    have hi := hmap_ptLin_lim E fam hN x z k i (k + i) (Nat.add_comm k i)
      (by rw [← pow_add, Nat.add_comm i k])
    rw [← hi, ← hmap_comp E fam hN x _ _ _ _ (ptLin E fam hN x (k + i) (k + i) (2 ^ k)
      (dvd_mul_right _ _)) (ptLin_smul E fam hN x _ _ _ _) ?_]
    · rw [hmap_nsmul E fam hN x _ _ (2 ^ k) (fun m => ?_)]
      · exact congrArg (fun w => w.1 (k + i)) hz
      · apply cpt_injective E fam hN x (k + i)
        rw [cpt_ptLin, cpt_nsmul]
    · apply ptLin_eq_of_cpt
      intro m
      change _ = cpt E fam hN x (k + i) (incL E fam hN x k i (k + i) rfl (ptLin E fam hN x (k + i) i (2 ^ k) _ m))
      rw [cpt_ptLin, cpt_ptLin, cpt_ptLin, one_smul]
  obtain ⟨a, ha, hfa⟩ := limit_exact_at
    (A := fun _ => (KG (familyPlaces fam) (posCM E fam hN x k)).homology 0)
    (B := fun i => (KG (familyPlaces fam) (posCM E fam hN x i)).homology 1)
    (C := fun i => (KG (familyPlaces fam) (posCM E fam hN x (k + i))).homology 1)
    (fun _ => AddMonoidHom.id _)
    (fun i => ((primTower E fam hN x).precH 1 0 i).toAddMonoidHom)
    (fun i => (deltaI E fam hN x k i (k + i) rfl).hom.toAddMonoidHom)
    (fun i => (homologyMap (cm E fam hN x (incL E fam hN x k i (k + i) rfl)
      (ptLin_smul E fam hN x _ _ _ _)) 1).hom.toAddMonoidHom)
    (fun i a => (deltaI_prec' E fam hN x k i a).symm)
    (fun i => (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      ((sesC_shortExact E fam hN x k i (k + i) rfl).homology_exact₁ 0 1 (by simp)))
    z.1 z.2 hgb
  have hconst : ∀ i, a i = a 0 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => exact (ha i).trans ih
  refine ⟨a 0, Subtype.ext (funext fun i => ?_)⟩
  change (deltaI E fam hN x k i (k + i) rfl).hom (a 0) = z.1 i
  rw [← hconst i]
  exact hfa i

omit [E.IsElliptic] [HasFullTwoTorsion ℚ (familyPlaces fam) E] in
/-- **Torsion classes of `H¹(ℚ_S, T)` are killed by a power of `2`.** PROVED. -/
theorem exists_two_pow_of_torsion (z : HGlob E fam hN x 1)
    (hz : z ∈ Submodule.torsion ℤ (HGlob E fam hN x 1)) : ∃ k : ℕ, (2 ^ k : ℕ) • z = 0 := by
  obtain ⟨⟨r, hr⟩, hrz⟩ := (Submodule.mem_torsion_iff z).1 hz
  have hr0 : r ≠ 0 := nonZeroDivisors.ne_zero hr
  have hrz' : r • z = 0 := hrz
  have hm : r.natAbs • z = 0 := by
    rcases Int.natAbs_eq r with h | h
    · rw [← natCast_zsmul, ← h]; exact hrz'
    · have : ((r.natAbs : ℤ)) = -r := by omega
      rw [← natCast_zsmul, this, neg_smul, hrz', neg_zero]
  obtain ⟨k, u, hu, hku⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.2 hr0)
  refine ⟨k, Subtype.ext (funext fun i => ?_)⟩
  set v := ((2 ^ k : ℕ) • z).1 i
  have h1 : u • v = 0 := by
    have := congrArg (fun w : HGlob E fam hN x 1 => w.1 i) hm
    change (r.natAbs • z).1 i = 0 at this
    rw [hku, mul_comm, mul_smul] at this
    exact this
  have h2 : (2 ^ i : ℕ) • v = 0 := by
    have := two_pow_smul_H E fam hN x i 1 v
    exact_mod_cast this
  have hd : addOrderOf v ∣ Nat.gcd u (2 ^ i) :=
    Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero h1) (addOrderOf_dvd_of_nsmul_eq_zero h2)
  have hcop : Nat.Coprime u (2 ^ i) := (Nat.coprime_two_right.2 hu).pow_right i
  rw [hcop.gcd_eq_one, Nat.dvd_one] at hd
  have := addOrderOf_nsmul_eq_zero v
  rw [hd, one_smul] at this
  exact this

/-- **`2^{k}`-torsion is `2^a`-torsion**, `a = #E^h(ℚ)[2^∞]`. PROVED. -/
theorem mem_range_deltaLim_card [Finite (H0Dloc E fam hN x placeTwo)] (z : HGlob E fam hN x 1)
    (hz : z ∈ Submodule.torsion ℤ (HGlob E fam hN x 1)) :
    ∃ y, deltaLim E fam hN x (Nat.card (H0D E fam hN x)) y = z := by
  set a := Nat.card (H0D E fam hN x)
  obtain ⟨k, hk⟩ := exists_two_pow_of_torsion E fam hN x z hz
  obtain ⟨y, rfl⟩ := mem_range_deltaLim_of_two_pow E fam hN x k z hk
  apply mem_range_deltaLim_of_two_pow E fam hN x a
  rw [← map_nsmul]
  have : (2 ^ a : ℕ) • y = 0 := by
    apply ev0_injective (G := GKS ℚ (familyPlaces fam)) (posCM E fam hN x k)
    rw [map_nsmul, map_zero]
    apply cpt_injective E fam hN x k
    rw [cpt_nsmul, cpt_zero]
    exact two_pow_card_smul_H0D E fam hN x _ (cpt_ev0_mem E fam hN x k y)
  rw [this, map_zero]

/-! ### `H⁰(G_{ℚ,S}, M_{2,a}) ≅ E^h(ℚ)[2^∞]` and the headline -/

/-- `H⁰(G_{ℚ,S}, M_{2,j}) → E^h(ℚ)[2^∞]`, `y ↦ cpt(ev0 y)`. -/
def h0ToH0D (j : ℕ) : (KG (familyPlaces fam) (posCM E fam hN x j)).homology 0 →ₗ[ℤ] H0D E fam hN x :=
  addToLin (AddMonoidHom.mk' (fun y => (⟨cpt E fam hN x j (ev0 (G := GKS ℚ (familyPlaces fam))
    (posCM E fam hN x j) y), cpt_ev0_mem E fam hN x j y⟩ : H0D E fam hN x)) (fun y y' =>
      Subtype.ext (by
        change cpt E fam hN x j (ev0 _ (y + y')) =
          cpt E fam hN x j (ev0 _ y) + cpt E fam hN x j (ev0 _ y')
        rw [map_add]
        exact congrArg Subtype.val (map_add (centralCollapse E fam hN x j) _ _))))

omit [E.IsElliptic] [HasFullTwoTorsion ℚ (familyPlaces fam) E] in
theorem h0ToH0D_bijective [Finite (H0Dloc E fam hN x placeTwo)] :
    Function.Bijective (h0ToH0D E fam hN x (Nat.card (H0D E fam hN x))) := by
  set a := Nat.card (H0D E fam hN x)
  refine ⟨fun y y' h => ?_, fun P => ?_⟩
  · have h' : cpt E fam hN x a (ev0 _ y) = cpt E fam hN x a (ev0 _ y') :=
      congrArg (fun P : H0D E fam hN x => (P : Pts E fam)) h
    exact ev0_injective (G := GKS ℚ (familyPlaces fam)) _ (cpt_injective E fam hN x a h')
  · obtain ⟨P, hP⟩ := P
    have hPa := two_pow_card_smul_H0D E fam hN x P hP
    let L : Lev ℚ (familyPlaces fam) E a := ⟨P, by
      refine (Submodule.mem_torsionBy_iff (R := ℤ) _ _).2 ?_
      change ((2 ^ a : ℕ) : ℤ) • P = 0
      rw [natCast_zsmul]; exact hPa⟩
    let m : posCM E fam hN x a := (centralCollapse E fam hN x a).symm L
    have hm : cpt E fam hN x a m = P := cpt_symm E fam hN x a L
    have hinv : ∀ σ : GKS ℚ (familyPlaces fam), σ • m = m := by
      intro σ
      apply cpt_injective E fam hN x a
      rw [cpt_smul, hm]
      exact (AddSubgroup.mem_iInf.1 hP.2) σ
    obtain ⟨y, hy⟩ := exists_ev0 (G := GKS ℚ (familyPlaces fam)) (posCM E fam hN x a) m hinv
    refine ⟨y, Subtype.ext ?_⟩
    change cpt E fam hN x a (ev0 _ y) = P
    rw [hy, hm]

/-- **`ℓ (H¹(ℚ_S, T))_tors = ℓ E^h(ℚ)[2^∞]`** (tex 7648–7651): lane F's leaf
`GlobalH1TorsionLength`. PROVED from `[E.IsElliptic]`, `[HasFullTwoTorsion ℚ S E]` and the
finiteness of `E^h(ℚ₂)[2^∞]`. -/
theorem globalH1TorsionLength_proof [Finite (H0Dloc E fam hN x placeTwo)] :
    GlobalH1TorsionLength E fam hN x := by
  set a := Nat.card (H0D E fam hN x)
  let δ' : (KG (familyPlaces fam) (posCM E fam hN x a)).homology 0 →ₗ[ℤ]
      Submodule.torsion ℤ (HGlob E fam hN x 1) :=
    LinearMap.codRestrict _ (addToLin (deltaLim E fam hN x a))
      (deltaLim_mem_torsion E fam hN x a)
  have hδ : Function.Bijective δ' := by
    refine ⟨fun y y' h => deltaLim_injective E fam hN x a
      (congrArg (fun w : Submodule.torsion ℤ (HGlob E fam hN x 1) => (w : HGlob E fam hN x 1)) h),
      fun z => ?_⟩
    obtain ⟨y, hy⟩ := mem_range_deltaLim_card E fam hN x z.1 z.2
    exact ⟨y, Subtype.ext hy⟩
  unfold GlobalH1TorsionLength gTors gG
  rw [← (LinearEquiv.ofBijective δ' hδ).length_eq,
    (LinearEquiv.ofBijective _ (h0ToH0D_bijective E fam hN x)).length_eq]

/-- **`ℓ (H¹(ℚ_S, T))_tors` is finite.** PROVED. -/
theorem gTors_ne_top [Finite (H0Dloc E fam hN x placeTwo)] : gTors E fam hN x ≠ ⊤ := by
  rw [globalH1TorsionLength_proof E fam hN x]
  have := finite_H0D_of_loc E fam hN x
  exact length_ne_top_of_finite _

end Counting

end ZInQ.Manuscript.MsAppELengths
