import ZInQKernel.Contrib.OneProof.K16LocalConeLevelCycTrans
import ZInQKernel.Contrib.OneProof.K16LocalConeLevelLamAlgebra

/-!
# K16 local cones at finite level: the `Λ`-linear identification

Setting of `K16LocalConeLevelCyc`: `D` profinite, `I ⊴ D` with `HasTwoAdicFrobenius N' F`,
`N : DiscMod D` with trivial `I`-action and coordinates `eN : N ≃+ (ι → ZMod (2 ^ n))`,
`P : DiscMod (D ⧸ I)` finite free over `ℤ` with `eP : P ≃+ ℤ[Γ_n]`, and
`W(M) = subgroupCoh I 1 M`. Notation: `Λ = cycIwasawaRing`.

## The `Λ`-module structure on `W(N ⊗ P)`
Besides its `D ⧸ I`-structure, `P ≅ ℤ[Γ_n]` carries the commuting right multiplications `[g]`,
`g ∈ Γ_n`, as endomorphisms of discrete `D ⧸ I`-modules. They are an input
`rmul : Γ_n → (P ⟶ P)` with `hrmul : eP (rmul g p) = eP p * [g]`; `deckRightMul` constructs them
when the Galois action on `P` is the inverse deck action (`IsIntInverseDeckAction`).

* `levelGroupAct rmul g = W(N ⊗ rmul g)`: functoriality of `subgroupCoh I 1 (levelTwist I − N)`
  applied to `tensMapRight N (infl (rmul g))`.
* `levelLamSmul rmul l x = Σ_g (proj_n l)_g.val • W(N ⊗ rmul g) x`: the action of `l ∈ Λ`
  through `Λ → ℤ/2ⁿ[Γ_n]`, defined from the maps `[g]` alone.
* `levelLamModule …`: the `Λ`-module structure on `W(N ⊗ P)` whose scalar multiplication is
  `levelLamSmul` (a definition, not an instance; the module axioms are transported along the
  injective map `levelCycEquiv`, which needs `TensIsoNaturalRight I N (rmul g)` for every `g`).
  `levelLamModule_smul` records that the scalar multiplication is `levelLamSmul` by definition.

## Results
* **L1** `levelCycEquiv_groupAct`: `levelCycEquiv (W(N ⊗ [g]) x) = [g] · levelCycEquiv x`.
  `levelCycEquiv_lamSmul`: `levelCycEquiv (l • x) = l • levelCycEquiv x`.
  `levelCycLinEquiv : W(N ⊗ P) ≃ₗ[Λ] cycConeLevel ι n`, with the same underlying map as
  `levelCycEquiv`.
* **L2** `levelFrobSubLin`: `Φ - 1` on `W(N ⊗ P)` is `Λ`-linear; `levelCycLinEquiv_frob_sub`,
  `levelCycLinEquiv_comp_frobSub`: it corresponds to `-cycConeN b Fr σ n`. `levelCycKerLinEquiv`:
  `ker(Φ - 1) ≃ₗ[Λ] ker (cycConeN b Fr σ n)`. `levelCycCokerLinEquiv`:
  `W(N ⊗ P) ⧸ range(Φ - 1) ≃ₗ[Λ] cokFam (cycConeN b Fr σ) n`. These are the per-place targets of
  `eOne`/`eTwo` in `K16ConeData.ofEtaleCyc`. `*_cycFrobUnit`: the case `σ = cycFrobUnit q hq`.
* `levelGroupAct_frob_comm`: `Φ` commutes with every `W(N ⊗ [g])` (naturality of the
  `D ⧸ I`-action), with no hypothesis.
-/

universe u

noncomputable section

namespace ZInQ.Contrib.K16LocalCone

open CategoryTheory Limits TensorProduct ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.HochschildSerre ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.ProcyclicCohomology
  ZInQ.Contrib.TwistedCoefficients ZInQ.Contrib.TwoAdicCohomology
  ZInQ.Manuscript.RC.IwasawaLimit

section Deck

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Right multiplication by `[g]` on `P ≅ ℤ[Γ_n]`** as an endomorphism of discrete
`G`-modules, when `G` acts on `P` by the inverse deck action (left multiplication by
`[γ h]⁻¹`); right and left multiplications commute. -/
def deckRightMul (n : ℕ) (P : DiscMod G) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (γ : G → CycGroup n)
    (hdeck : IsIntInverseDeckAction n (fun g y => eP ((P.obj.ρ g).asHom.hom (eP.symm y))) γ)
    (g : CycGroup n) : P ⟶ P :=
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom
        { toFun := fun p => eP.symm (eP p * MonoidAlgebra.single g 1)
          map_zero' := by rw [map_zero, zero_mul, map_zero]
          map_add' := fun p p' => by rw [map_add, add_mul, map_add] }
      comm := fun h => by
        ext p
        change eP.symm (eP ((P.obj.ρ h).asHom.hom p) * MonoidAlgebra.single g 1) =
          (P.obj.ρ h).asHom.hom (eP.symm (eP p * MonoidAlgebra.single g 1))
        apply eP.injective
        have h1 : eP ((P.obj.ρ h).asHom.hom (eP.symm (eP p))) =
            MonoidAlgebra.single (γ h)⁻¹ 1 * eP p := hdeck h (eP p)
        have h2 : eP ((P.obj.ρ h).asHom.hom (eP.symm (eP p * MonoidAlgebra.single g 1))) =
            MonoidAlgebra.single (γ h)⁻¹ 1 * (eP p * MonoidAlgebra.single g 1) :=
          hdeck h (eP p * MonoidAlgebra.single g 1)
        rw [AddEquiv.symm_apply_apply] at h1
        rw [AddEquiv.apply_symm_apply, h1, h2, mul_assoc] }

omit [IsTopologicalGroup G] in
theorem deckRightMul_spec (n : ℕ) (P : DiscMod G) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (γ : G → CycGroup n)
    (hdeck : IsIntInverseDeckAction n (fun g y => eP ((P.obj.ρ g).asHom.hom (eP.symm y))) γ)
    (g : CycGroup n) (p : P.obj.V) :
    eP ((deckRightMul n P eP γ hdeck g).hom.hom.hom p) = eP p * MonoidAlgebra.single g 1 :=
  eP.apply_symm_apply _

end Deck

section Act

variable {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  [TotallyDisconnectedSpace D] [T2Space D] (I : Subgroup D) [I.Normal]
  (P : DiscMod (D ⧸ I)) (n : ℕ)

/-- **The action of `[g]` on `W(N ⊗ P)`**: `W(N ⊗ rmul g)`, the functoriality of
`subgroupCoh I 1 (levelTwist I − N)` along the endomorphism `rmul g` of `P`. -/
def levelGroupAct (N : DiscMod D) (rmul : CycGroup n → (P ⟶ P)) (g : CycGroup n) :
    (subgroupCoh I 1 (levelTwist I P N)).obj.V →+ (subgroupCoh I 1 (levelTwist I P N)).obj.V :=
  ((subgroupCohFunctor I 1).map (tensMapRight N ((inflationFunctor I).map (rmul g)))).hom.hom.hom

/-- **The action of `Λ` on `W(N ⊗ P)`**, through `Λ → ℤ/2ⁿ[Γ_n]` and the maps `[g]`:
`l • x = Σ_g (proj_n l)_g.val • W(N ⊗ [g]) x`. -/
def levelLamSmul (N : DiscMod D) (rmul : CycGroup n → (P ⟶ P)) (l : cycIwasawaRing)
    (x : (subgroupCoh I 1 (levelTwist I P N)).obj.V) : (subgroupCoh I 1 (levelTwist I P N)).obj.V :=
  (seqRingLimProj cycTransition n l).coeff.sum fun g c => c.val • levelGroupAct I P n N rmul g x

omit [CompactSpace D] [TotallyDisconnectedSpace D] [T2Space D] in
/-- **`Φ` commutes with `[g]`**: every `W(N ⊗ [g])` commutes with the action of `D ⧸ I`
(it is a morphism of discrete `D ⧸ I`-modules); in particular with `Φ - 1`. -/
theorem levelGroupAct_frob_comm (N : DiscMod D) (rmul : CycGroup n → (P ⟶ P)) (g : CycGroup n)
    (Φ : D ⧸ I) (x : (subgroupCoh I 1 (levelTwist I P N)).obj.V) :
    ((frobSub (D ⧸ I) Φ).app (subgroupCoh I 1 (levelTwist I P N))).hom
        (levelGroupAct I P n N rmul g x) =
      levelGroupAct I P n N rmul g
        (((frobSub (D ⧸ I) Φ).app (subgroupCoh I 1 (levelTwist I P N))).hom x) := by
  rw [frobSub_app_apply, frobSub_app_apply, map_sub]
  congr 1
  exact (hom_ρ_apply ((subgroupCohFunctor I 1).map
    (tensMapRight N ((inflationFunctor I).map (rmul g)))).hom Φ x).symm

end Act

section Abstract

variable {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  [TotallyDisconnectedSpace D] [T2Space D] (I : Subgroup D) [I.Normal]
  (P : DiscMod (D ⧸ I)) [Module.Free ℤ P.obj.V] [Module.Finite ℤ P.obj.V]
  {ι : Type} (n : ℕ)

/-- **L1, group elements**: under `TensIsoNaturalRight I N (rmul g)`, `levelCycEquiv` carries
`W(N ⊗ [g])` to multiplication by `[g]` in each coordinate. -/
theorem levelCycEquiv_groupAct {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    (N : DiscMod D) (htriv : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (rmul : CycGroup n → (P ⟶ P))
    (hrmul : ∀ g p, eP ((rmul g).hom.hom.hom p) = eP p * MonoidAlgebra.single g 1)
    (g : CycGroup n) (hT : TensIsoNaturalRight I N (rmul g))
    (x : (subgroupCoh I 1 (levelTwist I P N)).obj.V) :
    levelCycEquiv I P n hq N htriv eN eP (levelGroupAct I P n N rmul g x) =
      fun i => MonoidAlgebra.single g 1 * levelCycEquiv I P n hq N htriv eN eP x i := by
  simp only [levelCycEquiv, AddEquiv.trans_apply]
  rw [levelCohEquiv_apply, levelCohEquiv_apply]
  have h1 : (subgroupCohTensIsoN I P 1 N).hom.hom.hom.hom (levelGroupAct I P n N rmul g x) =
      TensorProduct.map LinearMap.id (rmul g).hom.hom.hom.toIntLinearMap
        ((subgroupCohTensIsoN I P 1 N).hom.hom.hom.hom x) := hT x
  rw [h1]
  refine (congrArg (cycTensEquiv n eN eP) (tens_map_id_comm _ _ _)).trans ?_
  exact cycTensEquiv_rightMul n eN eP _ g (hrmul g) _

/-- **L1, scalars**: `levelCycEquiv (levelLamSmul l x) = l • levelCycEquiv x`. -/
theorem levelCycEquiv_lamSmul {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    (N : DiscMod D) (htriv : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (rmul : CycGroup n → (P ⟶ P))
    (hrmul : ∀ g p, eP ((rmul g).hom.hom.hom p) = eP p * MonoidAlgebra.single g 1)
    (hT : ∀ g, TensIsoNaturalRight I N (rmul g)) (l : cycIwasawaRing)
    (x : (subgroupCoh I 1 (levelTwist I P N)).obj.V) :
    levelCycEquiv I P n hq N htriv eN eP (levelLamSmul I P n N rmul l x) =
      l • levelCycEquiv I P n hq N htriv eN eP x := by
  rw [levelLamSmul, map_finsuppSum, cycConeLevel_smul_eq_sum]
  refine Finsupp.sum_congr fun g _ => ?_
  rw [map_nsmul, levelCycEquiv_groupAct I P n hq N htriv eN eP rmul hrmul g (hT g) x]

/-- **The `Λ`-module structure on `W(N ⊗ P)`**: scalar multiplication `levelLamSmul` (through
the maps `W(N ⊗ [g])`); the axioms are transported along the injective `levelCycEquiv`. -/
@[instance_reducible]
def levelLamModule {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    (N : DiscMod D) (htriv : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (rmul : CycGroup n → (P ⟶ P))
    (hrmul : ∀ g p, eP ((rmul g).hom.hom.hom p) = eP p * MonoidAlgebra.single g 1)
    (hT : ∀ g, TensIsoNaturalRight I N (rmul g)) :
    Module cycIwasawaRing (subgroupCoh I 1 (levelTwist I P N)).obj.V :=
  letI : SMul cycIwasawaRing (subgroupCoh I 1 (levelTwist I P N)).obj.V :=
    ⟨levelLamSmul I P n N rmul⟩
  Function.Injective.module cycIwasawaRing (levelCycEquiv I P n hq N htriv eN eP).toAddMonoidHom
    (levelCycEquiv I P n hq N htriv eN eP).injective
    (levelCycEquiv_lamSmul I P n hq N htriv eN eP rmul hrmul hT)

/-- The scalar multiplication of `levelLamModule` is `levelLamSmul`, by definition. -/
theorem levelLamModule_smul {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    (N : DiscMod D) (htriv : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (rmul : CycGroup n → (P ⟶ P))
    (hrmul : ∀ g p, eP ((rmul g).hom.hom.hom p) = eP p * MonoidAlgebra.single g 1)
    (hT : ∀ g, TensIsoNaturalRight I N (rmul g)) (l : cycIwasawaRing)
    (x : (subgroupCoh I 1 (levelTwist I P N)).obj.V) :
    (letI := levelLamModule I P n hq N htriv eN eP rmul hrmul hT; l • x) =
      levelLamSmul I P n N rmul l x :=
  rfl

/-- **L1**: `levelCycEquiv` as a `Λ`-linear equivalence `W(N ⊗ P) ≃ₗ[Λ] cycConeLevel ι n`, for
`levelLamModule` on the source and lane L3's `cycLevelModule` (coordinatewise) on the target. -/
def levelCycLinEquiv {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    (N : DiscMod D) (htriv : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (rmul : CycGroup n → (P ⟶ P))
    (hrmul : ∀ g p, eP ((rmul g).hom.hom.hom p) = eP p * MonoidAlgebra.single g 1)
    (hT : ∀ g, TensIsoNaturalRight I N (rmul g)) :
    letI := levelLamModule I P n hq N htriv eN eP rmul hrmul hT
    (subgroupCoh I 1 (levelTwist I P N)).obj.V ≃ₗ[cycIwasawaRing] cycConeLevel ι n :=
  letI := levelLamModule I P n hq N htriv eN eP rmul hrmul hT
  (levelCycEquiv I P n hq N htriv eN eP).toLinearEquiv
    (levelCycEquiv_lamSmul I P n hq N htriv eN eP rmul hrmul hT)

theorem levelCycLinEquiv_apply {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    (N : DiscMod D) (htriv : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (rmul : CycGroup n → (P ⟶ P))
    (hrmul : ∀ g p, eP ((rmul g).hom.hom.hom p) = eP p * MonoidAlgebra.single g 1)
    (hT : ∀ g, TensIsoNaturalRight I N (rmul g))
    (x : (subgroupCoh I 1 (levelTwist I P N)).obj.V) :
    levelCycLinEquiv I P n hq N htriv eN eP rmul hrmul hT x =
      levelCycEquiv I P n hq N htriv eN eP x :=
  rfl

variable [Fintype ι] {W : Type} [AddCommGroup W] [Module ℤ_[2] W] [DecidableEq ι]
  (b : Module.Basis ι ℤ_[2] W) (Fr : W →ₗ[ℤ_[2]] W) (σ : cycIwasawaRingˣ)

/-- **L2, `Φ - 1` is `Λ`-linear** for `levelLamModule` (it corresponds to `-cycConeN`, which is
`Λ`-linear). Its underlying map is `(frobSub (D ⧸ I) Φ).app (W(N ⊗ P))`. -/
def levelFrobSubLin {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    (N : DiscMod D) (htriv : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (rmul : CycGroup n → (P ⟶ P))
    (hrmul : ∀ g p, eP ((rmul g).hom.hom.hom p) = eP p * MonoidAlgebra.single g 1)
    (hT : ∀ g, TensIsoNaturalRight I N (rmul g))
    (Φ : D) (q qinv : ℕ)
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (hqinv : ∀ m : N.obj.V, (qinv * q) • m = m)
    (hFr : ∀ m : N.obj.V, eN (qinv • (N.obj.ρ Φ).asHom.hom m) = (frModMatrix b Fr n).mulVec (eN m))
    (hP : ∀ p : P.obj.V, intToLevel n (eP ((P.obj.ρ (Φ : D ⧸ I)).asHom.hom p)) =
      seqRingLimProj cycTransition n ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        intToLevel n (eP p)) :
    letI := levelLamModule I P n hq N htriv eN eP rmul hrmul hT
    (subgroupCoh I 1 (levelTwist I P N)).obj.V →ₗ[cycIwasawaRing]
      (subgroupCoh I 1 (levelTwist I P N)).obj.V :=
  letI := levelLamModule I P n hq N htriv eN eP rmul hrmul hT
  { toFun := ((frobSub (D ⧸ I) (Φ : D ⧸ I)).app (subgroupCoh I 1 (levelTwist I P N))).hom
    map_add' := map_add _
    map_smul' := fun l x => by
      apply (levelCycEquiv I P n hq N htriv eN eP).injective
      have e1 := levelCycEquiv_frobSub I P n b Fr σ hq N htriv eN eP Φ q qinv htame hqinv hFr hP
        (levelLamSmul I P n N rmul l x)
      have e2 := levelCycEquiv_lamSmul I P n hq N htriv eN eP rmul hrmul hT l x
      have e3 := levelCycEquiv_lamSmul I P n hq N htriv eN eP rmul hrmul hT l
        (((frobSub (D ⧸ I) (Φ : D ⧸ I)).app (subgroupCoh I 1 (levelTwist I P N))).hom x)
      have e4 := levelCycEquiv_frobSub I P n b Fr σ hq N htriv eN eP Φ q qinv htame hqinv hFr hP x
      rw [e2] at e1
      rw [e4] at e3
      refine e1.trans (Eq.trans ?_ e3.symm)
      rw [smul_neg]
      exact congrArg Neg.neg (map_smul (cycConeN b Fr σ n) l _) }

theorem levelFrobSubLin_apply {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    (N : DiscMod D) (htriv : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (rmul : CycGroup n → (P ⟶ P))
    (hrmul : ∀ g p, eP ((rmul g).hom.hom.hom p) = eP p * MonoidAlgebra.single g 1)
    (hT : ∀ g, TensIsoNaturalRight I N (rmul g))
    (Φ : D) (q qinv : ℕ)
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (hqinv : ∀ m : N.obj.V, (qinv * q) • m = m)
    (hFr : ∀ m : N.obj.V, eN (qinv • (N.obj.ρ Φ).asHom.hom m) = (frModMatrix b Fr n).mulVec (eN m))
    (hP : ∀ p : P.obj.V, intToLevel n (eP ((P.obj.ρ (Φ : D ⧸ I)).asHom.hom p)) =
      seqRingLimProj cycTransition n ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        intToLevel n (eP p))
    (x : (subgroupCoh I 1 (levelTwist I P N)).obj.V) :
    levelFrobSubLin I P n b Fr σ hq N htriv eN eP rmul hrmul hT Φ q qinv htame hqinv hFr hP x =
      ((subgroupCoh I 1 (levelTwist I P N)).obj.ρ (Φ : D ⧸ I)).asHom.hom x - x :=
  rfl

/-- **L2, `Φ - 1 ↦ -cycConeN`, `Λ`-linearly**: `levelCycLinEquiv (Φx - x) = -cycConeN b Fr σ n
(levelCycLinEquiv x)`. -/
theorem levelCycLinEquiv_frob_sub {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    (N : DiscMod D) (htriv : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (rmul : CycGroup n → (P ⟶ P))
    (hrmul : ∀ g p, eP ((rmul g).hom.hom.hom p) = eP p * MonoidAlgebra.single g 1)
    (hT : ∀ g, TensIsoNaturalRight I N (rmul g))
    (Φ : D) (q qinv : ℕ)
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (hqinv : ∀ m : N.obj.V, (qinv * q) • m = m)
    (hFr : ∀ m : N.obj.V, eN (qinv • (N.obj.ρ Φ).asHom.hom m) = (frModMatrix b Fr n).mulVec (eN m))
    (hP : ∀ p : P.obj.V, intToLevel n (eP ((P.obj.ρ (Φ : D ⧸ I)).asHom.hom p)) =
      seqRingLimProj cycTransition n ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        intToLevel n (eP p))
    (x : (subgroupCoh I 1 (levelTwist I P N)).obj.V) :
    levelCycLinEquiv I P n hq N htriv eN eP rmul hrmul hT
        (levelFrobSubLin I P n b Fr σ hq N htriv eN eP rmul hrmul hT Φ q qinv htame hqinv hFr hP x) =
      -cycConeN b Fr σ n (levelCycLinEquiv I P n hq N htriv eN eP rmul hrmul hT x) :=
  levelCycEquiv_frobSub I P n b Fr σ hq N htriv eN eP Φ q qinv htame hqinv hFr hP x

/-- **L2, as an equality of `Λ`-linear maps**: `e ∘ (Φ - 1) = -cycConeN ∘ e`. -/
theorem levelCycLinEquiv_comp_frobSub {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    (N : DiscMod D) (htriv : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (rmul : CycGroup n → (P ⟶ P))
    (hrmul : ∀ g p, eP ((rmul g).hom.hom.hom p) = eP p * MonoidAlgebra.single g 1)
    (hT : ∀ g, TensIsoNaturalRight I N (rmul g))
    (Φ : D) (q qinv : ℕ)
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (hqinv : ∀ m : N.obj.V, (qinv * q) • m = m)
    (hFr : ∀ m : N.obj.V, eN (qinv • (N.obj.ρ Φ).asHom.hom m) = (frModMatrix b Fr n).mulVec (eN m))
    (hP : ∀ p : P.obj.V, intToLevel n (eP ((P.obj.ρ (Φ : D ⧸ I)).asHom.hom p)) =
      seqRingLimProj cycTransition n ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        intToLevel n (eP p)) :
    letI := levelLamModule I P n hq N htriv eN eP rmul hrmul hT
    (levelCycLinEquiv I P n hq N htriv eN eP rmul hrmul hT).toLinearMap ∘ₗ
        (levelFrobSubLin I P n b Fr σ hq N htriv eN eP rmul hrmul hT Φ q qinv htame hqinv hFr hP) =
      -(cycConeN b Fr σ n) ∘ₗ (levelCycLinEquiv I P n hq N htriv eN eP rmul hrmul hT).toLinearMap :=
  letI := levelLamModule I P n hq N htriv eN eP rmul hrmul hT
  LinearMap.ext (levelCycLinEquiv_frob_sub I P n b Fr σ hq N htriv eN eP rmul hrmul hT Φ q qinv htame
    hqinv hFr hP)

/-- **L2, kernel**: `ker(Φ - 1 | W(N ⊗ P)) ≃ₗ[Λ] ker (cycConeN b Fr σ n)`. -/
def levelCycKerLinEquiv {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    (N : DiscMod D) (htriv : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (rmul : CycGroup n → (P ⟶ P))
    (hrmul : ∀ g p, eP ((rmul g).hom.hom.hom p) = eP p * MonoidAlgebra.single g 1)
    (hT : ∀ g, TensIsoNaturalRight I N (rmul g))
    (Φ : D) (q qinv : ℕ)
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (hqinv : ∀ m : N.obj.V, (qinv * q) • m = m)
    (hFr : ∀ m : N.obj.V, eN (qinv • (N.obj.ρ Φ).asHom.hom m) = (frModMatrix b Fr n).mulVec (eN m))
    (hP : ∀ p : P.obj.V, intToLevel n (eP ((P.obj.ρ (Φ : D ⧸ I)).asHom.hom p)) =
      seqRingLimProj cycTransition n ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        intToLevel n (eP p)) :
    letI := levelLamModule I P n hq N htriv eN eP rmul hrmul hT
    LinearMap.ker (levelFrobSubLin I P n b Fr σ hq N htriv eN eP rmul hrmul hT Φ q qinv htame
        hqinv hFr hP) ≃ₗ[cycIwasawaRing] LinearMap.ker (cycConeN b Fr σ n) :=
  letI := levelLamModule I P n hq N htriv eN eP rmul hrmul hT
  kerLinEquivOfConjNeg (levelCycLinEquiv I P n hq N htriv eN eP rmul hrmul hT)
    (levelFrobSubLin I P n b Fr σ hq N htriv eN eP rmul hrmul hT Φ q qinv htame hqinv hFr hP)
    (cycConeN b Fr σ n)
    (levelCycEquiv_frobSub I P n b Fr σ hq N htriv eN eP Φ q qinv htame hqinv hFr hP)

theorem levelCycKerLinEquiv_apply {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    (N : DiscMod D) (htriv : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (rmul : CycGroup n → (P ⟶ P))
    (hrmul : ∀ g p, eP ((rmul g).hom.hom.hom p) = eP p * MonoidAlgebra.single g 1)
    (hT : ∀ g, TensIsoNaturalRight I N (rmul g))
    (Φ : D) (q qinv : ℕ)
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (hqinv : ∀ m : N.obj.V, (qinv * q) • m = m)
    (hFr : ∀ m : N.obj.V, eN (qinv • (N.obj.ρ Φ).asHom.hom m) = (frModMatrix b Fr n).mulVec (eN m))
    (hP : ∀ p : P.obj.V, intToLevel n (eP ((P.obj.ρ (Φ : D ⧸ I)).asHom.hom p)) =
      seqRingLimProj cycTransition n ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        intToLevel n (eP p))
    (x : letI := levelLamModule I P n hq N htriv eN eP rmul hrmul hT
      LinearMap.ker (levelFrobSubLin I P n b Fr σ hq N htriv eN eP rmul hrmul hT Φ q qinv htame
        hqinv hFr hP)) :
    ((levelCycKerLinEquiv I P n b Fr σ hq N htriv eN eP rmul hrmul hT Φ q qinv htame hqinv hFr hP
        x : LinearMap.ker (cycConeN b Fr σ n)) : cycConeLevel ι n) =
      levelCycEquiv I P n hq N htriv eN eP x.1 :=
  rfl

/-- **L2, cokernel**: `W(N ⊗ P) ⧸ range(Φ - 1) ≃ₗ[Λ] cokFam (cycConeN b Fr σ) n`. -/
def levelCycCokerLinEquiv {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    (N : DiscMod D) (htriv : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (rmul : CycGroup n → (P ⟶ P))
    (hrmul : ∀ g p, eP ((rmul g).hom.hom.hom p) = eP p * MonoidAlgebra.single g 1)
    (hT : ∀ g, TensIsoNaturalRight I N (rmul g))
    (Φ : D) (q qinv : ℕ)
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (hqinv : ∀ m : N.obj.V, (qinv * q) • m = m)
    (hFr : ∀ m : N.obj.V, eN (qinv • (N.obj.ρ Φ).asHom.hom m) = (frModMatrix b Fr n).mulVec (eN m))
    (hP : ∀ p : P.obj.V, intToLevel n (eP ((P.obj.ρ (Φ : D ⧸ I)).asHom.hom p)) =
      seqRingLimProj cycTransition n ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        intToLevel n (eP p)) :
    letI := levelLamModule I P n hq N htriv eN eP rmul hrmul hT
    ((subgroupCoh I 1 (levelTwist I P N)).obj.V ⧸
        LinearMap.range (levelFrobSubLin I P n b Fr σ hq N htriv eN eP rmul hrmul hT Φ q qinv
          htame hqinv hFr hP)) ≃ₗ[cycIwasawaRing] cokFam (cycConeN b Fr σ) n :=
  letI := levelLamModule I P n hq N htriv eN eP rmul hrmul hT
  cokerLinEquivOfConjNeg (levelCycLinEquiv I P n hq N htriv eN eP rmul hrmul hT)
    (levelFrobSubLin I P n b Fr σ hq N htriv eN eP rmul hrmul hT Φ q qinv htame hqinv hFr hP)
    (cycConeN b Fr σ n)
    (levelCycEquiv_frobSub I P n b Fr σ hq N htriv eN eP Φ q qinv htame hqinv hFr hP)

theorem levelCycCokerLinEquiv_mk {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    (N : DiscMod D) (htriv : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : P.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (rmul : CycGroup n → (P ⟶ P))
    (hrmul : ∀ g p, eP ((rmul g).hom.hom.hom p) = eP p * MonoidAlgebra.single g 1)
    (hT : ∀ g, TensIsoNaturalRight I N (rmul g))
    (Φ : D) (q qinv : ℕ)
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (hqinv : ∀ m : N.obj.V, (qinv * q) • m = m)
    (hFr : ∀ m : N.obj.V, eN (qinv • (N.obj.ρ Φ).asHom.hom m) = (frModMatrix b Fr n).mulVec (eN m))
    (hP : ∀ p : P.obj.V, intToLevel n (eP ((P.obj.ρ (Φ : D ⧸ I)).asHom.hom p)) =
      seqRingLimProj cycTransition n ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        intToLevel n (eP p))
    (x : (subgroupCoh I 1 (levelTwist I P N)).obj.V) :
    levelCycCokerLinEquiv I P n b Fr σ hq N htriv eN eP rmul hrmul hT Φ q qinv htame hqinv hFr hP
        (letI := levelLamModule I P n hq N htriv eN eP rmul hrmul hT; Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (levelCycEquiv I P n hq N htriv eN eP x) :=
  rfl

end Abstract

end ZInQ.Contrib.K16LocalCone
