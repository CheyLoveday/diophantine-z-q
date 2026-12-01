import ZInQKernel.Contrib.OneProof.Ms2AppE.CentralModelTower
import ZInQKernel.Contrib.OneProof.Ms2AppE.CentralModelBridge
import ZInQKernel.Contrib.OneProof.Ms2AppE.CentralModelSmith

/-!
# A finite free `ℤ₂`-model of the central positive complex: `CentralPosModelExists`

Manuscript App. E, Proposition `ex:app-even-scalar` and its proof (tex 7367–7426: perfection and
coefficient change), the residual positive complex (tex 7429–7518) and (E.4a) (tex 7572–7589:
"Let `d_1, …, d_r` be the nonzero Smith entries of a finite free model of `C⁺_x ⊗ R`"), at the
centre (tex 7653–7658, 7777: "The central rational positive complex has only rank-two `H¹`").

## Route

1. `centralPosTower_perfect` (`CentralModelTower.lean`): compatible minimal finite free models
   `F_n` of the positive complexes `C⁺_{2,n+1}` over `ℤ/2^{n+1}`, with exactly compatible
   comparison quasi-isomorphisms `φ_n` (perfection, from the printed leaf
   `MilneADT_I_4_10_rat`; the group-ring models over `(ℤ/2^i)[Γ_2]` are scalar since `Γ_2 = 1`).
2. The model matrices lift to one complex `F` of finite free `ℤ₂`-modules
   (`exists_lift_matrices`, `ℤ₂ = lim ℤ/2^{n+1}`).
3. For `q = 1, 2`: `H^q(C_h⁺) = lim_i H^q(C⁺_{2,i})` (`PosH q`) is identified with
   `lim_n H^q(F_n)` through the `φ_n` (`homSubquot`, `cmpEquiv`; the positive complexes over
   `ℤ/2^{n+1}` and over `ℤ` have the same cochains and differentials, `posCx_d_zero/one/two`),
   and `lim_n H^q(F ⊗ ℤ/2^{n+1}) = H^q(F)` (`mhLimEquiv`). So `PosH q ≅ H^q(F)`, a finitely
   generated `ℤ₂`-module (`posH_equiv_MH` here; its specializations `posH_one_equiv`,
   `posH_two_equiv` in `CentralModelFinal.lean`).
4. The elementary divisor theorem over `ℤ₂` (`CentralModelSmith.lean`) puts `H¹(F)`, `H²(F)` in
   Smith shape once the ranks are known.

## The remaining input (named, not asserted)

* `CentralRationalRankTwo` — tex 7777: the central rational positive complex has only rank-two
  `H¹`: `H¹(C_h⁺)/tors ≅ ℤ₂²` and `H²(C_h⁺)` is torsion. The manuscript derives it from
  corank-zero duality and the finiteness of `Ш` at `L_*(h) ≠ 0` (tex 7777–7782,
  Lemma `lem:forward-rank`); this is not in the tree.

## Results

* this file: `contCochains_d_eq`, `posCx_d_zero/one/two`, `cmpMap_bijective`, `cmpMap_compat`,
  `posHSubquot`, `posH_equiv_MH`; PROVED;
* `CentralModelFinal.lean`: `centralPos_limitModel` and `centralPosModelExists_of_rank` —
  **`CentralPosModelExists E fam hN x`** from the printed leaf `MilneADT_I_4_10_rat`, the tree's
  class `HasFullTwoTorsion` and `CentralRationalRankTwo`. PROVED.

Kinds: definitions and PROVED (from the printed leaf, the class and the named rank input).
-/

noncomputable section

namespace ZInQ.Manuscript.Ms2AppE.CentralModel

open CategoryTheory NumberField IsDedekindDomain Matrix ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.AppEK1
  ZInQ.Manuscript.AppEK1 ZInQ.Manuscript.MsAppELengths ZInQ.Contrib.MsAppEPerfect
  ZInQ.Manuscript.RC.Limits ZInQ.Contrib.CloudB3RC53.PairedFunctional
  ZInQ.Contrib.CloudB3RC53.SelmerDuality

/-! ### The positive complex over `ℤ/2^{n+1}` and over `ℤ` have the same differentials -/

section Scalars

section Cochains

variable {k : Type} [CommRing k] {G : Type} [Group G]
  {M : Type} [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M]

/-- The inhomogeneous differential does not see the coefficient ring (the signs `(-1)^j` act
through `ℤ`). PROVED. -/
theorem inhom_d_apply_eq (n : ℕ) (F : (Fin n → G) → M) (g : Fin (n + 1) → G) :
    (inhomogeneousCochains.d (rep k G M) n).hom F g =
      (inhomogeneousCochains.d (rep ℤ G M) n).hom F g := by
  refine (inhomogeneousCochains.d_hom_apply (rep k G M) n F g).trans
    (Eq.trans ?_ (inhomogeneousCochains.d_hom_apply (rep ℤ G M) n F g).symm)
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have key : ∀ (p : ℕ) (m : M), ((-1 : k) ^ p) • m = ((-1 : ℤ) ^ p) • m := fun p m => by
    rw [← Int.cast_smul_eq_zsmul k]
    push_cast
    rfl
  exact key _ _

variable [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace M] [DiscreteTopology M] [ContinuousAdd M] [ContinuousSMul G M]

/-- Continuous cochains over `k` and over `ℤ`: the same differential. PROVED. -/
theorem contCochains_d_eq (n : ℕ) (f : (contCochains k G M).X n) :
    (((contCochains k G M).d n (n + 1)).hom f : (contCochains k G M).X (n + 1)) =
      ((contCochains ℤ G M).d n (n + 1)).hom f := by
  apply Subtype.ext
  funext g
  simp only [contCochains, SubCx.toCx, CochainComplex.of_d, SubCx.dRes, contSubCx]
  exact inhom_d_apply_eq (k := k) (G := G) (M := M) n f.1 g

end Cochains

variable (S : Set (HeightOneSpectrum (𝓞 ℚ)))
  {k : Type} [CommRing k] (M : Type) [AddCommGroup M] [Module k M] [DistribMulAction (GKS ℚ S) M]
  [SMulCommClass (GKS ℚ S) k M] [TopologicalSpace M] [DiscreteTopology M] [ContinuousAdd M]
  [ContinuousSMul (GKS ℚ S) M]

theorem posCx_d_zero (v : (posCx k S M).X 0) :
    ((posCx k S M).d 0 1 rfl v : (posCx k S M).X 1) = (posCx ℤ S M).d 0 1 rfl v := by
  obtain ⟨a, u, y⟩ := v
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · exact contCochains_d_eq (k := k) (G := GKS ℚ S) (M := M) 0 a
  · rfl

theorem posCx_d_one (v : (posCx k S M).X 1) :
    ((posCx k S M).d 1 2 rfl v : (posCx k S M).X 2) = (posCx ℤ S M).d 1 2 rfl v := by
  obtain ⟨a, u, y⟩ := v
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · exact contCochains_d_eq (k := k) (G := GKS ℚ S) (M := M) 1 a
  · change (posData k S M).res.f 1 1 rfl a - (posData k S M).ι.f 1 1 rfl u -
        (posData k S M).L.d 0 1 rfl y =
      (posData ℤ S M).res.f 1 1 rfl a - (posData ℤ S M).ι.f 1 1 rfl u -
        (posData ℤ S M).L.d 0 1 rfl y
    have h2 : ((posData k S M).L.d 0 1 rfl y : (posData k S M).L.X 1) =
        (posData ℤ S M).L.d 0 1 rfl y := by
      funext w
      exact contCochains_d_eq (k := k) (G := GR) (M := ResMod (realLocMap S) M) 0 (y w)
    rw [h2]
    rfl

theorem posCx_d_two (v : (posCx k S M).X 2) :
    ((posCx k S M).d 2 3 rfl v : (posCx k S M).X 3) = (posCx ℤ S M).d 2 3 rfl v := by
  obtain ⟨a, u, y⟩ := v
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · exact contCochains_d_eq (k := k) (G := GKS ℚ S) (M := M) 2 a
  · change (posData k S M).res.f 2 2 rfl a - (posData k S M).ι.f 2 2 rfl u -
        (posData k S M).L.d 1 2 rfl y =
      (posData ℤ S M).res.f 2 2 rfl a - (posData ℤ S M).ι.f 2 2 rfl u -
        (posData ℤ S M).L.d 1 2 rfl y
    have h2 : ((posData k S M).L.d 1 2 rfl y : (posData k S M).L.X 2) =
        (posData ℤ S M).L.d 1 2 rfl y := by
      funext w
      exact contCochains_d_eq (k := k) (G := GR) (M := ResMod (realLocMap S) M) 1 (y w)
    rw [h2]
    rfl

end Scalars

/-! ### Comparison of a matrix model with a three-term complex -/

section Cmp

variable {R : Type*} [CommRing R] {l m k : Type*} [Fintype l] [Fintype m] [DecidableEq l]
  [DecidableEq m] {A : Matrix m l R} {B : Matrix k m R}
  {S : Type} [CommRing S] {V W Z : ModuleCat.{0} S} (f : V →ₗ[S] W)
  (g : W →ₗ[S] Z) (φ : (m → R) →+ W) (h1 : ∀ v, B *ᵥ v = 0 → g (φ v) = 0)
  (h2 : ∀ w, φ (A *ᵥ w) ∈ LinearMap.range f)

/-- Model cocycles to cocycles. -/
def cmpKer : LinearMap.ker (Matrix.toLin' B) →+ LinearMap.ker g where
  toFun v := ⟨φ v.1, h1 v.1 (by
    have := v.2
    rwa [LinearMap.mem_ker, Matrix.toLin'_apply] at this)⟩
  map_zero' := Subtype.ext (map_zero φ)
  map_add' v w := Subtype.ext (map_add φ _ _)

include h2 in
/-- **The comparison map on middle cohomology** `H(model) → ker g / im f`. -/
def cmpMap : MH A B →+ subquotientOf f g :=
  ((((LinearMap.range (Matrix.toLin' A)).comap
      (LinearMap.ker (Matrix.toLin' B)).subtype).restrictScalars ℤ).liftQ
    ((Submodule.mkQ _).toAddMonoidHom.comp (cmpKer g φ h1)).toIntLinearMap
    (by
      rintro ⟨v, hv⟩ ⟨w, hw⟩
      rw [LinearMap.mem_ker, AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.comp_apply,
        LinearMap.toAddMonoidHom_coe, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      change φ v ∈ LinearMap.range f
      rw [Matrix.toLin'_apply] at hw
      change A *ᵥ w = v at hw
      rw [← hw]
      exact h2 w)).toAddMonoidHom.comp
    (Submodule.Quotient.restrictScalarsEquiv ℤ _).symm.toLinearMap.toAddMonoidHom

theorem cmpMap_mk (v : LinearMap.ker (Matrix.toLin' B)) :
    cmpMap f g φ h1 h2 (Submodule.Quotient.mk v) = Submodule.Quotient.mk (cmpKer g φ h1 v) :=
  rfl

/-- **The comparison is bijective for a quasi-isomorphism** (the two halves of `IsQIso`).
PROVED. -/
theorem cmpMap_bijective (inj : ∀ v, B *ᵥ v = 0 → ∀ y, φ v = f y → ∃ w, A *ᵥ w = v)
    (surj : ∀ x, g x = 0 → ∃ v, B *ᵥ v = 0 ∧ ∃ y, x = φ v + f y) :
    Function.Bijective (cmpMap f g φ h1 h2) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro c hc
    obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    rw [cmpMap_mk, Submodule.Quotient.mk_eq_zero] at hc
    obtain ⟨y, hy⟩ := hc
    have hv' : B *ᵥ v = 0 := by rwa [LinearMap.mem_ker, Matrix.toLin'_apply] at hv
    obtain ⟨w, hw⟩ := inj v hv' y hy.symm
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨w, by rw [Matrix.toLin'_apply]; exact hw⟩
  · intro c
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨v, hv, y, hxy⟩ := surj x hx
    have hv' : v ∈ LinearMap.ker (Matrix.toLin' B) := by
      rwa [LinearMap.mem_ker, Matrix.toLin'_apply]
    refine ⟨Submodule.Quotient.mk ⟨v, hv'⟩, ?_⟩
    rw [cmpMap_mk, Submodule.Quotient.eq]
    refine ⟨-y, ?_⟩
    change f (-y) = φ v - x
    rw [hxy, map_neg]
    abel

/-- The comparison isomorphism `H(model) ≃ ker g / im f`. -/
def cmpEquiv (inj : ∀ v, B *ᵥ v = 0 → ∀ y, φ v = f y → ∃ w, A *ᵥ w = v)
    (surj : ∀ x, g x = 0 → ∃ v, B *ᵥ v = 0 ∧ ∃ y, x = φ v + f y) :
    MH A B ≃+ subquotientOf f g :=
  AddEquiv.ofBijective (cmpMap f g φ h1 h2) (cmpMap_bijective f g φ h1 h2 inj surj)

theorem cmpEquiv_mk (inj : ∀ v, B *ᵥ v = 0 → ∀ y, φ v = f y → ∃ w, A *ᵥ w = v)
    (surj : ∀ x, g x = 0 → ∃ v, B *ᵥ v = 0 ∧ ∃ y, x = φ v + f y)
    (v : LinearMap.ker (Matrix.toLin' B)) :
    cmpEquiv f g φ h1 h2 inj surj (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (cmpKer g φ h1 v) :=
  rfl

/-- **Compatibility of the comparisons with the reductions.** PROVED. -/
theorem cmpMap_compat {R₀ : Type*} [CommRing R₀] (ρ : R →+* R₀) {A₀ : Matrix m l R₀}
    {B₀ : Matrix k m R₀} (hA : A.map ρ = A₀) (hB : B.map ρ = B₀)
    {V₀ W₀ Z₀ : ModuleCat.{0} S} (f₀ : V₀ →ₗ[S] W₀)
    (g₀ : W₀ →ₗ[S] Z₀) (φ₀ : (m → R₀) →+ W₀) (h1₀ : ∀ v, B₀ *ᵥ v = 0 → g₀ (φ₀ v) = 0)
    (h2₀ : ∀ w, φ₀ (A₀ *ᵥ w) ∈ LinearMap.range f₀)
    (τ : subquotientOf f g →+ subquotientOf f₀ g₀) (κ : LinearMap.ker g →+ LinearMap.ker g₀)
    (hτ : ∀ z, τ (Submodule.Quotient.mk z) = Submodule.Quotient.mk (κ z)) (τ₀ : W →+ W₀)
    (hκ : ∀ z, (κ z : W₀) = τ₀ z) (hφ : ∀ v, τ₀ (φ v) = φ₀ (ρ ∘ v)) (c : MH A B) :
    τ (cmpMap f g φ h1 h2 c) = cmpMap f₀ g₀ φ₀ h1₀ h2₀ (mhMap ρ hA hB c) := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [cmpMap_mk, hτ, mhMap_mk, cmpMap_mk]
  congr 1
  refine Subtype.ext ?_
  rw [hκ]
  exact hφ v.1

end Cmp

/-! ### `PosH q ≅ H^q(F)` -/

section Main

variable (E : WeierstrassCurve ℚ) {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)
  (x : Fin fam.b → ZMod 2)

/-- The positive complexes `C⁺_{2,n+1}` over `ℤ` (the complexes of `PosH`). -/
abbrev CZ (n : ℕ) : GCx ℤ := towerPosCx (primTower E fam hN x) 0 (n + 1)

/-- `(ker d^q / im d^{q−1})(C⁺_{2,i})` over `ℤ`. -/
def SQ (q : ℤ) (i : ℕ) : Type :=
  subquotientOf ((towerPosCx (primTower E fam hN x) 0 i).d (q - 1) q (Int.sub_add_cancel q 1))
    ((towerPosCx (primTower E fam hN x) 0 i).d q (q + 1) rfl)

instance (q : ℤ) (i : ℕ) : AddCommGroup (SQ E fam hN x q i) := by
  unfold SQ
  infer_instance

/-- `SQ` is the subquotient. -/
def toSQ (q : ℤ) (i : ℕ) :
    subquotientOf ((towerPosCx (primTower E fam hN x) 0 i).d (q - 1) q (Int.sub_add_cancel q 1))
      ((towerPosCx (primTower E fam hN x) 0 i).d q (q + 1) rfl) ≃+ SQ E fam hN x q i where
  toEquiv := Equiv.refl _
  map_add' _ _ := rfl

/-- `H^q(C⁺_{2,i}) ≃ (ker d^q / im d^{q−1})(C⁺_{2,i})` (`homSubquot`). -/
def homSQ (q : ℤ) (i : ℕ) : posTowerH (primTower E fam hN x) q 0 i ≃+ SQ E fam hN x q i where
  toEquiv := (homSubquot (towerPosCx (primTower E fam hN x) 0 i) q).toEquiv
  map_add' := map_add (homSubquot (towerPosCx (primTower E fam hN x) 0 i) q)

/-- The transition of `SQ` (`sqMap` of the precision chain map). -/
def sqTr (q : ℤ) (i : ℕ) : SQ E fam hN x q (i + 1) →+ SQ E fam hN x q i :=
  (sqMap q (posPrec (primTower E fam hN x) 0 i)).toAddMonoidHom

theorem homSQ_natural (q : ℤ) (i : ℕ) (h : posTowerH (primTower E fam hN x) q 0 (i + 1)) :
    sqTr E fam hN x q i (homSQ E fam hN x q (i + 1) h) =
      homSQ E fam hN x q i ((posPrecH (primTower E fam hN x) q 0 i).toAddMonoidHom h) :=
  (homSubquot_natural q (posPrec (primTower E fam hN x) 0 i) h).symm

/-- `PosH q` as the compatible families of `posPrecH`. -/
def posHCompat (q : ℤ) : PosH E fam hN x q ≃+
    compatFam (X := fun i => (posTowerH (primTower E fam hN x) q 0 i : Type))
      (fun i => (posPrecH (primTower E fam hN x) q 0 i).toAddMonoidHom) where
  toFun c := ⟨c.1, c.2⟩
  invFun c := ⟨c.1, c.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- **`PosH q ≅ lim_n (ker d^q / im d^{q−1})(C⁺_{2,n+1})`.** PROVED (`homSubquot`, naturality,
and dropping the precision-zero term). -/
def posHSubquot (q : ℤ) : PosH E fam hN x q ≃+
    compatFam (X := fun n => SQ E fam hN x q (n + 1)) (fun n => sqTr E fam hN x q (n + 1)) :=
  (posHCompat E fam hN x q).trans
    ((compatEquiv (tX := fun i => (posPrecH (primTower E fam hN x) q 0 i).toAddMonoidHom)
      (tY := sqTr E fam hN x q) (fun i => homSQ E fam hN x q i)
      (homSQ_natural E fam hN x q)).trans
      (shiftEquiv _))

variable {E fam hN x}

/-- **`PosH q ≅ H^q(F)`** for a finite free `ℤ₂`-complex `F` whose reductions `F_n` compare
with the `C⁺_{2,n+1}` by maps `Φ_n` that are compatible with the reductions and induce
isomorphisms on `H^q` (the two halves of `IsQIso`). PROVED. -/
theorem posH_equiv_MH (q : ℤ) {rp rq rn : ℕ} {A : Matrix (Fin rq) (Fin rp) ℤ_[2]}
    {B : Matrix (Fin rn) (Fin rq) ℤ_[2]} (hBA : B * A = 0)
    {An : ∀ n, Matrix (Fin rq) (Fin rp) (ZMod (2 ^ (n + 1)))}
    {Bn : ∀ n, Matrix (Fin rn) (Fin rq) (ZMod (2 ^ (n + 1)))}
    (hA : ∀ n, A.map (red n) = An n) (hB : ∀ n, B.map (red n) = Bn n)
    (Φ : ∀ n, (Fin rq → ZMod (2 ^ (n + 1))) →+ (CZ E fam hN x n).X q)
    (h1 : ∀ n v, Bn n *ᵥ v = 0 → (CZ E fam hN x n).d q (q + 1) rfl (Φ n v) = 0)
    (h2 : ∀ n w, Φ n (An n *ᵥ w) ∈ LinearMap.range ((CZ E fam hN x n).d (q - 1) q (Int.sub_add_cancel q 1)))
    (inj : ∀ n v, Bn n *ᵥ v = 0 → ∀ y, Φ n v = (CZ E fam hN x n).d (q - 1) q (Int.sub_add_cancel q 1) y →
      ∃ w, An n *ᵥ w = v)
    (surj : ∀ n y, (CZ E fam hN x n).d q (q + 1) rfl y = 0 → ∃ v, Bn n *ᵥ v = 0 ∧
      ∃ z, y = Φ n v + (CZ E fam hN x n).d (q - 1) q (Int.sub_add_cancel q 1) z)
    (compat : ∀ n v, (posPrec (primTower E fam hN x) 0 (n + 1)).f q q rfl (Φ (n + 1) v) =
      Φ n (tr n ∘ v)) :
    Nonempty (PosH E fam hN x q ≃+ MH A B) := by
  let e : ∀ n, MH (An n) (Bn n) ≃+ SQ E fam hN x q (n + 1) := fun n =>
    (cmpEquiv ((CZ E fam hN x n).d (q - 1) q (Int.sub_add_cancel q 1))
      ((CZ E fam hN x n).d q (q + 1) rfl) (Φ n) (h1 n) (h2 n) (inj n) (surj n)).trans
      (toSQ E fam hN x q (n + 1))
  have he : ∀ n c, sqTr E fam hN x q (n + 1) (e (n + 1) c) = e n (mhTr hA hB n c) := by
    intro n c
    exact cmpMap_compat _ _ (Φ (n + 1)) (h1 (n + 1)) (h2 (n + 1)) (tr n) (map_tr_A hA n)
      (map_tr_B hB n) _ _ (Φ n) (h1 n) (h2 n)
      (sqMap q (posPrec (primTower E fam hN x) 0 (n + 1))).toAddMonoidHom
      (kerMapG q (posPrec (primTower E fam hN x) 0 (n + 1))).toAddMonoidHom
      (sqMap_mk q (posPrec (primTower E fam hN x) 0 (n + 1)))
      ((posPrec (primTower E fam hN x) 0 (n + 1)).f q q rfl).toAddMonoidHom (fun _ => rfl)
      (compat n) c
  exact ⟨(posHSubquot E fam hN x q).trans ((compatEquiv e he).symm.trans
    (mhLimEquiv hA hB hBA).symm)⟩

end Main

end ZInQ.Manuscript.Ms2AppE.CentralModel
