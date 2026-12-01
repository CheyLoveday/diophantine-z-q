import ZInQKernel.Contrib.OneProof.K16MjConcQuot
import ZInQKernel.Contrib.OneProof.K16MjConcLamQuot

/-! # The data of `hC_of_ribet` for the concrete system `M_n = E[2ⁿ](χ) ⊗ ℤ/2ⁿ[Γ_n]`

Let `a ∈ Λ` with `2 ∤ a`, and `N = concFam a` the compatible families of `M_n ⧸ a_n M_n` with the
componentwise Galois action `concFamG`.

* `kappaInv g = ([κ_n(g)]⁻¹)_n ∈ Λ`.
* **(A3)** `V = ℚ₂ ⊗ T₂E` with `σV g = ρ(g)` base changed (untwisted), and
  `W = ℚ₂ ⊗ Λ ⧸ aΛ` with `σW g = χ(g) · [κ(g)]⁻¹`. For `H = ker χ ∩ ⋂_n ker κ_n`,
  `concσW_of_mem`: `σW h = id` for `h ∈ H`.
* Coordinates. For a `ℤ₂`-basis `b` of `T₂E`, the coordinates `φ_i : M_n → cycLevel n` descend to
  `M_n ⧸ a_n M_n → cycLevel n ⧸ a_n` (`concCoordQ`), are compatible, and so send a compatible family
  to an element of `lim_n cycLevel n ⧸ a_n ≅ Λ ⧸ aΛ` (`concPsi`, through `levEquiv`). They detect
  zero (`concPsi_eq_zero`, from `concCoord_decomp`).
* `concCoordφ_gAct`: `φ_j(g x) = Σ_i r_{ij} φ_i(x)` with `r_{ij} = χ(g) [κ(g)]⁻¹ ρ(g)_{ji}`
  (`concRMat`); hence `concPsi_famG`.
* **(A4)** `concIota b c = Σ_i (1 ⊗ b_i) ⊗ (1 ⊗ ψ_i(c))`. It is equivariant (`concIota_famG`), and
  injective (`concIota_eq_zero`): a vanishing image forces `1 ⊗ ψ_i(c) = 0` in `ℚ₂ ⊗ Λ ⧸ aΛ`, so
  `ψ_i(c)` is `ℤ₂`-torsion, hence zero (`lamQ_smul_eq_zero`).
* `concRibetι`, `concRibet_hι`, `concRibet_hker`: the same for the chosen basis, and
  `conc_hC_of_ribet`: the conclusion of `hC_of_ribet` (with `e = 0`) for this data, assuming the
  Ribet vanishing and an injection `φ` of compatible families with Galois-fixed image.
-/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct
open ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even
  ZInQ.Contrib.HochschildSerre ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.K16LocalCone
  ZInQ.Contrib.MjTorsionFree ZInQ.Manuscript.RC.K16Shapiro

noncomputable section

namespace ZInQ.Contrib.K16CoeffSheaf

section Kappa

/-- `[κ(g)]⁻¹ ∈ Λ`, the compatible family `([κ_n(g)]⁻¹)_n`. -/
def kappaInv (g : Gal(Qb/ℚ)) : cycIwasawaRing :=
  ⟨fun n => MonoidAlgebra.single (cycCharLevel Qb n g)⁻¹ 1, fun n => by
    change cycTransition n (MonoidAlgebra.single (cycCharLevel Qb (n + 1) g)⁻¹ 1) = _
    rw [cycTransition_single_one, map_inv, cycCharLevel_transition]⟩

theorem kappaInv_proj (g : Gal(Qb/ℚ)) (n : ℕ) :
    seqRingLimProj cycTransition n (kappaInv g) = MonoidAlgebra.single (cycCharLevel Qb n g)⁻¹ 1 :=
  rfl

theorem kappaInv_eq_one {h : Gal(Qb/ℚ)} (hh : ∀ n, cycCharLevel Qb n h = 1) : kappaInv h = 1 :=
  Subtype.ext (funext fun n => by
    change MonoidAlgebra.single (cycCharLevel Qb n h)⁻¹ 1 = 1
    rw [hh n, inv_one, MonoidAlgebra.one_def])

end Kappa

section Spaces

variable (E : WeierstrassCurve ℚ) (χ : Gal(Qb/ℚ) →* ℤˣ) (a : cycIwasawaRing)

/-- `V = ℚ₂ ⊗ T₂E`. -/
abbrev concV : Type := ℚ_[2] ⊗[ℤ_[2]] ellTate E Qb

/-- `W = ℚ₂ ⊗ Λ ⧸ aΛ`. -/
abbrev concW : Type := ℚ_[2] ⊗[ℤ_[2]] lamQ a

/-- The untwisted action on `V`: the base change of `ρ(g)`. -/
def concσV (g : Gal(Qb/ℚ)) : concV E →ₗ[ℚ_[2]] concV E :=
  LinearMap.baseChange ℚ_[2] (ellTateRep E Qb g).toLinearMap

/-- The action on `W`: `χ(g)` times multiplication by `[κ(g)]⁻¹`. -/
def concσW (g : Gal(Qb/ℚ)) : concW a →ₗ[ℚ_[2]] concW a :=
  (((χ g : ℤˣ) : ℤ) : ℚ_[2]) •
    LinearMap.baseChange ℚ_[2] (LinearMap.mulLeft ℤ_[2] (Ideal.Quotient.mk _ (kappaInv g) : lamQ a))

/-- `H = ker χ ∩ ⋂_n ker κ_n`. -/
def concH : Subgroup Gal(Qb/ℚ) := χ.ker ⊓ ⨅ n, (cycCharLevel Qb n).ker

theorem concσW_of_mem (h : Gal(Qb/ℚ)) (hh : h ∈ concH χ) : concσW χ a h = LinearMap.id := by
  have h1 : χ h = 1 := hh.1
  have h2 : ∀ n, cycCharLevel Qb n h = 1 := fun n => Subgroup.mem_iInf.mp hh.2 n
  rw [concσW, h1, kappaInv_eq_one h2, map_one, LinearMap.mulLeft_one, LinearMap.baseChange_id,
    Units.val_one, Int.cast_one, one_smul]

theorem concσW_tmul (g : Gal(Qb/ℚ)) (q : lamQ a) :
    concσW χ a g ((1 : ℚ_[2]) ⊗ₜ q) =
      ((χ g : ℤˣ) : ℤ) • ((1 : ℚ_[2]) ⊗ₜ ((Ideal.Quotient.mk _ (kappaInv g) : lamQ a) * q)) := by
  rw [concσW, LinearMap.smul_apply, LinearMap.baseChange_tmul, LinearMap.mulLeft_apply,
    Int.cast_smul_eq_zsmul]

end Spaces

section Coords

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (χ : Gal(Qb/ℚ) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ))) (a : cycIwasawaRing)
  {ι : Type} [Fintype ι] (b : Module.Basis ι ℤ_[2] (ellTate E Qb))

omit [E.IsElliptic] in
theorem concGAct_tmul (n : ℕ) (g : Gal(Qb/ℚ)) (P : ellTorsionTwist E Qb n χ) (p : cycLevelDeck Qb n) :
    concGAct E χ hχ n g (P ⊗ₜ p) = (g • P) ⊗ₜ (g • p) := rfl

omit [E.IsElliptic] in
theorem concActFun_tmul_mk (n : ℕ) (r : cycLevel n) (P : ellTorsionTwist E Qb n χ) (p : cycLevel n) :
    concActFun E χ hχ n r (P ⊗ₜ cycLevelDeck.mk p) = P ⊗ₜ cycLevelDeck.mk (r * p) := rfl

omit [E.IsElliptic] in
theorem repr_ellTateRep (g : Gal(Qb/ℚ)) (t : ellTate E Qb) (j : ι) :
    b.repr (ellTateRep E Qb g t) j = ∑ i, b.repr t i * b.repr (ellTateRep E Qb g (b i)) j := by
  conv_lhs => rw [← b.sum_repr t]
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    smul_eq_mul]

theorem concCoord_smul (n : ℕ) (j : ι) (g : Gal(Qb/ℚ)) (P : ellTorsionTwist E Qb n χ) :
    concCoord E χ b n j (g • P) = ((χ g : ℤˣ) : ℤ) •
      ∑ i, PadicInt.toZModPow n (b.repr (ellTateRep E Qb g (b i)) j) * concCoord E χ b n i P := by
  obtain ⟨t, ht⟩ := ellTateProj_surjective E Qb n P.pt
  have h1 : (g • P).pt = ellTateProj E Qb n (((χ g : ℤˣ) : ℤ) • ellTateRep E Qb g t) := by
    rw [ellTateProj_zsmul_ellTateRep, ht]
    rfl
  change ellTorsionCoordEquiv b n (g • P).pt j =
    ((χ g : ℤˣ) : ℤ) • ∑ i, PadicInt.toZModPow n (b.repr (ellTateRep E Qb g (b i)) j) *
      ellTorsionCoordEquiv b n P.pt i
  rw [h1, ← ht, ellTorsionCoordEquiv_ellTateProj]
  rw [map_zsmul, Finsupp.smul_apply, map_zsmul, repr_ellTateRep, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ellTorsionCoordEquiv_ellTateProj, map_mul, mul_comm]

/-- The matrix coefficient `χ(g) [κ(g)]⁻¹ ρ(g)_{ji} ∈ Λ`. -/
def concRMat (g : Gal(Qb/ℚ)) (i j : ι) : cycIwasawaRing :=
  ((χ g : ℤˣ) : ℤ) •
    (algebraMap ℤ_[2] cycIwasawaRing (b.repr (ellTateRep E Qb g (b i)) j) * kappaInv g)

/-- **The Galois action in coordinates**: `φ_j(g x) = Σ_i (r_{ij})_n φ_i(x)`. -/
theorem concCoordφ_gAct (n : ℕ) (j : ι) (g : Gal(Qb/ℚ)) (x : concMk E χ n) :
    concCoordφ E χ b n j (concGAct E χ hχ n g x) =
      ∑ i, seqRingLimProj cycTransition n (concRMat E χ b g i j) * concCoordφ E χ b n i x := by
  induction x using TensorProduct.inductionOn with
  | tmul P p =>
    rw [concGAct_tmul, concCoordφ_tmul, concCoord_smul]
    simp only [concCoordφ_tmul]
    change (((χ g : ℤˣ) : ℤ) • ∑ i, PadicInt.toZModPow n (b.repr (ellTateRep E Qb g (b i)) j) *
        concCoord E χ b n i P) • (MonoidAlgebra.single (cycCharLevel Qb n g)⁻¹ 1 * p.val) =
      ∑ i, (((χ g : ℤˣ) : ℤ) • (algebraMap (ZMod (2 ^ n)) (cycLevel n)
          (PadicInt.toZModPow n (b.repr (ellTateRep E Qb g (b i)) j)) *
          MonoidAlgebra.single (cycCharLevel Qb n g)⁻¹ 1)) * (concCoord E χ b n i P • p.val)
    simp only [Algebra.smul_def, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [algebraMap_int_eq, map_intCast, eq_intCast]
    ring
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add, mul_add]


/-- The coordinate `φ_i` on `M_n ⧸ a_n M_n`, with values in `cycLevel n ⧸ a_n`. -/
def concCoordQ (n : ℕ) (i : ι) : concQuot E χ hχ a n →+ levQ a n :=
  QuotientAddGroup.lift _ ((Ideal.Quotient.mk (levIdeal a n)).toAddMonoidHom.comp
    (concCoordφ E χ b n i)) (by
      rintro _ ⟨y, rfl⟩
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, concCoordφ_actFun]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)))

theorem concCoordQ_mk (n : ℕ) (i : ι) (x : concMk E χ n) :
    concCoordQ E χ hχ a b n i (x : concQuot E χ hχ a n) =
      Ideal.Quotient.mk (levIdeal a n) (concCoordφ E χ b n i x) :=
  rfl

theorem concCoordQ_trans (n : ℕ) (i : ι) (y : concQuot E χ hχ a (n + 1)) :
    levTrans a n (concCoordQ E χ hχ a b (n + 1) i y) =
      concCoordQ E χ hχ a b n i (concQuotTrans E χ hχ a n y) := by
  induction y using QuotientAddGroup.induction_on with
  | H x =>
    change levTrans a n (Ideal.Quotient.mk _ (concCoordφ E χ b (n + 1) i x)) =
      Ideal.Quotient.mk _ (concCoordφ E χ b n i (concTransFun E χ hχ n x))
    rw [levTrans_mk, concCoordφ_transFun]

/-- The `i`-th coordinate of a compatible family, a compatible family of `cycLevel n ⧸ a_n`. -/
def concFamCoord (i : ι) : concFam E χ hχ a →+ levFam a where
  toFun c := ⟨fun n => concCoordQ E χ hχ a b n i (c.1 n), fun n => by
    change levTrans a n (concCoordQ E χ hχ a b (n + 1) i (c.1 (n + 1))) =
      concCoordQ E χ hχ a b n i (c.1 n)
    rw [concCoordQ_trans, c.2 n]⟩
  map_zero' := Subtype.ext (funext fun n => map_zero _)
  map_add' c d := Subtype.ext (funext fun n => map_add _ _ _)

/-- `ψ_i : concFam → Λ ⧸ aΛ`, through `levEquiv`. -/
def concPsi (i : ι) : concFam E χ hχ a →+ lamQ a :=
  (levEquiv a).symm.toAddMonoidHom.comp (concFamCoord E χ hχ a b i)

theorem levEquiv_concPsi (i : ι) (c : concFam E χ hχ a) :
    levEquiv a (concPsi E χ hχ a b i c) = concFamCoord E χ hχ a b i c :=
  (levEquiv a).apply_symm_apply _

/-- An element of `M_n` all of whose coordinates lie in `a_n cycLevel n` lies in `a_n M_n`. -/
theorem concMem_img_of_coord [DecidableEq ι] (n : ℕ) (x : concMk E χ n)
    (hx : ∀ i, concCoordφ E χ b n i x ∈ levIdeal a n) : x ∈ concImg E χ hχ a n := by
  choose y hy using fun i => Ideal.mem_span_singleton.mp (hx i)
  refine ⟨∑ i, concDelta E χ b n i ⊗ₜ cycLevelDeck.mk (Qbar := Qb) (y i), ?_⟩
  rw [map_sum]
  conv_rhs => rw [concCoord_decomp E χ b n x]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hy i, concActFun_tmul_mk]

/-- **The coordinates detect zero** on compatible families. -/
theorem concPsi_eq_zero [DecidableEq ι] (c : concFam E χ hχ a)
    (h : ∀ i, concPsi E χ hχ a b i c = 0) : c = 0 := by
  apply Subtype.ext
  funext n
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (c.1 n)
  change c.1 n = 0
  rw [← hx]
  refine (QuotientAddGroup.eq_zero_iff x).mpr (concMem_img_of_coord E χ hχ a b n x fun i => ?_)
  have h1 : concFamCoord E χ hχ a b i c = 0 := by
    rw [← levEquiv_concPsi, h i]
    exact (levEquiv a).toAddMonoidHom.map_zero
  have h2 := congrFun (congrArg Subtype.val h1) n
  change concCoordQ E χ hχ a b n i (c.1 n) = 0 at h2
  rw [← hx, concCoordQ_mk] at h2
  exact Ideal.Quotient.eq_zero_iff_mem.mp h2

/-- **Equivariance of the coordinates**: `ψ_j(g c) = Σ_i r_{ij} ψ_i(c)`. -/
theorem concPsi_famG (g : Gal(Qb/ℚ)) (c : concFam E χ hχ a) (j : ι) :
    concPsi E χ hχ a b j (concFamG E χ hχ a g c) =
      ∑ i, (Ideal.Quotient.mk _ (concRMat E χ b g i j) : lamQ a) * concPsi E χ hχ a b i c := by
  choose y hy using fun i => Ideal.Quotient.mk_surjective (concPsi E χ hχ a b i c)
  have hsum : (∑ i, (Ideal.Quotient.mk _ (concRMat E χ b g i j) : lamQ a) *
      concPsi E χ hχ a b i c) = Ideal.Quotient.mk _ (∑ i, concRMat E χ b g i j * y i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hy i]
  rw [hsum]
  apply (levEquiv a).injective
  rw [levEquiv_concPsi]
  apply Subtype.ext
  funext n
  rw [levEquiv_mk]
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (c.1 n)
  have hcomp : ∀ i, Ideal.Quotient.mk (levIdeal a n) (seqRingLimProj cycTransition n (y i)) =
      Ideal.Quotient.mk (levIdeal a n) (concCoordφ E χ b n i x) := fun i => by
    have h1 := congrFun (congrArg Subtype.val (levEquiv_concPsi E χ hχ a b i c)) n
    rw [← hy i, levEquiv_mk] at h1
    rw [h1]
    change concCoordQ E χ hχ a b n i (c.1 n) = _
    rw [← hx, concCoordQ_mk]
  change concCoordQ E χ hχ a b n j (concQuotG E χ hχ a n g (c.1 n)) = _
  rw [← hx]
  change Ideal.Quotient.mk _ (concCoordφ E χ b n j (concGAct E χ hχ n g x)) = _
  rw [concCoordφ_gAct]
  simp only [map_sum, map_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hcomp i]

end Coords

section Iota

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (χ : Gal(Qb/ℚ) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ))) (a : cycIwasawaRing)
  {ι : Type} [Fintype ι] (b : Module.Basis ι ℤ_[2] (ellTate E Qb))

/-- **`ι : concFam → V ⊗ W`**, `c ↦ Σ_i (1 ⊗ b_i) ⊗ (1 ⊗ ψ_i(c))`. -/
def concIota : concFam E χ hχ a →+ concV E ⊗[ℚ_[2]] concW a :=
  ∑ i, ((TensorProduct.mk ℚ_[2] (concV E) (concW a) ((1 : ℚ_[2]) ⊗ₜ b i)).toAddMonoidHom.comp
    ((TensorProduct.mk ℤ_[2] ℚ_[2] (lamQ a) 1).toAddMonoidHom.comp (concPsi E χ hχ a b i)))

theorem concIota_apply (c : concFam E χ hχ a) :
    concIota E χ hχ a b c = ∑ i, ((1 : ℚ_[2]) ⊗ₜ[ℤ_[2]] b i) ⊗ₜ[ℚ_[2]]
      ((1 : ℚ_[2]) ⊗ₜ[ℤ_[2]] concPsi E χ hχ a b i c) := by
  rw [concIota, AddMonoidHom.finsetSum_apply]
  rfl

/-- **`ι` is injective.** -/
theorem concIota_eq_zero (ha2 : ¬ ∃ b, a = 2 * b) (c : concFam E χ hχ a)
    (h : concIota E χ hχ a b c = 0) : c = 0 := by
  classical
  rw [concIota_apply] at h
  have hw : ∀ i, (1 : ℚ_[2]) ⊗ₜ[ℤ_[2]] concPsi E χ hχ a b i c = 0 := by
    have h' := TensorProduct.sum_tmul_basis_left_eq_zero (b.baseChange ℚ_[2])
      (Finsupp.equivFunOnFinite.symm fun i => (1 : ℚ_[2]) ⊗ₜ[ℤ_[2]] concPsi E χ hχ a b i c) (by
        rw [Finsupp.sum_fintype _ _ (fun i => TensorProduct.tmul_zero _ _)]
        simpa only [Module.Basis.baseChange_apply, Finsupp.coe_equivFunOnFinite_symm]
          using h)
    intro i
    simpa using congrArg (fun f => f i) h'
  refine concPsi_eq_zero E χ hχ a b c fun i => ?_
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ_[2])
    (TensorProduct.mk ℤ_[2] ℚ_[2] (lamQ a) 1)).mp (hw i)
  exact lamQ_smul_eq_zero a ha2 (nonZeroDivisors.coe_ne_zero s) hs

omit [E.IsElliptic] in
theorem concσV_tmul_basis (g : Gal(Qb/ℚ)) (i : ι) :
    concσV E g ((1 : ℚ_[2]) ⊗ₜ b i) =
      ∑ j, b.repr (ellTateRep E Qb g (b i)) j • ((1 : ℚ_[2]) ⊗ₜ[ℤ_[2]] b j) := by
  rw [concσV, LinearMap.baseChange_tmul, LinearEquiv.coe_coe]
  conv_lhs => rw [← b.sum_repr (ellTateRep E Qb g (b i))]
  rw [TensorProduct.tmul_sum]
  simp only [TensorProduct.tmul_smul]

omit [E.IsElliptic] [Fintype ι] in
theorem mk_concRMat_mul (g : Gal(Qb/ℚ)) (i j : ι) (q : lamQ a) :
    (Ideal.Quotient.mk _ (concRMat E χ b g i j) : lamQ a) * q = ((χ g : ℤˣ) : ℤ) •
      (b.repr (ellTateRep E Qb g (b i)) j • ((Ideal.Quotient.mk _ (kappaInv g) : lamQ a) * q)) := by
  rw [concRMat, map_zsmul, map_mul, Ideal.Quotient.mk_algebraMap, smul_mul_assoc, mul_assoc,
    ← Algebra.smul_def]

/-- **`ι` is equivariant**: `ι(g c) = (σV g ⊗ σW g)(ι c)`. -/
theorem concIota_famG (g : Gal(Qb/ℚ)) (c : concFam E χ hχ a) :
    concIota E χ hχ a b (concFamG E χ hχ a g c) =
      TensorProduct.map (concσV E g) (concσW χ a g) (concIota E χ hχ a b c) := by
  rw [concIota_apply, concIota_apply, map_sum]
  simp only [TensorProduct.map_tmul, concσV_tmul_basis, concσW_tmul, TensorProduct.sum_tmul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [concPsi_famG, TensorProduct.tmul_sum, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mk_concRMat_mul]
  simp only [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']

end Iota

section Final

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (χ : Gal(Qb/ℚ) →* ℤˣ)
  (hχ : IsOpen (χ.ker : Set Gal(Qb/ℚ))) (a : cycIwasawaRing)

/-- The `ℤ₂`-basis of `T₂E` used for the coordinates. -/
abbrev concBasis : Module.Basis (Module.Free.ChooseBasisIndex ℤ_[2] (ellTate E Qb)) ℤ_[2]
    (ellTate E Qb) :=
  Module.Free.chooseBasis ℤ_[2] (ellTate E Qb)

/-- **(A2)** The coordinates `concFam → (Λ ⧸ aΛ)^ι`. -/
def concRibetCoords :
    concFam E χ hχ a →+ (Module.Free.ChooseBasisIndex ℤ_[2] (ellTate E Qb) → lamQ a) :=
  AddMonoidHom.pi fun i => concPsi E χ hχ a (concBasis E) i

/-- **(A2)** The coordinates are injective. -/
theorem concRibetCoords_injective : Function.Injective (concRibetCoords E χ hχ a) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro c hc
  exact concPsi_eq_zero E χ hχ a (concBasis E) c fun i => congrFun hc i

/-- **(A4)** `ι : concFam → V ⊗[ℚ₂] W`. -/
def concRibetι : concFam E χ hχ a →+ concV E ⊗[ℚ_[2]] concW a :=
  concIota E χ hχ a (concBasis E)

/-- **(A4) `hι`.** -/
theorem concRibet_hι (g : Gal(Qb/ℚ)) (c : concFam E χ hχ a) :
    concRibetι E χ hχ a (concFamG E χ hχ a g c) =
      TensorProduct.map (concσV E g) (concσW χ a g) (concRibetι E χ hχ a c) :=
  concIota_famG E χ hχ a (concBasis E) g c

/-- **(A4) `hker`**, with `e = 0`. -/
theorem concRibet_hker (ha2 : ¬ ∃ b, a = 2 * b) (c : concFam E χ hχ a)
    (h : concRibetι E χ hχ a c = 0) : c = 0 :=
  concIota_eq_zero E χ hχ a (concBasis E) ha2 c h

theorem concRibet_hker_pow (ha2 : ¬ ∃ b, a = 2 * b) (c : concFam E χ hχ a)
    (h : concRibetι E χ hχ a c = 0) : (2 ^ 0 : ℕ) • c = 0 := by
  rw [concRibet_hker E χ hχ a ha2 c h, smul_zero]

/-- **`hC` for the concrete system**, from `hC_of_ribet` with `N = concFam`, `σ = concFamG`,
`ι = concRibetι` and `e = 0`. The Ribet vanishing and the injection `φ` are hypotheses. -/
theorem conc_hC_of_ribet (ha2 : ¬ ∃ b, a = 2 * b) {A : ℕ → Type u} [∀ n, AddCommGroup (A n)]
    (t : ∀ n, A (n + 1) →+ A n)
    (hV : RibetVanishing (fun g => (concσV E g).toAddMonoidHom) (concH χ))
    (φ : compatFamilies t →+ concFam E χ hχ a) (hφ : Function.Injective φ)
    (hφfix : ∀ c g, concFamG E χ hχ a g (φ c) = φ c) (c : ∀ n, A n)
    (hc : ∀ n, t n (c (n + 1)) = c n) : ∀ n, c n = 0 := by
  intro n
  have h := hC_of_ribet t (concFamG E χ hχ a) (concσV E) (concσW χ a) (concH χ)
    (concσW_of_mem χ a) hV (concRibetι E χ hχ a) (concRibet_hι E χ hχ a) 0
    (concRibet_hker_pow E χ hχ a ha2) φ hφ hφfix c hc n
  rwa [pow_zero, one_smul] at h

end Final

end ZInQ.Contrib.K16CoeffSheaf
