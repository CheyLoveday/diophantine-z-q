import ZInQKernel.Contrib.RC53Assist.CentralBridge.Inflation

/-!
# Inflation from `G_{K,S}` to `G_K` for a general curve `E/ℚ`

The curve-specific part of `CentralBridge/Inflation.lean` (G-C's Kummer producer chain), with `Ecurve ℓ` replaced by an arbitrary `E : WeierstrassCurve ℚ`: the point map
`E(K_S) → E(ℚˢ)` along `ksEmb`, the coefficient isomorphism `inflCoeff` under full two-power
torsion over `K_S`, and inflation of continuous cochains. Statements and proofs are G-C's verbatim
up to that substitution (namespace `…CentralBridge.Gen`). G-C's `Ecurve ℓ` lemmas are the instances
`E := Ecurve ℓ`; a later cleanup makes them one-line instances (one copy).
-/

noncomputable section

namespace ZInQ.Manuscript.RC53Assist.CentralBridge.Gen

open NumberField IsDedekindDomain WeierstrassCurve TauCeti
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Contrib.RC53Assist.Finiteness ZInQ.Manuscript.RC53Assist.CentralUniversal
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Manuscript.RC53Assist.QuadraticDescent
open ZInQ.Manuscript.RC53Assist.CentralBridge (inflGroupHom inflGroupHom_surjective ksEmb ksEmb_galS)

/-- Two affine points with equal coordinates are equal. -/
private theorem some_eq_some {F : Type} [Field F] [DecidableEq F] {W' : WeierstrassCurve.Affine F}
    {x y x' y' : F} (h : W'.Nonsingular x y) (h' : W'.Nonsingular x' y') (hx : x = x')
    (hy : y = y') : (Affine.Point.some x y h : W'.Point) = Affine.Point.some x' y' h' := by
  subst hx hy
  rfl

section Groups

variable (k : ℤ) (S : Set (HeightOneSpectrum (𝓞 (QuadraticField k))))

/-- The `K`-algebra structure of `K_S`, named directly. -/
local instance inflAlgKS : Algebra (QuadraticField k) (KS (QuadraticField k) S) :=
  (unramifiedOutside _ S).algebra'

local instance inflSMulKS : SMul (QuadraticField k) (KS (QuadraticField k) S) := Algebra.toSMul

local instance inflModuleKS : Module (QuadraticField k) (KS (QuadraticField k) S) :=
  Algebra.toModule

local instance inflTowerKS :
    IsScalarTower (QuadraticField k) (QuadraticField k) (KS (QuadraticField k) S) :=
  IntermediateField.isScalarTower _

variable (E : WeierstrassCurve ℚ)

/-- Equality in `ℚ̄` is decided classically, as for the points of `E(ℚˢ)`. -/
local instance (priority := high) inflDecEqAlgQ : DecidableEq (AlgebraicClosure ℚ) :=
  fun a b => Classical.propDecidable (a = b)

open scoped Classical in
/-- The point map along `ksEmb k S`, for the curve `W = E_K` over `K`. -/
def ksPtMap : Pt (QuadraticField k) S (E.baseChange (QuadraticField k)) →+
    ((E.baseChange (QuadraticField k)).baseChange (SeparableClosure ℚ)).toAffine.Point :=
  Affine.Point.map (W' := (E.baseChange (QuadraticField k)).toAffine) (ksEmb k S)

open scoped Classical in
theorem ksPtMap_injective : Function.Injective (ksPtMap k S E) :=
  Affine.Point.map_injective (W' := (E.baseChange (QuadraticField k)).toAffine) (ksEmb k S)

open scoped Classical in
/-- **Points of `W = E_K` over `K_S`, sent to `E(ℚˢ)`** along `ksEmb k S` (the curve
`(E_K)_{ℚˢ}` is `E_{ℚˢ}`). -/
def inflPt : Pt (QuadraticField k) S (E.baseChange (QuadraticField k)) →+
    E.PointCoeff :=
  (E.pointCoeffEquiv : (E.baseChange (SeparableClosure ℚ)).toAffine.Point →+
    E.PointCoeff).comp (ksPtMap k S E)

open scoped Classical in
theorem inflPt_apply (P : Pt (QuadraticField k) S (E.baseChange (QuadraticField k))) :
    inflPt k S E P = E.pointCoeffEquiv (ksPtMap k S E P) :=
  rfl

open scoped Classical in
/-- **`inflPt` is equivariant.** -/
theorem inflPt_galS (σ : galK (sqrtK k))
    (P : Pt (QuadraticField k) S (E.baseChange (QuadraticField k))) :
    inflPt k S E (Affine.Point.map (galS _ S (inflGroupHom k S σ)).toAlgHom P) =
      (σ : AbsoluteGaloisGroup ℚ) • inflPt k S E P := by
  rw [inflPt_apply, inflPt_apply]
  refine (congrArg E.pointCoeffEquiv ?_).trans
    (WeierstrassCurve.smul_pointCoeffEquiv E (σ : AbsoluteGaloisGroup ℚ)
      (ksPtMap k S E P)).symm
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · exact some_eq_some _ _ (ksEmb_galS k S σ x) (ksEmb_galS k S σ y)

open scoped Classical in
theorem inflPt_mem
    (P : twoPowTorsion (QuadraticField k) S (E.baseChange (QuadraticField k))) :
    inflPt k S E P ∈ AddCommGroup.primaryComponent E.PointCoeff 2 := by
  obtain ⟨n, hn⟩ := P.2
  exact AddCommGroup.mem_primaryComponent.mpr ⟨n, by rw [← map_nsmul, hn, map_zero]⟩

/-- `E(K_S)[2^∞] → E(ℚˢ)[2^∞]` along `ksEmb k S`. -/
def inflCoeffHom : twoPowTorsion (QuadraticField k) S (E.baseChange (QuadraticField k)) →+
    TwoPowerCoeff E :=
  ((inflPt k S E).comp (twoPowTorsion _ S _).subtype).codRestrict _ (inflPt_mem k S E)

theorem inflCoeffHom_injective : Function.Injective (inflCoeffHom k S E) := by
  classical
  intro P Q h
  exact Subtype.ext (ksPtMap_injective k S E
    (E.pointCoeffEquiv.injective (congrArg Subtype.val h)))

open scoped Classical in
/-- **Counting at level `2^n`**: with full `2^n`-torsion over `K_S`, every point of `E(ℚˢ)[2^n]`
comes from `E(K_S)[2^n]`; both have `4^n` points. -/
theorem exists_map_ksEmb_eq [(E.baseChange (QuadraticField k)).IsElliptic]
    (hFull : ∀ n : ℕ,
      FullTorsion (QuadraticField k) S (E.baseChange (QuadraticField k)) (2 ^ n))
    (n : ℕ) (Q : (E.baseChange (SeparableClosure ℚ)).toAffine.Point)
    (hQ : (2 ^ n : ℕ) • Q = 0) :
    ∃ P : Pt (QuadraticField k) S (E.baseChange (QuadraticField k)),
      (2 ^ n : ℕ) • P = 0 ∧ ksPtMap k S E P = Q := by
  have : (E.baseChange (SeparableClosure ℚ)).IsElliptic :=
    inferInstanceAs
      ((E.baseChange (QuadraticField k)).baseChange (SeparableClosure ℚ)).IsElliptic
  have hcard : Nat.card (AddSubgroup.torsionBy
      (E.baseChange (SeparableClosure ℚ)).toAffine.Point ((2 ^ n : ℕ) : ℤ)) =
      (2 ^ n) ^ 2 := by
    have h := WeierstrassCurve.Affine.natCard_torsionBy
      (E.baseChange (SeparableClosure ℚ)).toAffine (n := ((2 ^ n : ℕ) : ℤ)) (by simp)
    rw [Int.natAbs_natCast] at h
    exact h
  have : Finite (AddSubgroup.torsionBy
      (E.baseChange (SeparableClosure ℚ)).toAffine.Point ((2 ^ n : ℕ) : ℤ)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  have hbij : Function.Bijective fun P : TorsS (QuadraticField k) S
      (E.baseChange (QuadraticField k)) ((2 ^ n : ℕ) : ℤ) =>
      (⟨ksPtMap k S E P.1, AddSubgroup.torsionBy.nsmul_iff.mpr
        ((map_nsmul (ksPtMap k S E) (2 ^ n) P.1).symm.trans ((congrArg (ksPtMap k S E)
          (AddSubgroup.torsionBy.nsmul_iff.mp P.2)).trans (map_zero _)))⟩ :
        AddSubgroup.torsionBy (E.baseChange (SeparableClosure ℚ)).toAffine.Point
          ((2 ^ n : ℕ) : ℤ)) :=
    Function.Injective.bijective_of_nat_card_le
      (fun P P' h => Subtype.ext (ksPtMap_injective k S E (congrArg Subtype.val h)))
      (by rw [hcard]; exact (hFull n).ge)
  obtain ⟨P, hP⟩ := hbij.2 ⟨Q, AddSubgroup.torsionBy.nsmul_iff.mpr hQ⟩
  exact ⟨P.1, AddSubgroup.torsionBy.nsmul_iff.mp P.2, congrArg Subtype.val hP⟩

theorem inflCoeffHom_surjective [(E.baseChange (QuadraticField k)).IsElliptic]
    (hFull : ∀ n : ℕ,
      FullTorsion (QuadraticField k) S (E.baseChange (QuadraticField k)) (2 ^ n)) :
    Function.Surjective (inflCoeffHom k S E) := by
  classical
  intro m
  obtain ⟨n, hn⟩ := AddCommGroup.mem_primaryComponent.mp m.2
  obtain ⟨P, hP, hPQ⟩ := exists_map_ksEmb_eq k S E hFull n (E.pointCoeffEquiv.symm m)
    (by rw [← map_nsmul, hn, map_zero])
  refine ⟨⟨P, n, hP⟩, Subtype.ext ?_⟩
  change E.pointCoeffEquiv (ksPtMap k S E P) = m
  rw [hPQ, AddEquiv.apply_symm_apply]

variable [(E.baseChange (QuadraticField k)).IsElliptic]
  (hFull : ∀ n : ℕ,
    FullTorsion (QuadraticField k) S (E.baseChange (QuadraticField k)) (2 ^ n))

/-- **`E(K_S)[2^∞] ≃ E(ℚˢ)[2^∞]`** along `ksEmb k S`, for `E` with full two-power torsion over
`K_S`. -/
def inflCoeff : twoPowTorsion (QuadraticField k) S (E.baseChange (QuadraticField k)) ≃+
    TwoPowerCoeff E :=
  AddEquiv.ofBijective (inflCoeffHom k S E)
    ⟨inflCoeffHom_injective k S E, inflCoeffHom_surjective k S E hFull⟩

/-- **`inflCoeff` is equivariant** along `inflGroupHom k S`. -/
theorem inflCoeff_smul (σ : galK (sqrtK k))
    (m : twoPowTorsion (QuadraticField k) S (E.baseChange (QuadraticField k))) :
    inflCoeff k S E hFull (inflGroupHom k S σ • m) = σ • inflCoeff k S E hFull m := by
  apply Subtype.ext
  rw [Subgroup.smul_def, coe_smul_twoPowerCoeff]
  exact inflPt_galS k S E σ m.1

/-- **Inflation** `C^•(G_{K,S}, E(K_S)[2^∞]) → C^•(G_K, E(ℚˢ)[2^∞])`, `c ↦ inflCoeff ∘ c ∘ φⁿ`
for `φ = inflGroupHom k S`. -/
def inflCochains :
    contCochains ℤ (GKS (QuadraticField k) S)
        (twoPowTorsion (QuadraticField k) S (E.baseChange (QuadraticField k))) ⟶
      contCochains ℤ (galK (sqrtK k)) (TwoPowerCoeff E) :=
  contCochainsMap (inflGroupHom k S) (inflCoeff k S E hFull).toAddMonoidHom.toIntLinearMap
    continuous_of_discreteTopology fun σ m => inflCoeff_smul k S E hFull σ m

/-- **Inflation on the complexes extended by zero**. -/
def inflHom :
    (natCx (contCochains ℤ (GKS (QuadraticField k) S)
        (twoPowTorsion (QuadraticField k) S (E.baseChange (QuadraticField k))))).toCC ⟶
      (natCx (contCochains ℤ (galK (sqrtK k)) (TwoPowerCoeff E))).toCC :=
  GHom.toCC (natHom (inflCochains k S E hFull))

theorem inflHom_apply (j : ℕ)
    (c : (contCochains ℤ (GKS (QuadraticField k) S)
      (twoPowTorsion (QuadraticField k) S (E.baseChange (QuadraticField k)))).X j)
    (x : Fin j → galK (sqrtK k)) :
    cochainFun (k := ℤ) (G := galK (sqrtK k)) (M := TwoPowerCoeff E) (j := j)
        (((inflHom k S E hFull).f (Int.ofNat j)).hom c) x =
      inflCoeff k S E hFull (cochainFun c fun i => inflGroupHom k S (x i)) :=
  rfl

/-- The degree-`j` component of `inflHom` is that of `inflCochains`. -/
theorem inflHom_f_ofNat (j : ℕ)
    (c : (contCochains ℤ (GKS (QuadraticField k) S)
      (twoPowTorsion (QuadraticField k) S (E.baseChange (QuadraticField k)))).X j) :
    ((inflHom k S E hFull).f (Int.ofNat j)).hom c = ((inflCochains k S E hFull).f j).hom c :=
  rfl

/-- **A `1`-cochain whose inflation is a coboundary is a coboundary**: `G_K → G_{K,S}` is
surjective and `inflCoeff` is an equivariant bijection. -/
theorem mem_contB1_of_inflCochains
    (a : contCochain ℤ (GKS (QuadraticField k) S)
      (twoPowTorsion (QuadraticField k) S (E.baseChange (QuadraticField k))) 1)
    (h : ((inflCochains k S E hFull).f 1).hom a ∈
      contB1 ℤ (galK (sqrtK k)) (TwoPowerCoeff E)) :
    a ∈ contB1 ℤ (GKS (QuadraticField k) S)
      (twoPowTorsion (QuadraticField k) S (E.baseChange (QuadraticField k))) := by
  have h' := h
  simp only [contB1] at h'
  obtain ⟨c, hc⟩ := h'
  simp only [contB1, LinearMap.mem_range]
  refine ⟨constCochain ((inflCoeff k S E hFull).symm (cfun c default)), ?_⟩
  apply Subtype.ext
  funext g
  change cfun (contD ℤ _ _ 0 (constCochain _)) g = cfun a g
  rw [cfun_contD_constCochain]
  obtain ⟨σ, hσ⟩ := inflGroupHom_surjective k S (g 0)
  have hg : (fun _ : Fin 1 => inflGroupHom k S σ) = g := by
    funext i
    rw [Subsingleton.elim i 0, hσ]
  have h2 : inflCoeff k S E hFull (cfun a g) = σ • cfun c default - cfun c default := by
    rw [← hg]
    exact (congrArg (fun b => cfun b fun _ => σ) hc).symm.trans (contD_zero_apply c _)
  apply (inflCoeff k S E hFull).injective
  rw [h2, map_sub, ← hσ, inflCoeff_smul, AddEquiv.apply_symm_apply]

/-- `mem_contB1_of_inflCochains`, for the degree-one component of `inflHom`. -/
theorem mem_contB1_of_inflHom
    (a : contCochain ℤ (GKS (QuadraticField k) S)
      (twoPowTorsion (QuadraticField k) S (E.baseChange (QuadraticField k))) 1)
    (h : ((inflHom k S E hFull).f (Int.ofNat 1)).hom a ∈
      contB1 ℤ (galK (sqrtK k)) (TwoPowerCoeff E)) :
    a ∈ contB1 ℤ (GKS (QuadraticField k) S)
      (twoPowTorsion (QuadraticField k) S (E.baseChange (QuadraticField k))) :=
  mem_contB1_of_inflCochains k S E hFull a (inflHom_f_ofNat k S E hFull 1 a ▸ h)

/-- **Invariants correspond under `inflCoeff`.** -/
theorem mem_invariantsSub_iff_inflCoeff_mem
    (m : twoPowTorsion (QuadraticField k) S (E.baseChange (QuadraticField k))) :
    m ∈ invariantsSub ℤ (GKS (QuadraticField k) S)
        (twoPowTorsion (QuadraticField k) S (E.baseChange (QuadraticField k))) ↔
      inflCoeff k S E hFull m ∈ invariantsSub ℤ (galK (sqrtK k)) (TwoPowerCoeff E) := by
  rw [mem_invariantsSub, mem_invariantsSub]
  constructor
  · intro hm σ
    rw [← inflCoeff_smul, hm]
  · intro hm g
    obtain ⟨σ, rfl⟩ := inflGroupHom_surjective k S g
    apply (inflCoeff k S E hFull).injective
    rw [inflCoeff_smul, hm]

include hFull in
/-- **The kernel of `G_K → G_{K,S}` acts trivially on `E(ℚˢ)[2^∞]`.** -/
theorem smul_eq_self_of_inflGroupHom_eq_one {σ : galK (sqrtK k)} (hσ : inflGroupHom k S σ = 1)
    (m : TwoPowerCoeff E) : σ • m = m := by
  obtain ⟨m, rfl⟩ := (inflCoeff k S E hFull).surjective m
  rw [← inflCoeff_smul, hσ, one_smul]

end Groups

end ZInQ.Manuscript.RC53Assist.CentralBridge.Gen
