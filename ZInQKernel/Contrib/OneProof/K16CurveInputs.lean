import ZInQKernel.Contrib.OneProof.K16ActivePlaceInputsSystem
import ZInQKernel.Contrib.OneProof.K16ConeDataCycPlaces

/-!
# K16 lane L4, edition 6: the curve and family inputs as one structure

`K16CurveInputs` collects, at one odd place `v` of the K16 setting (decomposition group
`D = katoOddPlaceD`, inertia `I = katoOddPlaceI`, `α` the square root of the strict uniformizer),
the inputs that are data of the elliptic curve and of the family, as named `Prop` fields, in exactly
the form the L4 theorems consume them:

* `rank`, `cont`: `T` is a free `ℤ₂`-module of rank `2` with a `2`-adically continuous action of
  `D`; its reductions are the level modules `tateLevel ρT cont n = T/2ⁿT`.
* `charpoly` (good places): the characteristic polynomial of the arithmetic Frobenius `Fr₀` on
  `T = T₂E` is `X² - a X + q`, with `a : ℤ` an integer parameter.
* `nos` (good places): Néron–Ogg–Shafarevich, inertia acts trivially on every `T/2ⁿT`.
* `frob`: the Galois action on `T` of the chosen Frobenius lift `Φ ∈ D` is `Fr₀`.
* `quad_open`, `quad_fix`, `quad_neg` (active places): the quadratic character `ε : D →* ℤˣ` of the
  family constituent at `v` has open kernel and restricts on `I` to the ramified quadratic character:
  `+1` on `σ ∈ I` fixing `α = √ϖ`, `-1` on `σ ∈ I` moving `α`.

Candidate locators, **to be read** (not read in this lane, not cited as read): for `nos`,
Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Thm. VII.7.1; for `charpoly`, ibid.,
Prop. V.2.3 / Thm. V.2.3.1 together with Prop. VII.3.1(b).

Derived forms used downstream:
* `K16CurveInputs.hchar` (the `hchar` argument of `inactive_cycCone_det`, `inactive_hφ`,
  `ofEtaleCycInactive`), `inactive_cycCone_det_ofCurve`, `inactive_hφ_ofCurve`;
* `K16CurveInputs.hTI`, `K16CurveInputs.tateLevel_htriv` (the trivial-action hypothesis of the
  level files for `N = tateLevel ρT hT n`);
* `tateCoordEquiv b n : T/2ⁿT ≃+ (ι → ZMod 2ⁿ)` and `K16CurveInputs.hFr` (the `hFr` argument of the
  level files, for `N = tateLevel ρT hT n`, `eN = tateCoordEquiv b n`, `Fr = qinv • Fr₀`);
* `activePlaceSystemOfCurve`: the concrete active summand with `hTI`, `hε`, `hεfix`, `hεneg` taken
  from the structure.
-/

noncomputable section

open CategoryTheory NumberField IsLocalRing Polynomial
open ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre ZInQ.Manuscript.RC.KatoSupport
  ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.TwoAdicInertia

namespace ZInQ.Contrib.K16LocalCone

/-! ### Coordinates on `T/2ⁿT` -/

section Coord

variable {T : Type} [AddCommGroup T] [Module ℤ_[2] T] {ι : Type} [Fintype ι]
  (b : Module.Basis ι ℤ_[2] T)

/-- The coordinates mod `2ⁿ` of a basis. -/
def tateCoordHom (n : ℕ) : T →+ (ι → ZMod (2 ^ n)) where
  toFun x i := PadicInt.toZModPow n (b.repr x i)
  map_zero' := by
    funext i
    simp
  map_add' x y := by
    funext i
    simp

omit [Fintype ι] in
theorem tateCoordHom_apply (n : ℕ) (x : T) (i : ι) :
    tateCoordHom b n x i = PadicInt.toZModPow n (b.repr x i) := rfl

theorem toZModPow_two_pow (n : ℕ) : PadicInt.toZModPow n ((2 : ℤ_[2]) ^ n) = 0 := by
  rw [map_pow, map_ofNat]
  exact_mod_cast ZMod.natCast_self (2 ^ n)

theorem ker_tateCoordHom (n : ℕ) : (tateCoordHom b n).ker = twoPowSub T n := by
  ext x
  rw [AddMonoidHom.mem_ker, mem_twoPowSub]
  constructor
  · intro h
    have hi : ∀ i, b.repr x i ∈ RingHom.ker (PadicInt.toZModPow n : ℤ_[2] →+* ZMod (2 ^ n)) :=
      fun i => congrFun h i
    simp only [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hi
    choose c hc using hi
    refine ⟨∑ i, c i • b i, ?_⟩
    conv_rhs => rw [← b.sum_repr x]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hc i, ← Nat.cast_smul_eq_nsmul ℤ_[2], smul_smul, Nat.cast_pow, Nat.cast_ofNat]
  · rintro ⟨y, rfl⟩
    funext i
    rw [tateCoordHom_apply, ← Nat.cast_smul_eq_nsmul ℤ_[2], map_smul, Finsupp.smul_apply,
      smul_eq_mul, map_mul, Nat.cast_pow, Nat.cast_ofNat, toZModPow_two_pow, zero_mul]
    rfl

theorem tateCoordHom_surjective (n : ℕ) : Function.Surjective (tateCoordHom b n) := by
  intro v
  refine ⟨b.equivFun.symm (fun i => ((v i).val : ℤ_[2])), ?_⟩
  funext i
  rw [tateCoordHom_apply, ← b.equivFun_apply, LinearEquiv.apply_symm_apply, map_natCast,
    ZMod.natCast_zmod_val]

/-- **`T/2ⁿT ≃+ (ι → ZMod 2ⁿ)`** by the coordinates of a basis. -/
def tateCoordEquiv (n : ℕ) : (T ⧸ twoPowSub T n) ≃+ (ι → ZMod (2 ^ n)) :=
  (QuotientAddGroup.quotientAddEquivOfEq (ker_tateCoordHom b n).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (tateCoordHom_surjective b n))

theorem tateCoordEquiv_mk (n : ℕ) (x : T) :
    tateCoordEquiv b n (x : T ⧸ twoPowSub T n) = tateCoordHom b n x := rfl

/-- The coordinates of `Fr x` mod `2ⁿ` are `[Fr mod 2ⁿ] · (coordinates of x)`. -/
theorem tateCoordHom_linear [DecidableEq ι] (n : ℕ) (Fr : T →ₗ[ℤ_[2]] T) (x : T) :
    tateCoordHom b n (Fr x) = (frModMatrix b Fr n).mulVec (tateCoordHom b n x) := by
  funext i
  rw [tateCoordHom_apply, ← LinearMap.toMatrix_mulVec_repr b b Fr x, frModMatrix]
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, tateCoordHom_apply]

end Coord

/-! ### The structure -/

section Place

variable (K : Type) [Field K] [NumberField K] {M : ℕ} [NeZero M]
variable (v : oddClosedSupport K M)

variable (Ω : Type) [Field Ω] [Algebra (katoOddPlaceLocalRing K v) Ω]
  [Algebra (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) Ω]

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra

variable (Ω' : Type) [Field Ω'] [Algebra (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (FractionRing (katoOddPlaceLocalRing K v)) Ω']
  [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (katoOddPlaceStrict K v Ω) Ω']
  [IsScalarTower (katoOddPlaceStrict K v Ω) (FractionRing (katoOddPlaceStrict K v Ω)) Ω']

variable [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsSepClosure (FractionRing (katoOddPlaceStrict K v Ω)) Ω']

/-- **The curve and family inputs at one odd place `v`.** Parameters: the curve's Tate module `T`
with its Galois action `ρT`, the arithmetic Frobenius `Fr₀ : T →ₗ T`, the integers `a = a_q` and
`q`, the chosen Frobenius lift `Φ ∈ D`, the place type (`good`, `active`), and the quadratic
character `ε : D →* ℤˣ` of the family constituent at `v` (any value, e.g. `1`, at inactive
places). Each field is a `Prop` in the form consumed by the L4 theorems. -/
structure K16CurveInputs {T : Type} [AddCommGroup T] [Module ℤ_[2] T] [Module.Free ℤ_[2] T]
    [Module.Finite ℤ_[2] T]
    (ρT : katoOddPlaceD K v Ω Ω' →* AddMonoid.End T) (Fr₀ : T →ₗ[ℤ_[2]] T) (a : ℤ) (q : ℕ)
    (Φ : katoOddPlaceD K v Ω Ω') (good active : Prop)
    (ε : katoOddPlaceD K v Ω Ω' →* ℤˣ) : Prop where
  /-- `T` has rank `2` over `ℤ₂`. -/
  rank : Module.finrank ℤ_[2] T = 2
  /-- The action of `D` on `T` is continuous for the `2`-adic topology. -/
  cont : IsTwoAdicContinuous ρT
  /-- Characteristic polynomial of Frobenius at a good place (candidate locators, to be read:
  Silverman AEC 2nd ed. Prop. V.2.3 / Thm. V.2.3.1 with Prop. VII.3.1(b)). -/
  charpoly : good → Fr₀.charpoly = X ^ 2 - C ((a : ℤ) : ℤ_[2]) * X + C ((q : ℕ) : ℤ_[2])
  /-- Néron–Ogg–Shafarevich at a good place: inertia acts trivially on every `T/2ⁿT` (candidate
  locator, to be read: Silverman AEC 2nd ed. Thm. VII.7.1). -/
  nos : good → ∀ n : ℕ, ∀ σ ∈ katoOddPlaceI K v Ω Ω', ∀ x : T, ρT σ x - x ∈ twoPowSub T n
  /-- The Galois action of the Frobenius lift `Φ` on `T` is the arithmetic Frobenius `Fr₀`. -/
  frob : ∀ x : T, ρT Φ x = Fr₀ x
  /-- The quadratic character at an active place has open kernel. -/
  quad_open : active → IsOpen (ε.ker : Set (katoOddPlaceD K v Ω Ω'))
  /-- At an active place `ε` is `+1` on inertia elements fixing `α = √ϖ`. -/
  quad_fix : active → ∀ σ ∈ katoOddPlaceI K v Ω Ω',
    (σ : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v))) (katoOddPlaceSqrtUniformizer K v Ω Ω') =
      katoOddPlaceSqrtUniformizer K v Ω Ω' → ε σ = 1
  /-- At an active place `ε` is `-1` on inertia elements moving `α`. -/
  quad_neg : active → ∀ σ ∈ katoOddPlaceI K v Ω Ω',
    (σ : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v))) (katoOddPlaceSqrtUniformizer K v Ω Ω') ≠
      katoOddPlaceSqrtUniformizer K v Ω Ω' → ε σ = -1

variable {K v Ω Ω'}

namespace K16CurveInputs

variable {T : Type} [AddCommGroup T] [Module ℤ_[2] T] [Module.Free ℤ_[2] T] [Module.Finite ℤ_[2] T]
  {ρT : katoOddPlaceD K v Ω Ω' →* AddMonoid.End T} {Fr₀ : T →ₗ[ℤ_[2]] T} {a : ℤ} {q : ℕ}
  {Φ : katoOddPlaceD K v Ω Ω'} {good active : Prop} {ε : katoOddPlaceD K v Ω Ω' →* ℤˣ}

omit [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
  (FractionRing (katoOddPlaceStrict K v Ω)) Ω'] in
/-- The `hchar` argument of the inactive-place theorems (`a` cast from `ℤ`). -/
theorem hchar (h : K16CurveInputs K v Ω Ω' ρT Fr₀ a q Φ good active ε) (hg : good) :
    Fr₀.charpoly = X ^ 2 - C ((a : ℤ) : ℤ_[2]) * X + C ((q : ℕ) : ℤ_[2]) :=
  h.charpoly hg

omit [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
  (FractionRing (katoOddPlaceStrict K v Ω)) Ω'] in
/-- The `hTI` argument of the concrete active summand. -/
theorem hTI (h : K16CurveInputs K v Ω Ω' ρT Fr₀ a q Φ good active ε) (hg : good) :
    ∀ n, ∀ σ ∈ katoOddPlaceI K v Ω Ω', ∀ x : T, ρT σ x - x ∈ twoPowSub T n :=
  h.nos hg

omit [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
  (FractionRing (katoOddPlaceStrict K v Ω)) Ω'] in
/-- Inertia acts trivially on the level module `tateLevel ρT hT n` (the `htriv` hypothesis of the
level files, in subgroup-action form). -/
theorem tateLevel_htriv (h : K16CurveInputs K v Ω Ω' ρT Fr₀ a q Φ good active ε) (hg : good)
    (hT : IsTwoAdicContinuous ρT) (n : ℕ) :
    ∀ σ ∈ katoOddPlaceI K v Ω Ω', ∀ y : (tateLevel ρT hT n).obj.V,
      ((tateLevel ρT hT n).obj.ρ σ).asHom.hom y = y :=
  tateLevel_trivial ρT hT (katoOddPlaceI K v Ω Ω') n (h.nos hg n)

omit [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
  (FractionRing (katoOddPlaceStrict K v Ω)) Ω'] in
/-- **The `hFr` argument of the level files** for `N = tateLevel ρT hT n` with the coordinates of a
basis: `eN (qinv • Φ·m) = [qinv · Fr₀ mod 2ⁿ] · eN m`. -/
theorem hFr (h : K16CurveInputs K v Ω Ω' ρT Fr₀ a q Φ good active ε)
    (hT : IsTwoAdicContinuous ρT) {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℤ_[2] T) (n qinv : ℕ) (m : (tateLevel ρT hT n).obj.V) :
    tateCoordEquiv b n (qinv • ((tateLevel ρT hT n).obj.ρ Φ).asHom.hom m) =
      (frModMatrix b ((qinv : ℤ_[2]) • Fr₀) n).mulVec (tateCoordEquiv b n m) := by
  induction m using QuotientAddGroup.induction_on with
  | H x =>
    have e1 : qinv • ((tateLevel ρT hT n).obj.ρ Φ).asHom.hom (x : T ⧸ twoPowSub T n) =
        (((qinv : ℤ_[2]) • Fr₀) x : T ⧸ twoPowSub T n) := by
      rw [tateLevel_ρ_mk, h.frob, LinearMap.smul_apply, Nat.cast_smul_eq_nsmul]
      rfl
    rw [e1, tateCoordEquiv_mk, tateCoordEquiv_mk, tateCoordHom_linear]

end K16CurveInputs

/-! ### Consumers -/

section Consumers

variable {T : Type} [AddCommGroup T] [Module ℤ_[2] T] [Module.Free ℤ_[2] T] [Module.Finite ℤ_[2] T]
  {ρT : katoOddPlaceD K v Ω Ω' →* AddMonoid.End T} {Fr₀ : T →ₗ[ℤ_[2]] T} {a : ℤ} {q : ℕ}
  {Φ : katoOddPlaceD K v Ω Ω'} {good active : Prop} {ε : katoOddPlaceD K v Ω Ω' →* ℤˣ}

omit [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
  (FractionRing (katoOddPlaceStrict K v Ω)) Ω'] in
/-- `det ψ_q = E_q(χ)` at a good inactive place, with the characteristic polynomial from the curve
inputs. -/
theorem inactive_cycCone_det_ofCurve (h : K16CurveInputs K v Ω Ω' ρT Fr₀ a q Φ good active ε)
    (hg : good) (b : Module.Basis (Fin 2) ℤ_[2] T) (χq qinv : ℤ_[2]) (hχ : χq ^ 2 = 1)
    (hqinv : (q : ℤ_[2]) * qinv = 1) (σ : cycIwasawaRingˣ) :
    LinearMap.det (cycCone (inactiveFr Fr₀ χq qinv) σ) =
      1 - algebraMap ℤ_[2] cycIwasawaRing (((a : ℤ) : ℤ_[2]) * χq * qinv) *
          ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) +
        algebraMap ℤ_[2] cycIwasawaRing qinv * ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) ^ 2 :=
  inactive_cycCone_det b Fr₀ ((a : ℤ) : ℤ_[2]) q (h.hchar hg) χq qinv hχ hqinv σ

omit [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
  (FractionRing (katoOddPlaceStrict K v Ω)) Ω'] in
/-- `hφ` at a good inactive place, with the characteristic polynomial from the curve inputs. -/
theorem inactive_hφ_ofCurve (h : K16CurveInputs K v Ω Ω' ρT Fr₀ a q Φ good active ε)
    (hg : good) (b : Module.Basis (Fin 2) ℤ_[2] T) (χq qinv : ℤ_[2]) (hχ : χq ^ 2 = 1)
    (hqinv : (q : ℤ_[2]) * qinv = 1) (hq : Odd (q : ℤ)) (hq1 : (q : ℤ) ^ 2 ≠ 1)
    (R : Type) [CommRing R] [IsDomain R] [Algebra cycIwasawaRing R]
    (hR : Function.Injective (algebraMap cycIwasawaRing R)) :
    Function.Injective
      ((cycCone (inactiveFr Fr₀ χq qinv) (cycFrobUnit (q : ℤ) hq)).baseChange R) :=
  inactive_hφ b Fr₀ ((a : ℤ) : ℤ_[2]) q (h.hchar hg) χq qinv hχ hqinv hq hq1 R hR

end Consumers

section Active

variable [HasDerivedCategory.{0} AddCommGrpCat.{0}]

variable {T : Type} [AddCommGroup T] [Module ℤ_[2] T] [Module.Free ℤ_[2] T] [Module.Finite ℤ_[2] T]
  {ρT : katoOddPlaceD K v Ω Ω' →* AddMonoid.End T} {Fr₀ : T →ₗ[ℤ_[2]] T} {a : ℤ} {q : ℕ}
  {Φ : katoOddPlaceD K v Ω Ω'} {good active : Prop} {ε : katoOddPlaceD K v Ω Ω' →* ℤˣ}

/-- **The concrete active summand with the curve and family inputs**: `activePlaceSystemConcrete`
with `hTI` from `nos` and `hε`, `hεfix`, `hεneg` from the quadratic-character fields. -/
def activePlaceSystemOfCurve (h : K16CurveInputs K v Ω Ω' ρT Fr₀ a q Φ good active ε)
    (hg : good) (ha : active) (hT : IsTwoAdicContinuous ρT)
    {χ : ∀ n, katoOddPlaceD K v Ω Ω' →* (ZMod (2 ^ (n + 2)))ˣ}
    (hχ : ∀ n, IsOpen ((χ n).ker : Set (katoOddPlaceD K v Ω Ω'))) (hc : IsCycCharCompat χ)
    (hχI : ∀ n, ∀ σ ∈ katoOddPlaceI K v Ω Ω', χ n σ = 1) (i : ℤ) :
    ActiveErrorSystem cycIwasawaRing :=
  activePlaceSystemConcrete K v Ω Ω' ρT hT (h.hTI hg) hχ hc hχI ε (h.quad_open ha)
    (h.quad_fix ha) (h.quad_neg ha) i

end Active

end Place

end ZInQ.Contrib.K16LocalCone
