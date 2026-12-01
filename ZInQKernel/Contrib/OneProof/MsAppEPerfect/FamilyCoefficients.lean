import ZInQKernel.Contrib.OneProof.AppEK1.PositivePerfection
import ZInQKernel.Contrib.OneProof.MsAppEPerfect.GroupRingLocal

/-!
# The `(ℤ/2^i)[Γ_n][G]`-module structure of the family coefficients

Manuscript `diophantine_zq.tex`, tex 7386–7426, works with the coefficients of (K1) linearly over
`𝒪[G]` and `Λ[G]` ("For `B = 𝒪[G]` … `C⁺ ⊗ B ≃ B²[−1]`"). The family coefficients are
`M_{n,i} = ℤ[Γ_n × G](χ₀ψκ⁻¹) ⊗ E[2^i]` (`famTower`), on which the tower only lets `(ℤ/2^i)[Γ_n]`
act. Here, for `A_{k,i} = (ℤ/2^i)[Γ_{k+2}][G]` (`FamRing`):

1. `famRingAct`: the action of `A_{k,i}` on `M_{k,i}` extending the tower's `(ℤ/2^i)[Γ_{k+2}]`
   action, with `G` acting through `ℤ[Γ × G]`; it commutes with the Galois action and with the
   precision and level maps (`famRingAct_smul`, `prec_famRingAct`, `lev_famRingAct`), giving a
   `Module A_{k,i}` structure (`famModule`) and `SMulCommClass`.
2. Locality: `A_{k,i}` is local with nilpotent maximal ideal for `i ≠ 0`, and `2^i = 0` in it.
3. A printed leaf for `E[2^∞] ≅ (ℚ₂/ℤ₂)²` in the tree's terms (`SilvermanIII_6_4b_twoPower`).
4. From the leaf: `M_{k,i}` is free of rank `2` over `A_{k,i}` (`famBasis`), finite, and the
   transition maps are surjective with kernel `(ker ρ) • M`, semilinear along the reduction `ρ`
   of the group rings (`famDiagTrans`, `famPrecTrans`, `famLevTrans`); the same over the group
   rings `(ℤ/2^i)[Γ_{k+2}]` of the tower (`towerModule`).
-/

noncomputable section

namespace ZInQ.Contrib.MsAppEPerfect

open NumberField IsDedekindDomain
open ZInQ.Manuscript.AppEK1 ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef
  ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.AppEK1 ZInQ.Manuscript.RC.Even
open scoped TensorProduct

variable (E : WeierstrassCurve ℚ) {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)

/-! ### 1. The action of `(ℤ/2^i)[Γ_{k+2}][G]` -/

/-- **`A_{k,i} = (ℤ/2^i)[Γ_{k+2}][G]`.** -/
abbrev FamRing (k i : ℕ) : Type := MonoidAlgebra (GRing k i) (FamG fam)

/-- The integral group ring `ℤ[Γ_{k+2} × G]` of the family coefficients. -/
abbrev FamB (k : ℕ) : Type := MonoidAlgebra ℤ (GammaLevel (k + 2) × FamG fam)

/-- `G → ℤ[Γ_{k+2} × G]`, `g ↦ [(1, g)]`. -/
abbrev famGInc (k : ℕ) : FamG fam →* FamB fam k :=
  (MonoidAlgebra.of ℤ (GammaLevel (k + 2) × FamG fam)).comp
    (MonoidHom.inr (GammaLevel (k + 2)) (FamG fam))

/-- The coefficient module `M_{k,i} = ℤ[Γ_{k+2} × G](χ₀ψκ⁻¹) ⊗ E[2^i]` of the family tower
(definitionally `(famTower E fam hN).M k i`). -/
abbrev FamM (k i : ℕ) : Type :=
  CoefMod (FamB fam k) (famAction fam hN k) (Lev ℚ (familyPlaces fam) E i)

/-- The tower's action of `(ℤ/2^i)[Γ_{k+2}]` on `M_{k,i}`. -/
abbrev famGam (k i : ℕ) : GRing k i →+* Module.End ℤ (FamM E fam hN k i) :=
  coefGam E (famAction fam hN k) i (famGamma fam k)

/-- The tower's precision map `M_{k,i+1} → M_{k,i}`. -/
abbrev famPrec (k i : ℕ) : FamM E fam hN k (i + 1) →ₗ[ℤ] FamM E fam hN k i :=
  precMap E (famAction fam hN k) i

/-- The tower's level map `M_{k+1,i} → M_{k,i}`. -/
abbrev famLev (k i : ℕ) : FamM E fam hN (k + 1) i →ₗ[ℤ] FamM E fam hN k i :=
  coefChange (levelRing (k + 2) (FamG fam)) (famAction fam hN (k + 1)) (famAction fam hN k)

theorem famTower_M (k i : ℕ) : (famTower E fam hN).M k i = FamM E fam hN k i := rfl

theorem famTower_gam (k i : ℕ) : (famTower E fam hN).gam k i = famGam E fam hN k i := rfl

theorem famTower_prec (k i : ℕ) : (famTower E fam hN).prec k i = famPrec E fam hN k i := rfl

theorem famTower_lev (k i : ℕ) : (famTower E fam hN).lev k i = famLev E fam hN k i := rfl

theorem famPrec_gam (k i : ℕ) (r : GRing k (i + 1)) :
    famPrec E fam hN k i ∘ₗ famGam E fam hN k (i + 1) r =
      famGam E fam hN k i (precRed k i r) ∘ₗ famPrec E fam hN k i :=
  (famTower E fam hN).prec_gam k i r

theorem famLev_gam (k i : ℕ) (r : GRing (k + 1) i) :
    famLev E fam hN k i ∘ₗ famGam E fam hN (k + 1) i r =
      famGam E fam hN k i (levRed k i r) ∘ₗ famLev E fam hN k i :=
  (famTower E fam hN).lev_gam k i r

theorem famGam_smul (k i : ℕ) (r : GRing k i) (σ : GKS ℚ (familyPlaces fam))
    (m : FamM E fam hN k i) : famGam E fam hN k i r (σ • m) = σ • famGam E fam hN k i r m :=
  coefGam_smul E _ i _ r σ m

/-- `G` acting on `M_{k,i}` by multiplication by `[(1, g)]`. -/
def famGAct (k i : ℕ) : FamG fam →* Module.End ℤ (FamM E fam hN k i) :=
  (coefMulHom E (famAction fam hN k) i).toMonoidHom.comp (famGInc fam k)

theorem famGAct_apply (k i : ℕ) (g : FamG fam) :
    famGAct E fam hN k i g = coefMul (famAction fam hN k) (MonoidAlgebra.single (1, g) 1) :=
  rfl

theorem commute_coefMul {B : Type} [CommRing B] {S : Set (HeightOneSpectrum (𝓞 ℚ))}
    (β : GKS ℚ S →* Bˣ) (i : ℕ) (b b' : B) :
    Commute (coefMul β b : Module.End ℤ (CoefMod B β (Lev ℚ S E i))) (coefMul β b') :=
  (Commute.all b b').map (coefMulHom E β i)

theorem commute_gam_famGAct (k i : ℕ) (r : GRing k i) (g : FamG fam) :
    Commute (famGam E fam hN k i r) (famGAct E fam hN k i g) := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact Commute.zero_left _
  | add r s hr hs => rw [map_add]; exact hr.add_left hs
  | single γ c =>
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective c
    rw [coefGam_single, famGAct_apply]
    exact (Int.cast_commute m _).mul_left (commute_coefMul E _ i _ _)

/-- **The action of `A_{k,i} = (ℤ/2^i)[Γ_{k+2}][G]` on `M_{k,i}`**: `(ℤ/2^i)[Γ_{k+2}]` acts as in
the tower, `g ∈ G` by multiplication by `[(1, g)] ∈ ℤ[Γ_{k+2} × G]`. -/
def famRingAct (k i : ℕ) : FamRing fam k i →+* Module.End ℤ (FamM E fam hN k i) :=
  MonoidAlgebra.liftNCRingHom (famGam E fam hN k i) (famGAct E fam hN k i)
    (commute_gam_famGAct E fam hN k i)

theorem famRingAct_single (k i : ℕ) (g : FamG fam) (r : GRing k i) :
    famRingAct E fam hN k i (MonoidAlgebra.single g r) =
      famGam E fam hN k i r * famGAct E fam hN k i g :=
  MonoidAlgebra.liftNCRingHom_single _ _ _ _ _

/-- `famRingAct` extends the tower's action of `(ℤ/2^i)[Γ_{k+2}]`. -/
theorem famRingAct_single_one (k i : ℕ) (r : GRing k i) :
    famRingAct E fam hN k i (MonoidAlgebra.single 1 r) = (famTower E fam hN).gam k i r := by
  rw [famRingAct_single, map_one, mul_one]
  rfl

theorem famRingAct_single_one_left (k i : ℕ) (g : FamG fam) :
    famRingAct E fam hN k i (MonoidAlgebra.single g 1) =
      coefMul (famAction fam hN k) (MonoidAlgebra.single (1, g) 1) := by
  rw [famRingAct_single, map_one, one_mul]
  rfl

/-- **`famRingAct` commutes with the Galois action.** -/
theorem famRingAct_smul (k i : ℕ) (a : FamRing fam k i) (σ : GKS ℚ (familyPlaces fam))
    (m : FamM E fam hN k i) :
    famRingAct E fam hN k i a (σ • m) = σ • famRingAct E fam hN k i a m := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, LinearMap.add_apply, LinearMap.add_apply, ha, hb, smul_add]
  | single g r =>
    rw [famRingAct_single, Module.End.mul_apply, Module.End.mul_apply, famGAct_apply,
      coefMul_smul, famGam_smul]

/-- **`famRingAct` commutes with the precision maps**, along `(ℤ/2^{i+1})[Γ][G] → (ℤ/2^i)[Γ][G]`. -/
theorem prec_famRingAct (k i : ℕ) (a : FamRing fam k (i + 1)) :
    famPrec E fam hN k i ∘ₗ famRingAct E fam hN k (i + 1) a =
      famRingAct E fam hN k i (MonoidAlgebra.mapRingHom (FamG fam) (precRed k i) a) ∘ₗ
        famPrec E fam hN k i := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, ha, hb]
  | single g r =>
    rw [MonoidAlgebra.mapRingHom_single, famRingAct_single, famRingAct_single]
    change famPrec E fam hN k i ∘ₗ (famGam E fam hN k (i + 1) r ∘ₗ famGAct E fam hN k (i + 1) g) =
      (famGam E fam hN k i (precRed k i r) ∘ₗ famGAct E fam hN k i g) ∘ₗ famPrec E fam hN k i
    rw [← LinearMap.comp_assoc, famPrec_gam, LinearMap.comp_assoc, LinearMap.comp_assoc,
      famGAct_apply, famGAct_apply, precMap_coefMul']

theorem levelRing_famGInc (k : ℕ) (g : FamG fam) :
    levelRing (k + 2) (FamG fam) (famGInc fam (k + 1) g) = famGInc fam k g := by
  change levelRing (k + 2) (FamG fam) (MonoidAlgebra.single (1, g) 1) =
    MonoidAlgebra.single (1, g) 1
  rw [levelRing_single, map_one]

/-- **`famRingAct` commutes with the level maps**, along `(ℤ/2^i)[Γ_{n+1}][G] → (ℤ/2^i)[Γ_n][G]`. -/
theorem lev_famRingAct (k i : ℕ) (a : FamRing fam (k + 1) i) :
    famLev E fam hN k i ∘ₗ famRingAct E fam hN (k + 1) i a =
      famRingAct E fam hN k i (MonoidAlgebra.mapRingHom (FamG fam) (levRed k i) a) ∘ₗ
        famLev E fam hN k i := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, ha, hb]
  | single g r =>
    rw [MonoidAlgebra.mapRingHom_single, famRingAct_single, famRingAct_single]
    change famLev E fam hN k i ∘ₗ (famGam E fam hN (k + 1) i r ∘ₗ famGAct E fam hN (k + 1) i g) =
      (famGam E fam hN k i (levRed k i r) ∘ₗ famGAct E fam hN k i g) ∘ₗ famLev E fam hN k i
    rw [← LinearMap.comp_assoc, famLev_gam, LinearMap.comp_assoc, LinearMap.comp_assoc,
      famGAct_apply, famGAct_apply, coefChange_coefMul]
    congr 2
    exact congrArg _ (levelRing_famGInc fam k g)

/-- **`M_{k,i}` as an `A_{k,i}`-module.** -/
instance famModule (k i : ℕ) : Module (FamRing fam k i) (FamM E fam hN k i) :=
  Module.compHom _ (famRingAct E fam hN k i)

/-- **`(famTower E fam hN).M k i` as an `A_{k,i}`-module** (the same structure). -/
instance famModule' (k i : ℕ) : Module (FamRing fam k i) ((famTower E fam hN).M k i) :=
  famModule E fam hN k i

theorem famRing_smul_def (k i : ℕ) (a : FamRing fam k i) (m : FamM E fam hN k i) :
    a • m = famRingAct E fam hN k i a m :=
  rfl

instance famSMulComm (k i : ℕ) :
    SMulCommClass (GKS ℚ (familyPlaces fam)) (FamRing fam k i) (FamM E fam hN k i) where
  smul_comm σ a m := (famRingAct_smul E fam hN k i a σ m).symm

instance famSMulComm' (k i : ℕ) :
    SMulCommClass (GKS ℚ (familyPlaces fam)) (FamRing fam k i) ((famTower E fam hN).M k i) :=
  famSMulComm E fam hN k i

/-! ### 2. Locality of `A_{k,i}` -/

theorem isPGroup_gammaLevel (k : ℕ) : IsPGroup 2 (GammaLevel (k + 2)) :=
  IsPGroup.of_card (card_gammaLevel_two k)

theorem isPGroup_famG : IsPGroup 2 (FamG fam) := fun g => ⟨1, by rw [pow_one, sq, famG_mul_self]⟩

instance : Finite (FamG fam) := inferInstanceAs (Finite ((Fin fam.b → ZMod 2) → ℤˣ))

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem gRing_isLocalRing (k i : ℕ) (hi : i ≠ 0) : IsLocalRing (GRing k i) :=
  zmodGroupRing_isLocalRing 2 i hi (GammaLevel (k + 2)) (isPGroup_gammaLevel k)

theorem two_mem_maximalIdeal_of_nilpotent {R : Type*} [CommRing R] [IsLocalRing R] {n : ℕ}
    (h : (2 : R) ^ n = 0) : ((2 : ℕ) : R) ∈ IsLocalRing.maximalIdeal R := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, Nat.cast_ofNat]
  exact (show IsNilpotent (2 : R) from ⟨n, h⟩).not_isUnit

/-- **`A_{k,i}` is local** for `i ≠ 0`. -/
theorem famRing_isLocalRing (k i : ℕ) (hi : i ≠ 0) : IsLocalRing (FamRing fam k i) := by
  have := gRing_isLocalRing k i hi
  exact monoidAlgebra_isLocalRing 2 (GRing k i)
    (zmodGroupRing_maximalIdeal_isNilpotent 2 i hi _ (isPGroup_gammaLevel k))
    (two_mem_maximalIdeal_of_nilpotent (two_pow_GRing k i)) (FamG fam) (isPGroup_famG fam)

instance famRing_isLocalRing_succ (k i : ℕ) : IsLocalRing (FamRing fam k (i + 1)) :=
  famRing_isLocalRing fam k (i + 1) (Nat.succ_ne_zero i)

/-- **The maximal ideal of `A_{k,i}` is nilpotent** (`i ≠ 0`). -/
theorem famRing_maximalIdeal_isNilpotent (k i : ℕ) (hi : i ≠ 0) :
    letI := famRing_isLocalRing fam k i hi
    IsNilpotent (IsLocalRing.maximalIdeal (FamRing fam k i)) := by
  have := gRing_isLocalRing k i hi
  exact monoidAlgebra_maximalIdeal_isNilpotent 2 (GRing k i)
    (zmodGroupRing_maximalIdeal_isNilpotent 2 i hi _ (isPGroup_gammaLevel k))
    (two_mem_maximalIdeal_of_nilpotent (two_pow_GRing k i)) (FamG fam) (isPGroup_famG fam)

/-- **`2^i = 0` in `A_{k,i}`.** -/
theorem two_pow_famRing (k i : ℕ) : (2 : FamRing fam k i) ^ i = 0 := by
  have h := congrArg (algebraMap (GRing k i) (FamRing fam k i)) (two_pow_GRing k i)
  rwa [map_pow, map_ofNat, map_zero] at h

/-! ### 3. The statement `E[2^∞] ≅ (ℚ₂/ℤ₂)²` (PROVED in `FamilyCoefficientsLeaf`) -/

/-- **Statement, PROVED** (given `HasFullTwoTorsion`, in `FamilyCoefficientsLeaf`; formerly
recorded as a print). Source: Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed.,
Cor. III.6.4(b), UNREAD
(characteristic `0`: `E[m] ≅ (ℤ/m)²` for every `m ≥ 1`), together with the divisibility of
`E(ℚ̄)`, in the form `E[2^∞] ≅ (ℚ₂/ℤ₂)²`: there are isomorphisms `E[2^i] ≅ (ℤ/2^i)²` under which
the multiplication by `2` map `E[2^{i+1}] → E[2^i]` (`transLev`) becomes the coordinatewise
reduction `(ℤ/2^{i+1})² → (ℤ/2^i)²` (under `E[2^i] ≅ (2^{-i}ℤ/ℤ)²`, multiplication by `2` sends
`a/2^{i+1}` to `a/2^i`).

The tree's `Lev ℚ S E i` is the `2^i`-torsion of `E` over the maximal extension `ℚ_S` unramified
outside `S`, not over `ℚ̄`; the statement is about the whole `E[2^i]` only when
`E[2^∞] ⊆ E(ℚ_S)`, which is the tree's class `HasFullTwoTorsion ℚ S E`. That class is therefore a
parameter here (the minimal repair making the print applicable to `Lev`). Given that class the
statement is finite group theory: it is proved in the companion file `FamilyCoefficientsLeaf`
(`silvermanIII_6_4b_twoPower_of_full`). -/
@[nolint unusedArguments]
def SilvermanIII_6_4b_twoPower (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (S : Set (HeightOneSpectrum (𝓞 ℚ))) [HasFullTwoTorsion ℚ S E] : Prop :=
  ∃ e : ∀ i : ℕ, Lev ℚ S E i ≃+ (Fin 2 → ZMod (2 ^ i)),
    ∀ (i : ℕ) (P : Lev ℚ S E (i + 1)),
      e i (transLev ℚ S E i P) =
        fun j => ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ i)) (ZMod (2 ^ i)) (e (i + 1) P j)

/-! ### 4. The coordinates `M_{k,i} ≅ A_{k,i}²` -/

/-- Induction on `(A ⊗_ℤ T)(α)` through pure tensors. -/
theorem coefMod_induction {G B T : Type} [Group G] [CommRing B] [AddCommGroup T] {β : G →* Bˣ}
    {P : CoefMod B β T → Prop} (m : CoefMod B β T)
    (h_tmul : ∀ b t, P (CoefMod.equiv B β T (b ⊗ₜ t))) (h_add : ∀ x y, P x → P y → P (x + y)) :
    P m := by
  obtain ⟨x, rfl⟩ := (CoefMod.equiv B β T).surjective m
  induction x using TensorProduct.inductionOn with
  | tmul b t => exact h_tmul b t
  | add x y hx hy => rw [map_add]; exact h_add _ _ hx hy

theorem famRingAct_algebraMap (k i : ℕ) (c : ZMod (2 ^ i)) (m : FamM E fam hN k i) :
    famRingAct E fam hN k i (algebraMap (ZMod (2 ^ i)) (FamRing fam k i) c) m = c.val • m := by
  conv_lhs => rw [← ZMod.natCast_zmod_val c, map_natCast, map_natCast]
  rw [Module.End.natCast_apply]

theorem sum_val_single (i : ℕ) (c : Fin 2 → ZMod (2 ^ i)) :
    ∑ j, (c j).val • (Pi.single j 1 : Fin 2 → ZMod (2 ^ i)) = c := by
  funext j'
  rw [Finset.sum_apply, Finset.sum_eq_single j'
    (fun b _ hb => by rw [Pi.smul_apply, Pi.single_eq_of_ne' hb, smul_zero])
    (fun h => absurd (Finset.mem_univ j') h), Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul,
    mul_one, ZMod.natCast_zmod_val]

/-- `ℤ[Γ_{k+2} × G] → (ℤ/2^i)[Γ_{k+2}][G]`, `[(γ, g)] ↦ [γ][g]`. -/
def famIota (k i : ℕ) : FamB fam k →+* FamRing fam k i :=
  MonoidAlgebra.liftNCRingHom (Int.castRingHom _)
    (MonoidHom.coprod
      ((algebraMap (GRing k i) (FamRing fam k i)).toMonoidHom.comp
        (MonoidAlgebra.of (ZMod (2 ^ i)) (GammaLevel (k + 2))))
      (MonoidAlgebra.of (GRing k i) (FamG fam)))
    fun _ _ => Commute.all _ _

theorem famIota_single (k i : ℕ) (γ : GammaLevel (k + 2)) (g : FamG fam) (n : ℤ) :
    famIota fam k i (MonoidAlgebra.single (γ, g) n) =
      MonoidAlgebra.single g (MonoidAlgebra.single γ (n : ZMod (2 ^ i))) := by
  rw [famIota, MonoidAlgebra.liftNCRingHom_single]
  simp [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, MonoidAlgebra.intCast_def]

theorem famIota_surjective (k i : ℕ) : Function.Surjective (famIota fam k i) := by
  intro a
  induction a using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add a b ha hb =>
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    exact ⟨x + y, map_add _ _ _⟩
  | single g r =>
    induction r using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, by rw [map_zero, MonoidAlgebra.single_zero]⟩
    | add r s hr hs =>
      obtain ⟨x, hx⟩ := hr
      obtain ⟨y, hy⟩ := hs
      exact ⟨x + y, by rw [map_add, hx, hy, MonoidAlgebra.single_add]⟩
    | single γ c =>
      obtain ⟨n, rfl⟩ := ZMod.intCast_surjective c
      exact ⟨MonoidAlgebra.single (γ, g) n, famIota_single fam k i γ g n⟩

/-- **`famRingAct` restricted to `ℤ[Γ_{k+2} × G]` is the multiplication of the coefficients.** -/
theorem famRingAct_iota (k i : ℕ) :
    (famRingAct E fam hN k i).comp (famIota fam k i) = coefMulHom E (famAction fam hN k) i := by
  refine MonoidAlgebra.ringHom_ext (fun r => ?_) (fun x => ?_)
  · have h : (MonoidAlgebra.single 1 r : FamB fam k) = (r : FamB fam k) := by
      rw [MonoidAlgebra.intCast_def, Int.cast_id]
    rw [h, map_intCast, map_intCast]
  · obtain ⟨γ, g⟩ := x
    rw [RingHom.comp_apply, show (1 : ℤ) = ((1 : ℤ) : ℤ) from rfl, famIota_single,
      famRingAct_single, famGAct_apply, coefGam_single]
    change ((1 : ℤ) : Module.End ℤ (FamM E fam hN k i)) *
        coefMul (famAction fam hN k) (MonoidAlgebra.single (γ, 1) 1) *
        coefMul (famAction fam hN k) (MonoidAlgebra.single (1, g) 1) =
      coefMulHom E (famAction fam hN k) i (MonoidAlgebra.single (γ, g) 1)
    rw [Int.cast_one, one_mul]
    change coefMulHom E (famAction fam hN k) i _ * coefMulHom E (famAction fam hN k) i _ = _
    rw [← map_mul, MonoidAlgebra.single_mul_single, mul_one, Prod.mk_mul_mk, mul_one, one_mul]

theorem famRingAct_iota_apply (k i : ℕ) (b : FamB fam k) :
    famRingAct E fam hN k i (famIota fam k i b) = coefMul (famAction fam hN k) b :=
  RingHom.congr_fun (famRingAct_iota E fam hN k i) b

section Leaf

variable [E.IsElliptic] [HasFullTwoTorsion ℚ (familyPlaces fam) E]
  (hSil : SilvermanIII_6_4b_twoPower E (familyPlaces fam))

/-- The coordinates `E[2^i] ≅ (ℤ/2^i)²` given by the leaf. -/
def levE (i : ℕ) : Lev ℚ (familyPlaces fam) E i ≃+ (Fin 2 → ZMod (2 ^ i)) :=
  hSil.choose i

theorem levE_transLev (i : ℕ) (P : Lev ℚ (familyPlaces fam) E (i + 1)) :
    levE E fam hSil i (transLev ℚ (familyPlaces fam) E i P) =
      fun j => ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ i)) (ZMod (2 ^ i))
        (levE E fam hSil (i + 1) P j) :=
  hSil.choose_spec i P

/-- The ℤ-linear coordinate map `ℤ[Γ × G] ⊗ E[2^i] → A_{k,i}²`, `b ⊗ P ↦ (ι(b) e(P)_j)_j`. -/
def famCoord (k i : ℕ) : FamM E fam hN k i →ₗ[ℤ] (Fin 2 → FamRing fam k i) :=
  TensorProduct.lift
    (LinearMap.mk₂ ℤ (fun (b : FamB fam k) (t : Lev ℚ (familyPlaces fam) E i) =>
        fun j => famIota fam k i b * algebraMap (ZMod (2 ^ i)) (FamRing fam k i)
          (levE E fam hSil i t j))
      (fun b b' t => by funext j; simp [add_mul])
      (fun n b t => by funext j; simp only [map_zsmul, Pi.smul_apply, smul_mul_assoc])
      (fun b t t' => by funext j; simp [mul_add])
      (fun n b t => by funext j; simp only [map_zsmul, Pi.smul_apply, mul_smul_comm]))

theorem famCoord_tmul (k i : ℕ) (b : FamB fam k) (t : Lev ℚ (familyPlaces fam) E i) :
    famCoord E fam hN hSil k i (CoefMod.equiv _ (famAction fam hN k) _ (b ⊗ₜ t)) =
      fun j => famIota fam k i b * algebraMap (ZMod (2 ^ i)) (FamRing fam k i)
        (levE E fam hSil i t j) :=
  TensorProduct.lift.tmul _ _

theorem famCoord_coefMul (k i : ℕ) (b : FamB fam k) (m : FamM E fam hN k i) :
    famCoord E fam hN hSil k i (coefMul (famAction fam hN k) b m) =
      fun j => famIota fam k i b * famCoord E fam hN hSil k i m j := by
  induction m using coefMod_induction with
  | h_tmul b' t =>
    funext j
    have h := coefMul_tmul (famAction fam hN k) b b' t
    change famCoord E fam hN hSil k i (coefMul (famAction fam hN k) b
      (CoefMod.equiv _ (famAction fam hN k) _ (b' ⊗ₜ t))) j = famIota fam k i b *
        famCoord E fam hN hSil k i (CoefMod.equiv _ (famAction fam hN k) _ (b' ⊗ₜ t)) j
    rw [h, famCoord_tmul, famCoord_tmul]
    dsimp only
    rw [map_mul, mul_assoc]
  | h_add x y hx hy =>
    funext j
    rw [map_add, map_add, Pi.add_apply, hx, hy, map_add, Pi.add_apply, mul_add]

theorem famCoord_smul (k i : ℕ) (a : FamRing fam k i) (m : FamM E fam hN k i) :
    famCoord E fam hN hSil k i (a • m) = a • famCoord E fam hN hSil k i m := by
  obtain ⟨b, rfl⟩ := famIota_surjective fam k i a
  rw [famRing_smul_def, famRingAct_iota_apply, famCoord_coefMul]
  rfl

/-- The coordinate map, `A_{k,i}`-linear. -/
def famCoordL (k i : ℕ) : FamM E fam hN k i →ₗ[FamRing fam k i] (Fin 2 → FamRing fam k i) where
  toFun := famCoord E fam hN hSil k i
  map_add' := map_add _
  map_smul' := famCoord_smul E fam hN hSil k i

/-- The basis vectors `1 ⊗ e⁻¹(δ_j)`. -/
def famVec (k i : ℕ) (j : Fin 2) : FamM E fam hN k i :=
  CoefMod.equiv _ (famAction fam hN k) _
    ((1 : FamB fam k) ⊗ₜ (levE E fam hSil i).symm (Pi.single j 1))

theorem famCoord_famVec (k i : ℕ) (j : Fin 2) :
    famCoord E fam hN hSil k i (famVec E fam hN hSil k i j) = Pi.single j 1 := by
  rw [famVec, famCoord_tmul, map_one, AddEquiv.apply_symm_apply]
  funext j'
  rw [one_mul]
  rcases eq_or_ne j' j with rfl | h
  · rw [Pi.single_eq_same, Pi.single_eq_same, map_one]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]

/-- The inverse map `A_{k,i}² → M_{k,i}`, `a ↦ Σ_j a_j • (1 ⊗ e⁻¹(δ_j))`. -/
def famSpan (k i : ℕ) : (Fin 2 → FamRing fam k i) →ₗ[FamRing fam k i] FamM E fam hN k i where
  toFun a := ∑ j, a j • famVec E fam hN hSil k i j
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c a := by simp [mul_smul]

theorem famSpan_famCoord (k i : ℕ) (m : FamM E fam hN k i) :
    famSpan E fam hN hSil k i (famCoord E fam hN hSil k i m) = m := by
  induction m using coefMod_induction with
  | h_tmul b t =>
    change famSpan E fam hN hSil k i (famCoord E fam hN hSil k i
      (CoefMod.equiv _ (famAction fam hN k) _ (b ⊗ₜ t))) =
        CoefMod.equiv _ (famAction fam hN k) _ (b ⊗ₜ t)
    rw [famCoord_tmul]
    change ∑ j, (famIota fam k i b * algebraMap (ZMod (2 ^ i)) (FamRing fam k i)
      (levE E fam hSil i t j)) • famVec E fam hN hSil k i j = _
    simp_rw [mul_smul, famRing_smul_def, famRingAct_iota_apply, famRingAct_algebraMap, famVec,
      ← map_sum]
    have hsum : ∑ j, (levE E fam hSil i t j).val •
        CoefMod.equiv _ (famAction fam hN k) _
          ((1 : FamB fam k) ⊗ₜ[ℤ] (levE E fam hSil i).symm (Pi.single j 1)) =
        CoefMod.equiv _ (famAction fam hN k) _ ((1 : FamB fam k) ⊗ₜ[ℤ] t) := by
      have : ∀ j, (levE E fam hSil i t j).val •
          ((1 : FamB fam k) ⊗ₜ[ℤ] (levE E fam hSil i).symm (Pi.single j 1)) =
          (1 : FamB fam k) ⊗ₜ[ℤ] (levE E fam hSil i).symm
            ((levE E fam hSil i t j).val • Pi.single j 1) := fun j => by
        rw [map_nsmul]
        exact (map_nsmul (TensorProduct.mk ℤ (FamB fam k) (Lev ℚ (familyPlaces fam) E i) 1)
          _ _).symm
      change ∑ j, (levE E fam hSil i t j).val •
          ((1 : FamB fam k) ⊗ₜ[ℤ] (levE E fam hSil i).symm (Pi.single j 1)) = _
      simp_rw [this]
      rw [← TensorProduct.tmul_sum, ← map_sum, sum_val_single, AddEquiv.symm_apply_apply]
      rfl
    rw [hsum, coefMul_tmul, mul_one]
  | h_add x y hx hy => rw [map_add, map_add, hx, hy]

theorem famCoord_famSpan (k i : ℕ) (a : Fin 2 → FamRing fam k i) :
    famCoord E fam hN hSil k i (famSpan E fam hN hSil k i a) = a := by
  change famCoordL E fam hN hSil k i (∑ j, a j • famVec E fam hN hSil k i j) = a
  rw [map_sum]
  simp_rw [map_smul]
  change ∑ j, a j • famCoord E fam hN hSil k i (famVec E fam hN hSil k i j) = a
  simp_rw [famCoord_famVec]
  funext j'
  simp [Finset.sum_apply, Pi.single_apply]

/-- **`M_{k,i} ≅ A_{k,i}²`**, `A_{k,i}`-linearly. -/
def famEquiv (k i : ℕ) : FamM E fam hN k i ≃ₗ[FamRing fam k i] (Fin 2 → FamRing fam k i) :=
  LinearEquiv.ofLinearMap (famCoordL E fam hN hSil k i) (famSpan E fam hN hSil k i)
    (LinearMap.ext (famCoord_famSpan E fam hN hSil k i))
    (LinearMap.ext (famSpan_famCoord E fam hN hSil k i))

/-- **The basis of `M_{k,i}` over `A_{k,i}`**, `1 ⊗ e⁻¹(δ_j)`, `j ∈ Fin 2`. -/
def famBasis (k i : ℕ) : Module.Basis (Fin 2) (FamRing fam k i) (FamM E fam hN k i) :=
  Module.Basis.ofEquivFun (famEquiv E fam hN hSil k i)

theorem famBasis_apply (k i : ℕ) (j : Fin 2) :
    famBasis E fam hN hSil k i j = famVec E fam hN hSil k i j := by
  rw [famBasis, Module.Basis.coe_ofEquivFun]
  change ∑ j', (Pi.single j 1 : Fin 2 → FamRing fam k i) j' • famVec E fam hN hSil k i j' = _
  simp [Pi.single_apply]

end Leaf

/-! ### Finiteness of the group rings -/

theorem finite_monoidAlgebra (R G : Type*) [Semiring R] [Finite R] [Finite G] :
    Finite (MonoidAlgebra R G) :=
  Finite.of_injective (fun a : MonoidAlgebra R G => (a.coeff : G → R))
    fun _ _ h => MonoidAlgebra.ext (DFunLike.coe_injective h)

instance (i : ℕ) : NeZero (2 ^ i) := ⟨pow_ne_zero i two_ne_zero⟩

instance gRing_finite (k i : ℕ) : Finite (GRing k i) := finite_monoidAlgebra _ _

instance famRing_finite (k i : ℕ) : Finite (FamRing fam k i) := finite_monoidAlgebra _ _

/-! ### Restriction to `(ℤ/2^i)[Γ_{k+2}]` -/

/-- The tower's `(ℤ/2^i)[Γ_{k+2}]`-module structure on `M_{k,i}` (`towerModule`). -/
instance famGModule (k i : ℕ) : Module (GRing k i) (FamM E fam hN k i) :=
  towerModule (famTower E fam hN) k i

theorem gRing_smul_def (k i : ℕ) (r : GRing k i) (m : FamM E fam hN k i) :
    r • m = famGam E fam hN k i r m :=
  rfl

instance famIsScalarTower (k i : ℕ) :
    IsScalarTower (GRing k i) (FamRing fam k i) (FamM E fam hN k i) where
  smul_assoc r a m := by
    rw [Algebra.smul_def, famRing_smul_def, map_mul, Module.End.mul_apply,
      MonoidAlgebra.coe_algebraMap,
      Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply, famRingAct_single_one]
    rfl

instance famGSMulComm (k i : ℕ) :
    SMulCommClass (GKS ℚ (familyPlaces fam)) (GRing k i) (FamM E fam hN k i) where
  smul_comm σ r m := (famGam_smul E fam hN k i r σ m).symm

/-! ### Transitions along bases -/

section Generic

variable {R R' G : Type*} [CommRing R] [CommRing R'] [CommGroup G] (f : R →+* R')
  {M M' : Type*} [AddCommGroup M] [AddCommGroup M'] [Module (MonoidAlgebra R G) M]
  [Module (MonoidAlgebra R' G) M'] {ι : Type*} [Fintype ι]
  (b : Module.Basis ι (MonoidAlgebra R G) M) (b' : Module.Basis ι (MonoidAlgebra R' G) M')
  (π : M →ₛₗ[MonoidAlgebra.mapRingHom G f] M')

omit [CommGroup G] in
theorem mapRingHom_surjective [Monoid G] (hf : Function.Surjective f) :
    Function.Surjective (MonoidAlgebra.mapRingHom G f) := by
  intro y
  induction y using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨x', rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hy
    exact ⟨x' + y', map_add _ _ _⟩
  | single g r =>
    obtain ⟨r', rfl⟩ := hf r
    exact ⟨MonoidAlgebra.single g r', MonoidAlgebra.mapRingHom_single _ _ _⟩

include b in
/-- A semilinear map sending a basis to a basis, along a surjective reduction, is surjective. -/
theorem surjective_of_basis (hπ : ∀ j, π (b j) = b' j) (hf : Function.Surjective f) :
    Function.Surjective π := by
  intro m'
  choose c hc using fun j => mapRingHom_surjective f hf (b'.repr m' j)
  refine ⟨∑ j, c j • b j, ?_⟩
  rw [map_sum]
  simp_rw [LinearMap.map_smulₛₗ, hπ, hc]
  exact b'.sum_repr m'

/-- **The kernel of a basis-preserving semilinear map is `(ker ρ) • M`.** -/
theorem mem_ker_smul_of_basis (hπ : ∀ j, π (b j) = b' j) (m : M) (hm : π m = 0) :
    m ∈ (RingHom.ker (MonoidAlgebra.mapRingHom G f)) • (⊤ : Submodule (MonoidAlgebra R G) M) := by
  have hc : ∀ j, MonoidAlgebra.mapRingHom G f (b.repr m j) = 0 := by
    intro j
    have h := congrArg (fun x => b'.repr x j) hm
    simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply] at h
    rw [← b.sum_repr m, map_sum] at h
    simp_rw [LinearMap.map_smulₛₗ, hπ] at h
    rwa [b'.repr_sum_self] at h
  rw [← b.sum_repr m]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem_smul ((RingHom.mem_ker).mpr (hc j)) Submodule.mem_top

/-- The same kernel description over the coefficient ring `R`: `ker = (ker f) • M`. -/
theorem mem_ker_smul_of_basis' [Module R M] [IsScalarTower R (MonoidAlgebra R G) M]
    (hπ : ∀ j, π (b j) = b' j) (m : M) (hm : π m = 0) :
    m ∈ (RingHom.ker f) • (⊤ : Submodule R M) := by
  have key : ∀ a : MonoidAlgebra R G, MonoidAlgebra.mapRingHom G f a = 0 → ∀ x : M,
      a • x ∈ (RingHom.ker f) • (⊤ : Submodule R M) := by
    intro a ha x
    have hcoef : ∀ g, f (a.coeff g) = 0 := fun g => by
      rw [← MonoidAlgebra.coeff_mapRingHom, ha]
      rfl
    rw [← MonoidAlgebra.sum_coeff_single a, Finsupp.sum, Finset.sum_smul]
    refine Submodule.sum_mem _ fun g _ => ?_
    have hs : MonoidAlgebra.single g (a.coeff g) = a.coeff g • MonoidAlgebra.single g (1 : R) := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hs, smul_assoc]
    exact Submodule.smul_mem_smul ((RingHom.mem_ker).mpr (hcoef g)) Submodule.mem_top
  have hc : ∀ j, MonoidAlgebra.mapRingHom G f (b.repr m j) = 0 := by
    intro j
    have h := congrArg (fun x => b'.repr x j) hm
    simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply] at h
    rw [← b.sum_repr m, map_sum] at h
    simp_rw [LinearMap.map_smulₛₗ, hπ] at h
    rwa [b'.repr_sum_self] at h
  rw [← b.sum_repr m]
  exact Submodule.sum_mem _ fun j _ => key _ (hc j) _

end Generic

theorem precRed_surjective (k i : ℕ) : Function.Surjective (precRed k i) := by
  intro y
  induction y using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨x', rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hy
    exact ⟨x' + y', map_add _ _ _⟩
  | single g r =>
    obtain ⟨r', rfl⟩ := ZMod.ringHom_surjective
      (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ i)) (ZMod (2 ^ i))) r
    exact ⟨MonoidAlgebra.single g r', precRed_single k i g r'⟩

theorem gammaRed_surjective (n : ℕ) : Function.Surjective (gammaRed n) := by
  intro x
  obtain ⟨u, rfl⟩ := gammaProj_surjective n x
  obtain ⟨v, rfl⟩ := ZMod.unitsMap_surjective (pow_dvd_pow 2 (Nat.le_succ n)) u
  exact ⟨gammaProj (n + 1) v, gammaRed_gammaProj n v⟩

theorem levRed_surjective (k i : ℕ) : Function.Surjective (levRed k i) := by
  intro y
  induction y using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨x', rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hy
    exact ⟨x' + y', map_add _ _ _⟩
  | single g r =>
    obtain ⟨g', rfl⟩ := gammaRed_surjective (k + 2) g
    exact ⟨MonoidAlgebra.single g' r, levRed_single k i g' r⟩

/-- The precision map as an `A`-semilinear map along `(ℤ/2^{i+1})[Γ][G] → (ℤ/2^i)[Γ][G]`. -/
def famPrecTrans (k i : ℕ) :
    FamM E fam hN k (i + 1) →ₛₗ[MonoidAlgebra.mapRingHom (FamG fam) (precRed k i)]
      FamM E fam hN k i where
  toFun := famPrec E fam hN k i
  map_add' := map_add _
  map_smul' a m := LinearMap.congr_fun (prec_famRingAct E fam hN k i a) m

/-- The level map as an `A`-semilinear map along `(ℤ/2^i)[Γ_{n+1}][G] → (ℤ/2^i)[Γ_n][G]`. -/
def famLevTrans (k i : ℕ) :
    FamM E fam hN (k + 1) i →ₛₗ[MonoidAlgebra.mapRingHom (FamG fam) (levRed k i)]
      FamM E fam hN k i where
  toFun := famLev E fam hN k i
  map_add' := map_add _
  map_smul' a m := LinearMap.congr_fun (lev_famRingAct E fam hN k i a) m

theorem mapRingHom_comp_apply {R S T G : Type*} [Semiring R] [Semiring S] [Semiring T] [Monoid G]
    (f : S →+* T) (g : R →+* S) (a : MonoidAlgebra R G) :
    MonoidAlgebra.mapRingHom G (f.comp g) a =
      MonoidAlgebra.mapRingHom G f (MonoidAlgebra.mapRingHom G g a) :=
  MonoidAlgebra.ext (Finsupp.ext fun x => by
    simp only [MonoidAlgebra.coeff_mapRingHom, RingHom.comp_apply])

/-- **The diagonal transition** `M_{k+1,i+1} → M_{k,i}`: the level map `M_{k+1,i+1} → M_{k,i+1}`
followed by the precision map `M_{k,i+1} → M_{k,i}`, semilinear along the diagonal reduction
`ρ = (precRed ∘ levRed)[G] : A_{k+1,i+1} → A_{k,i}`. -/
def famDiagTrans (k i : ℕ) :
    FamM E fam hN (k + 1) (i + 1) →ₛₗ[MonoidAlgebra.mapRingHom (FamG fam)
      ((precRed k i).comp (levRed k (i + 1)))] FamM E fam hN k i where
  toFun m := famPrec E fam hN k i (famLev E fam hN k (i + 1) m)
  map_add' x y := by rw [map_add, map_add]
  map_smul' a m := by
    rw [mapRingHom_comp_apply]
    exact (congrArg (famPrecTrans E fam hN k i)
      ((famLevTrans E fam hN k (i + 1)).map_smulₛₗ a m)).trans
      ((famPrecTrans E fam hN k i).map_smulₛₗ _ _)

theorem famDiagTrans_apply (k i : ℕ) (m : FamM E fam hN (k + 1) (i + 1)) :
    famDiagTrans E fam hN k i m = famPrec E fam hN k i (famLev E fam hN k (i + 1) m) :=
  rfl

/-- The diagonal transition is Galois-equivariant. -/
theorem famDiagTrans_smul (k i : ℕ) (σ : GKS ℚ (familyPlaces fam))
    (m : FamM E fam hN (k + 1) (i + 1)) :
    famDiagTrans E fam hN k i (σ • m) = σ • famDiagTrans E fam hN k i m := by
  rw [famDiagTrans_apply, famDiagTrans_apply]
  exact ((congrArg (famPrec E fam hN k i) ((famTower E fam hN).lev_smul k (i + 1) σ m)).trans
    ((famTower E fam hN).prec_smul k i σ _))

section LeafTrans

variable [E.IsElliptic] [HasFullTwoTorsion ℚ (familyPlaces fam) E]
  (hSil : SilvermanIII_6_4b_twoPower E (familyPlaces fam))

/-! ### Freeness, flatness and finiteness over `A_{k,i}` -/

include hSil in
/-- **`M_{k,i}` is free of rank `2` over `A_{k,i}`** (`famBasis` is indexed by `Fin 2`). -/
theorem famM_free (k i : ℕ) : Module.Free (FamRing fam k i) (FamM E fam hN k i) :=
  Module.Free.of_basis (famBasis E fam hN hSil k i)

include hSil in
theorem famM_flat (k i : ℕ) : Module.Flat (FamRing fam k i) (FamM E fam hN k i) :=
  have := famM_free E fam hN hSil k i
  Module.Flat.of_free

include hSil in
/-- **`M_{k,i}` is finite.** -/
theorem famM_finite (k i : ℕ) : Finite (FamM E fam hN k i) :=
  Finite.of_equiv _ (famEquiv E fam hN hSil k i).toEquiv.symm

include hSil in
theorem famM_free_gRing (k i : ℕ) : Module.Free (GRing k i) (FamM E fam hN k i) :=
  have := famM_free E fam hN hSil k i
  Module.Free.trans (S := FamRing fam k i)

/-! ### Compatibility of the bases with the transitions -/

theorem transLev_levE_symm (i : ℕ) (j : Fin 2) :
    transLev ℚ (familyPlaces fam) E i ((levE E fam hSil (i + 1)).symm (Pi.single j 1)) =
      (levE E fam hSil i).symm (Pi.single j 1) := by
  apply (levE E fam hSil i).injective
  rw [levE_transLev, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  funext j'
  rcases eq_or_ne j' j with rfl | h
  · rw [Pi.single_eq_same, Pi.single_eq_same, map_one]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]

theorem famPrec_famVec (k i : ℕ) (j : Fin 2) :
    famPrec E fam hN k i (famVec E fam hN hSil k (i + 1) j) = famVec E fam hN hSil k i j := by
  rw [famVec, famVec, precMap_tmul, transLev_levE_symm]

theorem famLev_famVec (k i : ℕ) (j : Fin 2) :
    famLev E fam hN k i (famVec E fam hN hSil (k + 1) i j) = famVec E fam hN hSil k i j := by
  rw [famVec, famVec, coefChange_tmul, map_one]

theorem famPrecTrans_basis (k i : ℕ) (j : Fin 2) :
    famPrecTrans E fam hN k i (famBasis E fam hN hSil k (i + 1) j) =
      famBasis E fam hN hSil k i j := by
  rw [famBasis_apply, famBasis_apply]
  exact famPrec_famVec E fam hN hSil k i j

theorem famLevTrans_basis (k i : ℕ) (j : Fin 2) :
    famLevTrans E fam hN k i (famBasis E fam hN hSil (k + 1) i j) =
      famBasis E fam hN hSil k i j := by
  rw [famBasis_apply, famBasis_apply]
  exact famLev_famVec E fam hN hSil k i j

theorem famDiagTrans_basis (k i : ℕ) (j : Fin 2) :
    famDiagTrans E fam hN k i (famBasis E fam hN hSil (k + 1) (i + 1) j) =
      famBasis E fam hN hSil k i j := by
  rw [famBasis_apply, famBasis_apply, famDiagTrans_apply, famLev_famVec, famPrec_famVec]

/-! ### Surjectivity and kernels of the transitions -/

include hSil in
theorem famDiagTrans_surjective (k i : ℕ) : Function.Surjective (famDiagTrans E fam hN k i) :=
  surjective_of_basis _ (famBasis E fam hN hSil (k + 1) (i + 1)) (famBasis E fam hN hSil k i) _
    (famDiagTrans_basis E fam hN hSil k i)
    ((precRed_surjective k i).comp (levRed_surjective k (i + 1)))

include hSil in
/-- **The kernel of the diagonal transition is `(ker ρ) • M_{k+1,i+1}`.** -/
theorem famDiagTrans_ker (k i : ℕ) (m : FamM E fam hN (k + 1) (i + 1))
    (hm : famDiagTrans E fam hN k i m = 0) :
    m ∈ (RingHom.ker
        (MonoidAlgebra.mapRingHom (FamG fam) ((precRed k i).comp (levRed k (i + 1))))) •
      (⊤ : Submodule (FamRing fam (k + 1) (i + 1)) (FamM E fam hN (k + 1) (i + 1))) :=
  mem_ker_smul_of_basis _ (famBasis E fam hN hSil (k + 1) (i + 1)) (famBasis E fam hN hSil k i) _
    (famDiagTrans_basis E fam hN hSil k i) m hm

include hSil in
theorem famPrec_surjective (k i : ℕ) : Function.Surjective (famPrec E fam hN k i) :=
  surjective_of_basis _ (famBasis E fam hN hSil k (i + 1)) (famBasis E fam hN hSil k i)
    (famPrecTrans E fam hN k i) (famPrecTrans_basis E fam hN hSil k i) (precRed_surjective k i)

include hSil in
theorem famLev_surjective (k i : ℕ) : Function.Surjective (famLev E fam hN k i) :=
  surjective_of_basis _ (famBasis E fam hN hSil (k + 1) i) (famBasis E fam hN hSil k i)
    (famLevTrans E fam hN k i) (famLevTrans_basis E fam hN hSil k i) (levRed_surjective k i)

include hSil in
/-- The kernel of the precision map is `(ker precRed) • M`, over `(ℤ/2^{i+1})[Γ_{k+2}]`. -/
theorem famPrec_ker (k i : ℕ) (m : FamM E fam hN k (i + 1)) (hm : famPrec E fam hN k i m = 0) :
    m ∈ (RingHom.ker (precRed k i)) • (⊤ : Submodule (GRing k (i + 1)) (FamM E fam hN k (i + 1))) :=
  mem_ker_smul_of_basis' _ (famBasis E fam hN hSil k (i + 1)) (famBasis E fam hN hSil k i)
    (famPrecTrans E fam hN k i) (famPrecTrans_basis E fam hN hSil k i) m hm

include hSil in
/-- The kernel of the level map is `(ker levRed) • M`, over `(ℤ/2^i)[Γ_{k+3}]`. -/
theorem famLev_ker (k i : ℕ) (m : FamM E fam hN (k + 1) i) (hm : famLev E fam hN k i m = 0) :
    m ∈ (RingHom.ker (levRed k i)) • (⊤ : Submodule (GRing (k + 1) i) (FamM E fam hN (k + 1) i)) :=
  mem_ker_smul_of_basis' _ (famBasis E fam hN hSil (k + 1) i) (famBasis E fam hN hSil k i)
    (famLevTrans E fam hN k i) (famLevTrans_basis E fam hN hSil k i) m hm

end LeafTrans

/-! ### The statements on the family tower itself

Restated for `T = famTower E fam hN`, with the tower's `(ℤ/2^i)[Γ_{k+2}]`-module structure
`towerModule` and the `A_{k,i}`-module structure `famModule'`. -/

section TowerFacing

attribute [local instance] ZInQ.Manuscript.AppEK1.towerModule

/-- (e) The Galois action commutes with `(ℤ/2^i)[Γ_{k+2}]` (no hypothesis on `E`). -/
theorem tower_smulCommClass :
    ∀ k i, SMulCommClass (GKS ℚ (familyPlaces fam)) (GRing k i) ((famTower E fam hN).M k i) :=
  fun k i => famGSMulComm E fam hN k i

variable [E.IsElliptic] [HasFullTwoTorsion ℚ (familyPlaces fam) E]
  (hSil : SilvermanIII_6_4b_twoPower E (familyPlaces fam))

include hSil

/-- `M_{k,i}` is free over `(ℤ/2^i)[Γ_{k+2}]` (of rank `2 |G|`). -/
theorem tower_free : ∀ k i, Module.Free (GRing k i) ((famTower E fam hN).M k i) :=
  famM_free_gRing E fam hN hSil

theorem tower_flat : ∀ k i, Module.Flat (GRing k i) ((famTower E fam hN).M k i) :=
  fun k i => by
    have := famM_free_gRing E fam hN hSil k i
    exact (Module.Flat.of_free : Module.Flat (GRing k i) (FamM E fam hN k i))

/-- (a) Flatness on the diagonal. -/
theorem tower_flat_diag :
    ∀ j, Module.Flat (GRing (j + 1) (j + 1)) ((famTower E fam hN).M (j + 1) (j + 1)) :=
  fun j => tower_flat E fam hN hSil (j + 1) (j + 1)

/-- (b) Finiteness. -/
theorem tower_finite : ∀ k i, Finite ((famTower E fam hN).M k i) :=
  famM_finite E fam hN hSil

/-- (c) The precision maps: surjective, kernel `(ker precRed) • M`. -/
theorem tower_prec_surjective : ∀ k i, Function.Surjective ((famTower E fam hN).prec k i) :=
  famPrec_surjective E fam hN hSil

theorem tower_prec_ker : ∀ k i (m : (famTower E fam hN).M k (i + 1)),
    (famTower E fam hN).prec k i m = 0 →
      m ∈ (RingHom.ker (precRed k i)) •
        (⊤ : Submodule (GRing k (i + 1)) ((famTower E fam hN).M k (i + 1))) :=
  famPrec_ker E fam hN hSil

/-- (d) The level maps: surjective, kernel `(ker levRed) • M`. -/
theorem tower_lev_surjective : ∀ k i, Function.Surjective ((famTower E fam hN).lev k i) :=
  famLev_surjective E fam hN hSil

theorem tower_lev_ker : ∀ k i (m : (famTower E fam hN).M (k + 1) i),
    (famTower E fam hN).lev k i m = 0 →
      m ∈ (RingHom.ker (levRed k i)) •
        (⊤ : Submodule (GRing (k + 1) i) ((famTower E fam hN).M (k + 1) i)) :=
  famLev_ker E fam hN hSil

/-! #### The `Λ[G]` version on the diagonal -/

/-- `M_{k,i}` is free of rank `2` over `A_{k,i}`. -/
theorem tower_famRing_free : ∀ k i, Module.Free (FamRing fam k i) ((famTower E fam hN).M k i) :=
  famM_free E fam hN hSil

theorem tower_famRing_flat_diag : ∀ j,
    Module.Flat (MonoidAlgebra (GRing (j + 1) (j + 1)) (FamG fam))
      ((famTower E fam hN).M (j + 1) (j + 1)) :=
  fun j => famM_flat E fam hN hSil (j + 1) (j + 1)

omit hSil [E.IsElliptic] [HasFullTwoTorsion ℚ (familyPlaces fam) E] in
theorem tower_famRing_smulCommClass_diag : ∀ j,
    SMulCommClass (GKS ℚ (familyPlaces fam)) (MonoidAlgebra (GRing (j + 1) (j + 1)) (FamG fam))
      ((famTower E fam hN).M (j + 1) (j + 1)) :=
  fun j => famSMulComm E fam hN (j + 1) (j + 1)

omit hSil [E.IsElliptic] [HasFullTwoTorsion ℚ (familyPlaces fam) E] in
/-- **The diagonal transition** `M_{j+2,j+2} → M_{j+1,j+1}`,
`T.prec (j+1) (j+1) ∘ T.lev (j+1) (j+2)` (level first, then precision), semilinear along
`ρ_j = (precRed (j+1) (j+1) ∘ levRed (j+1) (j+2))[G]`. -/
def towerDiag (j : ℕ) :
    (famTower E fam hN).M (j + 2) (j + 2) →ₛₗ[MonoidAlgebra.mapRingHom (FamG fam)
      ((precRed (j + 1) (j + 1)).comp (levRed (j + 1) (j + 2)))]
      (famTower E fam hN).M (j + 1) (j + 1) :=
  famDiagTrans E fam hN (j + 1) (j + 1)

omit hSil [E.IsElliptic] [HasFullTwoTorsion ℚ (familyPlaces fam) E] in
theorem towerDiag_eq (j : ℕ) :
    ⇑(towerDiag E fam hN j) =
      ⇑((famTower E fam hN).prec (j + 1) (j + 1) ∘ₗ (famTower E fam hN).lev (j + 1) (j + 2)) :=
  rfl

omit hSil [E.IsElliptic] [HasFullTwoTorsion ℚ (familyPlaces fam) E] in
theorem towerDiag_smul (j : ℕ) (σ : GKS ℚ (familyPlaces fam))
    (m : (famTower E fam hN).M (j + 2) (j + 2)) :
    towerDiag E fam hN j (σ • m) = σ • towerDiag E fam hN j m :=
  famDiagTrans_smul E fam hN (j + 1) (j + 1) σ m

theorem towerDiag_surjective (j : ℕ) : Function.Surjective (towerDiag E fam hN j) :=
  famDiagTrans_surjective E fam hN hSil (j + 1) (j + 1)

theorem towerDiag_ker (j : ℕ) (m : (famTower E fam hN).M (j + 2) (j + 2))
    (hm : towerDiag E fam hN j m = 0) :
    m ∈ (RingHom.ker (MonoidAlgebra.mapRingHom (FamG fam)
        ((precRed (j + 1) (j + 1)).comp (levRed (j + 1) (j + 2))))) •
      (⊤ : Submodule (MonoidAlgebra (GRing (j + 2) (j + 2)) (FamG fam))
        ((famTower E fam hN).M (j + 2) (j + 2))) := by
  revert m
  show ∀ m : FamM E fam hN (j + 1 + 1) (j + 1 + 1), famDiagTrans E fam hN (j + 1) (j + 1) m = 0 →
    m ∈ (RingHom.ker (MonoidAlgebra.mapRingHom (FamG fam)
        ((precRed (j + 1) (j + 1)).comp (levRed (j + 1) (j + 1 + 1))))) •
      (⊤ : Submodule (FamRing fam (j + 1 + 1) (j + 1 + 1)) (FamM E fam hN (j + 1 + 1) (j + 1 + 1)))
  exact famDiagTrans_ker E fam hN hSil (j + 1) (j + 1)

end TowerFacing

end ZInQ.Contrib.MsAppEPerfect
