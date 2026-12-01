import ZInQKernel.Contrib.OneProof.K16PCoeffModLift
import ZInQKernel.Contrib.OneProof.K16CycProjBridge

/-!
# P-coefficients modulo `2ⁿ`: the level identification `W(N ⊗ P_mod) ≃+ ι → ℤ/2ⁿ[Γ_n]`

Setting of `K16LocalConeLevelCyc`. The coefficient `P_mod : DiscMod (D ⧸ I)` comes with
`ePmod : P_mod ≃+ ℤ/2ⁿ[Γ_n] = cycLevel n` and is not free over `ℤ`.

## Generic form (any integral lift `f : P_int ⟶ P_mod`, `IsPCoeffReduction`)
* `levelCycEquivMod`: `W(N ⊗ P_mod) ≃+ cycConeLevel ι n`, the inverse of `levelCohModEquiv`
  followed by the base tree's `levelCycEquiv` for `P_int`.
* `pcoeffMod_hP`: the hypothesis `hP` of the base tree for `P_int` from its mod form
  `hPmod : ePmod (Φ • p) = s * ePmod p`.
* `levelCycEquivMod_frob`, `levelCycEquivMod_frob_sub` (`Φ - 1 ↦ -cycConeN b Fr σ n` with
  `hPmod` for `s = proj_n σ⁻¹`), `levelCycKerEquivMod`, `levelCycCokerEquivMod`,
  `levelCycEquivMod_trans` (transitions `levelTwistMap`, `cycConeTrans`).

## Deck form (only `P_mod` data; plugs in the concrete `cycLevelDeck`-shaped coefficient)
For `γ : D ⧸ I → Γ_n` and `hdeck : IsModDeckAction P_mod ePmod γ`
(`ePmod (g • ePmod.symm y) = [γ g]⁻¹ y`):
* `levelCycEquivDeckMod`, using the integral deck lift `deckIntLift` and `deckIntToMod`;
* `levelCycEquivDeckMod_frob`, `levelCycEquivDeckMod_frob_sub` (general `σ`, `hPmod`);
* `levelCycEquivDeckMod_frob_sub_cycFrobUnit` (`γ Φ = cycFrob q n`, `σ = σ_q`, no `hPmod`);
* `levelCycEquivDeckMod_frob_sub_deck` (`γ = deckGamma n χ`, i.e. the hypothesis is
  `ePmod (g • ePmod.symm y) = deckAct n χ g y`, and `χ Φ = q`);
* `levelCycKerEquivDeckMod`, `levelCycCokerEquivDeckMod`.
-/

universe u

noncomputable section

namespace ZInQ.Contrib.K16LocalCone

open CategoryTheory Limits TensorProduct ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.HochschildSerre ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.ProcyclicCohomology
  ZInQ.Contrib.TwistedCoefficients ZInQ.Contrib.TwoAdicCohomology
  ZInQ.Manuscript.RC.IwasawaLimit

section Generic

variable {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  [TotallyDisconnectedSpace D] [T2Space D] (I : Subgroup D) [I.Normal]
  {Pint Pmod : DiscMod (D ⧸ I)} [Module.Free ℤ Pint.obj.V] [Module.Finite ℤ Pint.obj.V]
  {ι : Type} [Fintype ι] (n : ℕ)

omit [IsTopologicalGroup D] [CompactSpace D] [TotallyDisconnectedSpace D] [T2Space D]
  [Module.Free ℤ Pint.obj.V] [Module.Finite ℤ Pint.obj.V] in
/-- **`hP` for the integral lift from its mod form**: if `Φ` acts on `P_mod` by `s` in the
coordinates `ePmod`, it acts on `P_int` by `s` after reduction. -/
theorem pcoeffMod_hP {eP : Pint.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n)}
    {ePmod : Pmod.obj.V ≃+ cycLevel n} {f : Pint ⟶ Pmod} (hf : IsPCoeffReduction I n eP ePmod f)
    (Φ : D ⧸ I) (s : cycLevel n)
    (hPmod : ∀ p : Pmod.obj.V, ePmod ((Pmod.obj.ρ Φ).asHom.hom p) = s * ePmod p)
    (p : Pint.obj.V) :
    intToLevel n (eP ((Pint.obj.ρ Φ).asHom.hom p)) = s * intToLevel n (eP p) := by
  rw [← hf, ← hf, hom_ρ_apply f.hom Φ p, hPmod]

/-- **`W(N ⊗ P_mod) ≃+ ι → ℤ/2ⁿ[Γ_n]`**: `levelCohModEquiv⁻¹` followed by `levelCycEquiv` for the
integral lift. -/
def levelCycEquivMod {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F) (N : DiscMod D)
    (htriv : ∀ (g : I) (m : N.obj.V), g • m = m) (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n)))
    (eP : Pint.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n)) (ePmod : Pmod.obj.V ≃+ cycLevel n)
    (f : Pint ⟶ Pmod) (hf : IsPCoeffReduction I n eP ePmod f) :
    (subgroupCoh I 1 (levelTwist I Pmod N)).obj.V ≃+ cycConeLevel ι n :=
  (levelCohModEquiv I f hf N (two_pow_smul_eq_zero_of_coord n eN)).symm.trans
    (levelCycEquiv I Pint n hq N htriv eN eP)

omit [Fintype ι] in
theorem levelCycEquivMod_apply {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    (N : DiscMod D) (htriv : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : Pint.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (ePmod : Pmod.obj.V ≃+ cycLevel n) (f : Pint ⟶ Pmod) (hf : IsPCoeffReduction I n eP ePmod f)
    (y : (subgroupCoh I 1 (levelTwist I Pmod N)).obj.V) :
    levelCycEquivMod I n hq N htriv eN eP ePmod f hf y =
      levelCycEquiv I Pint n hq N htriv eN eP
        ((levelCohModEquiv I f hf N (two_pow_smul_eq_zero_of_coord n eN)).symm y) := rfl

omit [Fintype ι] in
/-- `Φ - 1` transported: the value of `levelCycEquivMod` on `Φ y - y` is that of `levelCycEquiv`
on `Φ x - x` for the corresponding `x ∈ W(N ⊗ P_int)`. -/
theorem levelCycEquivMod_frobSub_eq {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    (N : DiscMod D) (htriv : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : Pint.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (ePmod : Pmod.obj.V ≃+ cycLevel n) (f : Pint ⟶ Pmod) (hf : IsPCoeffReduction I n eP ePmod f)
    (Φ : D ⧸ I) (y : (subgroupCoh I 1 (levelTwist I Pmod N)).obj.V) :
    levelCycEquivMod I n hq N htriv eN eP ePmod f hf
        (((subgroupCoh I 1 (levelTwist I Pmod N)).obj.ρ Φ).asHom.hom y - y) =
      levelCycEquiv I Pint n hq N htriv eN eP
        (((subgroupCoh I 1 (levelTwist I Pint N)).obj.ρ Φ).asHom.hom
            ((levelCohModEquiv I f hf N (two_pow_smul_eq_zero_of_coord n eN)).symm y) -
          (levelCohModEquiv I f hf N (two_pow_smul_eq_zero_of_coord n eN)).symm y) := by
  rw [levelCycEquivMod_apply, map_sub, levelCohModEquiv_symm_ρ]

/-- **Frobenius in coordinates, mod form**: `hPmod : ePmod (Φ • p) = s * ePmod p` replaces the
base tree's `hP` (no `intToLevel`). -/
theorem levelCycEquivMod_frob {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    (N : DiscMod D) (htriv : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : Pint.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (ePmod : Pmod.obj.V ≃+ cycLevel n) (f : Pint ⟶ Pmod) (hf : IsPCoeffReduction I n eP ePmod f)
    (Φ : D) (q qinv : ℕ)
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (hqinv : ∀ m : N.obj.V, (qinv * q) • m = m)
    (M : Matrix ι ι (ZMod (2 ^ n))) (s : cycLevel n)
    (hFr : ∀ m : N.obj.V, eN (qinv • (N.obj.ρ Φ).asHom.hom m) = M.mulVec (eN m))
    (hPmod : ∀ p : Pmod.obj.V, ePmod ((Pmod.obj.ρ (Φ : D ⧸ I)).asHom.hom p) = s * ePmod p)
    (y : (subgroupCoh I 1 (levelTwist I Pmod N)).obj.V) :
    levelCycEquivMod I n hq N htriv eN eP ePmod f hf
        (((subgroupCoh I 1 (levelTwist I Pmod N)).obj.ρ (Φ : D ⧸ I)).asHom.hom y) =
      s • (M.map (levelScalar n)).mulVec (levelCycEquivMod I n hq N htriv eN eP ePmod f hf y) := by
  rw [levelCycEquivMod_apply, levelCohModEquiv_symm_ρ]
  exact levelCycEquiv_frob I Pint n hq N htriv eN eP Φ q qinv htame hqinv M s hFr
    (pcoeffMod_hP I n hf _ s hPmod) _

variable {W : Type} [AddCommGroup W] [Module ℤ_[2] W] [DecidableEq ι]
  (b : Module.Basis ι ℤ_[2] W) (Fr : W →ₗ[ℤ_[2]] W) (σ : cycIwasawaRingˣ)

/-- **`Φ - 1 ↦ -cycConeN`, mod form**. -/
theorem levelCycEquivMod_frob_sub {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    (N : DiscMod D) (htriv : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : Pint.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (ePmod : Pmod.obj.V ≃+ cycLevel n) (f : Pint ⟶ Pmod) (hf : IsPCoeffReduction I n eP ePmod f)
    (Φ : D) (q qinv : ℕ)
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (hqinv : ∀ m : N.obj.V, (qinv * q) • m = m)
    (hFr : ∀ m : N.obj.V, eN (qinv • (N.obj.ρ Φ).asHom.hom m) = (frModMatrix b Fr n).mulVec (eN m))
    (hPmod : ∀ p : Pmod.obj.V, ePmod ((Pmod.obj.ρ (Φ : D ⧸ I)).asHom.hom p) =
      seqRingLimProj cycTransition n ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) * ePmod p)
    (y : (subgroupCoh I 1 (levelTwist I Pmod N)).obj.V) :
    levelCycEquivMod I n hq N htriv eN eP ePmod f hf
        (((subgroupCoh I 1 (levelTwist I Pmod N)).obj.ρ (Φ : D ⧸ I)).asHom.hom y - y) =
      -cycConeN b Fr σ n (levelCycEquivMod I n hq N htriv eN eP ePmod f hf y) := by
  rw [levelCycEquivMod_frobSub_eq, levelCycEquivMod_apply]
  exact levelCycEquiv_frob_sub I Pint n b Fr σ hq N htriv eN eP Φ q qinv htame hqinv hFr
    (pcoeffMod_hP I n hf _ _ hPmod) _

/-- **`ker(Φ - 1 | W(N ⊗ P_mod)) ≃+ ker(cycConeN b Fr σ n)`**. -/
def levelCycKerEquivMod {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    (N : DiscMod D) (htriv : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : Pint.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (ePmod : Pmod.obj.V ≃+ cycLevel n) (f : Pint ⟶ Pmod) (hf : IsPCoeffReduction I n eP ePmod f)
    (Φ : D) (q qinv : ℕ)
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (hqinv : ∀ m : N.obj.V, (qinv * q) • m = m)
    (hFr : ∀ m : N.obj.V, eN (qinv • (N.obj.ρ Φ).asHom.hom m) = (frModMatrix b Fr n).mulVec (eN m))
    (hPmod : ∀ p : Pmod.obj.V, ePmod ((Pmod.obj.ρ (Φ : D ⧸ I)).asHom.hom p) =
      seqRingLimProj cycTransition n ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) * ePmod p) :
    ((frobSub (D ⧸ I) (Φ : D ⧸ I)).app (subgroupCoh I 1 (levelTwist I Pmod N))).hom.ker ≃+
      (cycConeN b Fr σ n).toAddMonoidHom.ker :=
  kerEquivOfConjNeg (levelCycEquivMod I n hq N htriv eN eP ePmod f hf) _ _
    (levelCycEquivMod_frob_sub I n b Fr σ hq N htriv eN eP ePmod f hf Φ q qinv htame hqinv hFr
      hPmod)

/-- **`coker(Φ - 1 | W(N ⊗ P_mod)) ≃+ coker(cycConeN b Fr σ n)`**. -/
def levelCycCokerEquivMod {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    (N : DiscMod D) (htriv : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : Pint.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (ePmod : Pmod.obj.V ≃+ cycLevel n) (f : Pint ⟶ Pmod) (hf : IsPCoeffReduction I n eP ePmod f)
    (Φ : D) (q qinv : ℕ)
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (hqinv : ∀ m : N.obj.V, (qinv * q) • m = m)
    (hFr : ∀ m : N.obj.V, eN (qinv • (N.obj.ρ Φ).asHom.hom m) = (frModMatrix b Fr n).mulVec (eN m))
    (hPmod : ∀ p : Pmod.obj.V, ePmod ((Pmod.obj.ρ (Φ : D ⧸ I)).asHom.hom p) =
      seqRingLimProj cycTransition n ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) * ePmod p) :
    ((subgroupCoh I 1 (levelTwist I Pmod N)).obj.V ⧸
        ((frobSub (D ⧸ I) (Φ : D ⧸ I)).app (subgroupCoh I 1 (levelTwist I Pmod N))).hom.range) ≃+
      (cycConeLevel ι n ⧸ (cycConeN b Fr σ n).toAddMonoidHom.range) :=
  cokerEquivOfConjNeg (levelCycEquivMod I n hq N htriv eN eP ePmod f hf) _ _
    (levelCycEquivMod_frob_sub I n b Fr σ hq N htriv eN eP ePmod f hf Φ q qinv htame hqinv hFr
      hPmod)

end Generic

section GenericTrans

variable {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  [TotallyDisconnectedSpace D] [T2Space D] (I : Subgroup D) [I.Normal]
  {Pint Pmod Pint' Pmod' : DiscMod (D ⧸ I)} [Module.Free ℤ Pint.obj.V] [Module.Finite ℤ Pint.obj.V]
  [Module.Free ℤ Pint'.obj.V] [Module.Finite ℤ Pint'.obj.V] {ι : Type} (n : ℕ)

/-- **Transitions, mod form**: under the base tree's remaining input `LevelH1Natural` for `πN`,
if the integral lifts carry compatible reductions (`hcP`, `hsq`), then `levelCycEquivMod`
intertwines `W(πN ⊗ πP_mod)` with `cycConeTrans ι n`. -/
theorem levelCycEquivMod_trans [Fintype ι] {N' : Subgroup I} {F : I}
    (hq : HasTwoAdicFrobenius N' F) {N Nn : DiscMod D} (πN : Nn ⟶ N)
    (πPint : Pint' ⟶ Pint) (πPmod : Pmod' ⟶ Pmod)
    (htNn : ∀ (g : I) (m : Nn.obj.V), g • m = m) (htN : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (eP : Pint.obj.V ≃+ MonoidAlgebra ℤ (CycGroup n))
    (ePmod : Pmod.obj.V ≃+ cycLevel n) (f : Pint ⟶ Pmod) (hf : IsPCoeffReduction I n eP ePmod f)
    (eN' : Nn.obj.V ≃+ (ι → ZMod (2 ^ (n + 1))))
    (eP' : Pint'.obj.V ≃+ MonoidAlgebra ℤ (CycGroup (n + 1)))
    (ePmod' : Pmod'.obj.V ≃+ cycLevel (n + 1)) (f' : Pint' ⟶ Pmod')
    (hf' : IsPCoeffReduction I (n + 1) eP' ePmod' f') (hsq : πPint ≫ f = f' ≫ πPmod)
    (hA : LevelH1Natural I hq πN htNn
      (isTwoPrimary_of_two_pow (n + 1) (two_pow_smul_eq_zero_of_coord (n + 1) eN')) htN
      (isTwoPrimary_of_two_pow n (two_pow_smul_eq_zero_of_coord n eN)))
    (hcN : ∀ a i, eN (πN.hom.hom.hom a) i = cycCoeffReduction n (eN' a i))
    (hcP : ∀ p, eP (πPint.hom.hom.hom p) = intGroupReduction n (eP' p))
    (y : (subgroupCoh I 1 (levelTwist I Pmod' Nn)).obj.V) :
    levelCycEquivMod I n hq N htN eN eP ePmod f hf
        (((subgroupCohFunctor I 1).map (levelTwistMap I πN πPmod)).hom.hom.hom y) =
      cycConeTrans ι n (levelCycEquivMod I (n + 1) hq Nn htNn eN' eP' ePmod' f' hf' y) := by
  rw [levelCycEquivMod_apply, levelCycEquivMod_apply,
    levelCohModEquiv_symm_trans I f f' hf hf' πN πPint πPmod hsq _ _]
  exact levelCycEquiv_trans I n hq πN πPint htNn htN eN eP eN' eP' hA
    (tensIsoNaturalRight_ed4 I N πPint) hcN hcP _

end GenericTrans

section Deck

variable {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  [TotallyDisconnectedSpace D] [T2Space D] (I : Subgroup D) [I.Normal]
  (Pmod : DiscMod (D ⧸ I)) {ι : Type} [Fintype ι] (n : ℕ)

omit [CompactSpace D] [TotallyDisconnectedSpace D] [T2Space D] in
/-- The reduction from the integral deck lift is a coefficient reduction. -/
theorem isPCoeffReduction_deckIntToMod {ePmod : Pmod.obj.V ≃+ cycLevel n}
    {γ : D ⧸ I → CycGroup n} (hdeck : IsModDeckAction Pmod ePmod γ) :
    IsPCoeffReduction I n (deckIntLiftEquiv n _ (isOpen_ker_pcoeffDeckGamma hdeck)) ePmod
      (deckIntToMod hdeck) :=
  fun p => deckIntToMod_apply hdeck p

/-- **The level identification for a deck coefficient mod `2ⁿ`**:
`W(N ⊗ P_mod) ≃+ ι → ℤ/2ⁿ[Γ_n]`, from `ePmod` and the deck hypothesis only. -/
def levelCycEquivDeckMod {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    (N : DiscMod D) (htriv : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (ePmod : Pmod.obj.V ≃+ cycLevel n)
    (γ : D ⧸ I → CycGroup n) (hdeck : IsModDeckAction Pmod ePmod γ) :
    (subgroupCoh I 1 (levelTwist I Pmod N)).obj.V ≃+ cycConeLevel ι n :=
  haveI := deckIntLift_free n _ (isOpen_ker_pcoeffDeckGamma hdeck)
  haveI := deckIntLift_finite n _ (isOpen_ker_pcoeffDeckGamma hdeck)
  levelCycEquivMod I n hq N htriv eN (deckIntLiftEquiv n _ (isOpen_ker_pcoeffDeckGamma hdeck))
    ePmod (deckIntToMod hdeck) (isPCoeffReduction_deckIntToMod I Pmod n hdeck)

/-- **Frobenius in coordinates, deck mod form.** -/
theorem levelCycEquivDeckMod_frob {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    (N : DiscMod D) (htriv : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (ePmod : Pmod.obj.V ≃+ cycLevel n)
    (γ : D ⧸ I → CycGroup n) (hdeck : IsModDeckAction Pmod ePmod γ)
    (Φ : D) (q qinv : ℕ)
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (hqinv : ∀ m : N.obj.V, (qinv * q) • m = m)
    (M : Matrix ι ι (ZMod (2 ^ n))) (s : cycLevel n)
    (hFr : ∀ m : N.obj.V, eN (qinv • (N.obj.ρ Φ).asHom.hom m) = M.mulVec (eN m))
    (hPmod : ∀ p : Pmod.obj.V, ePmod ((Pmod.obj.ρ (Φ : D ⧸ I)).asHom.hom p) = s * ePmod p)
    (y : (subgroupCoh I 1 (levelTwist I Pmod N)).obj.V) :
    levelCycEquivDeckMod I Pmod n hq N htriv eN ePmod γ hdeck
        (((subgroupCoh I 1 (levelTwist I Pmod N)).obj.ρ (Φ : D ⧸ I)).asHom.hom y) =
      s • (M.map (levelScalar n)).mulVec (levelCycEquivDeckMod I Pmod n hq N htriv eN ePmod γ hdeck y) := by
  have := deckIntLift_free n _ (isOpen_ker_pcoeffDeckGamma hdeck)
  have := deckIntLift_finite n _ (isOpen_ker_pcoeffDeckGamma hdeck)
  exact levelCycEquivMod_frob I n hq N htriv eN _ ePmod _
    (isPCoeffReduction_deckIntToMod I Pmod n hdeck) Φ q qinv htame hqinv M s hFr hPmod y

omit [IsTopologicalGroup D] [CompactSpace D] [TotallyDisconnectedSpace D] [T2Space D] in
/-- Under the deck hypothesis with `γ Φ = cycFrob q n`, `Φ` acts on `P_mod` by `proj_n σ_q⁻¹`
(the mod form `hPmod`). -/
theorem deckMod_hPmod_cycFrobUnit {ePmod : Pmod.obj.V ≃+ cycLevel n} {γ : D ⧸ I → CycGroup n}
    (hdeck : IsModDeckAction Pmod ePmod γ) (Φ : D ⧸ I) (q : ℤ) (hqodd : Odd q)
    (hγ : γ Φ = (ZInQ.Manuscript.RC.Even.cycFrob q hqodd n : CycGroup n)) (p : Pmod.obj.V) :
    ePmod ((Pmod.obj.ρ Φ).asHom.hom p) =
      seqRingLimProj cycTransition n (((cycFrobUnit q hqodd)⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) *
        ePmod p := by
  rw [isModDeckAction_apply hdeck, hγ, proj_cycFrobUnit_inv]

variable {W : Type} [AddCommGroup W] [Module ℤ_[2] W] [DecidableEq ι]
  (b : Module.Basis ι ℤ_[2] W) (Fr : W →ₗ[ℤ_[2]] W) (σ : cycIwasawaRingˣ)

/-- **`Φ - 1 ↦ -cycConeN`, deck mod form** (general `σ`, mod hypothesis `hPmod`). -/
theorem levelCycEquivDeckMod_frob_sub {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    (N : DiscMod D) (htriv : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (ePmod : Pmod.obj.V ≃+ cycLevel n)
    (γ : D ⧸ I → CycGroup n) (hdeck : IsModDeckAction Pmod ePmod γ)
    (Φ : D) (q qinv : ℕ)
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (hqinv : ∀ m : N.obj.V, (qinv * q) • m = m)
    (hFr : ∀ m : N.obj.V, eN (qinv • (N.obj.ρ Φ).asHom.hom m) = (frModMatrix b Fr n).mulVec (eN m))
    (hPmod : ∀ p : Pmod.obj.V, ePmod ((Pmod.obj.ρ (Φ : D ⧸ I)).asHom.hom p) =
      seqRingLimProj cycTransition n ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) * ePmod p)
    (y : (subgroupCoh I 1 (levelTwist I Pmod N)).obj.V) :
    levelCycEquivDeckMod I Pmod n hq N htriv eN ePmod γ hdeck
        (((subgroupCoh I 1 (levelTwist I Pmod N)).obj.ρ (Φ : D ⧸ I)).asHom.hom y - y) =
      -cycConeN b Fr σ n (levelCycEquivDeckMod I Pmod n hq N htriv eN ePmod γ hdeck y) := by
  have := deckIntLift_free n _ (isOpen_ker_pcoeffDeckGamma hdeck)
  have := deckIntLift_finite n _ (isOpen_ker_pcoeffDeckGamma hdeck)
  exact levelCycEquivMod_frob_sub I n b Fr σ hq N htriv eN _ ePmod _
    (isPCoeffReduction_deckIntToMod I Pmod n hdeck) Φ q qinv htame hqinv hFr hPmod y

/-- **The odd-place level cone at `σ_q`, deck mod form**: with `γ Φ = cycFrob q n`, no `hPmod`. -/
theorem levelCycEquivDeckMod_frob_sub_cycFrobUnit {N' : Subgroup I} {F : I}
    (hq : HasTwoAdicFrobenius N' F) (N : DiscMod D) (htriv : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (ePmod : Pmod.obj.V ≃+ cycLevel n)
    (γ : D ⧸ I → CycGroup n) (hdeck : IsModDeckAction Pmod ePmod γ)
    (Φ : D) (q qinv : ℕ) (hqodd : Odd (q : ℤ))
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (hqinv : ∀ m : N.obj.V, (qinv * q) • m = m)
    (hFr : ∀ m : N.obj.V, eN (qinv • (N.obj.ρ Φ).asHom.hom m) = (frModMatrix b Fr n).mulVec (eN m))
    (hγ : γ (Φ : D ⧸ I) = (ZInQ.Manuscript.RC.Even.cycFrob (q : ℤ) hqodd n : CycGroup n))
    (y : (subgroupCoh I 1 (levelTwist I Pmod N)).obj.V) :
    levelCycEquivDeckMod I Pmod n hq N htriv eN ePmod γ hdeck
        (((subgroupCoh I 1 (levelTwist I Pmod N)).obj.ρ (Φ : D ⧸ I)).asHom.hom y - y) =
      -cycConeN b Fr (cycFrobUnit (q : ℤ) hqodd) n
        (levelCycEquivDeckMod I Pmod n hq N htriv eN ePmod γ hdeck y) :=
  levelCycEquivDeckMod_frob_sub I Pmod n b Fr _ hq N htriv eN ePmod γ hdeck Φ q qinv htame hqinv
    hFr (deckMod_hPmod_cycFrobUnit I Pmod n hdeck _ q hqodd hγ) y

/-- **The concrete coefficient Galois structure, deck mod form**: `P_mod` is the deck module of a
cyclotomic character `χ` (`ePmod (g • ePmod.symm y) = deckAct n χ g y`) and `χ Φ = q`. -/
theorem levelCycEquivDeckMod_frob_sub_deck {N' : Subgroup I} {F : I}
    (hq : HasTwoAdicFrobenius N' F) (N : DiscMod D) (htriv : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (ePmod : Pmod.obj.V ≃+ cycLevel n)
    (Φ : D) (q qinv : ℕ) (hqodd : Odd (q : ℤ))
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (hqinv : ∀ m : N.obj.V, (qinv * q) • m = m)
    (hFr : ∀ m : N.obj.V, eN (qinv • (N.obj.ρ Φ).asHom.hom m) = (frModMatrix b Fr n).mulVec (eN m))
    (χ : D ⧸ I →* (ZMod (2 ^ (n + 2)))ˣ)
    (hPdeck : IsModDeckAction Pmod ePmod (deckGamma n χ))
    (hχΦ : (χ (Φ : D ⧸ I) : ZMod (2 ^ (n + 2))) = q)
    (y : (subgroupCoh I 1 (levelTwist I Pmod N)).obj.V) :
    levelCycEquivDeckMod I Pmod n hq N htriv eN ePmod (deckGamma n χ) hPdeck
        (((subgroupCoh I 1 (levelTwist I Pmod N)).obj.ρ (Φ : D ⧸ I)).asHom.hom y - y) =
      -cycConeN b Fr (cycFrobUnit (q : ℤ) hqodd) n
        (levelCycEquivDeckMod I Pmod n hq N htriv eN ePmod (deckGamma n χ) hPdeck y) :=
  levelCycEquivDeckMod_frob_sub_cycFrobUnit I Pmod n b Fr hq N htriv eN ePmod _ hPdeck Φ q qinv
    hqodd htame hqinv hFr (deckGamma_eq_cycFrob n χ (Φ : D ⧸ I) q hqodd hχΦ) y

omit [IsTopologicalGroup D] [CompactSpace D] [TotallyDisconnectedSpace D] [T2Space D] in
/-- The deck hypothesis in the form `ePmod (g • ePmod.symm y) = deckAct n χ g y`. -/
theorem isModDeckAction_of_deckAct {ePmod : Pmod.obj.V ≃+ cycLevel n}
    (χ : D ⧸ I →* (ZMod (2 ^ (n + 2)))ˣ)
    (h : ∀ g y, ePmod ((Pmod.obj.ρ g).asHom.hom (ePmod.symm y)) = deckAct n χ g y) :
    IsModDeckAction Pmod ePmod (deckGamma n χ) :=
  h

/-- **`ker(Φ - 1 | W(N ⊗ P_mod)) ≃+ ker(cycConeN)`, deck mod form.** -/
def levelCycKerEquivDeckMod {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    (N : DiscMod D) (htriv : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (ePmod : Pmod.obj.V ≃+ cycLevel n)
    (γ : D ⧸ I → CycGroup n) (hdeck : IsModDeckAction Pmod ePmod γ)
    (Φ : D) (q qinv : ℕ)
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (hqinv : ∀ m : N.obj.V, (qinv * q) • m = m)
    (hFr : ∀ m : N.obj.V, eN (qinv • (N.obj.ρ Φ).asHom.hom m) = (frModMatrix b Fr n).mulVec (eN m))
    (hPmod : ∀ p : Pmod.obj.V, ePmod ((Pmod.obj.ρ (Φ : D ⧸ I)).asHom.hom p) =
      seqRingLimProj cycTransition n ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) * ePmod p) :
    ((frobSub (D ⧸ I) (Φ : D ⧸ I)).app (subgroupCoh I 1 (levelTwist I Pmod N))).hom.ker ≃+
      (cycConeN b Fr σ n).toAddMonoidHom.ker :=
  kerEquivOfConjNeg (levelCycEquivDeckMod I Pmod n hq N htriv eN ePmod γ hdeck) _ _
    (levelCycEquivDeckMod_frob_sub I Pmod n b Fr σ hq N htriv eN ePmod γ hdeck Φ q qinv htame
      hqinv hFr hPmod)

/-- **`coker(Φ - 1 | W(N ⊗ P_mod)) ≃+ coker(cycConeN)`, deck mod form.** -/
def levelCycCokerEquivDeckMod {N' : Subgroup I} {F : I} (hq : HasTwoAdicFrobenius N' F)
    (N : DiscMod D) (htriv : ∀ (g : I) (m : N.obj.V), g • m = m)
    (eN : N.obj.V ≃+ (ι → ZMod (2 ^ n))) (ePmod : Pmod.obj.V ≃+ cycLevel n)
    (γ : D ⧸ I → CycGroup n) (hdeck : IsModDeckAction Pmod ePmod γ)
    (Φ : D) (q qinv : ℕ)
    (htame : ∀ U : Subgroup I, IsOpen (U : Set I) → F⁻¹ * conjInv I Φ F ^ q ∈ N' ⊔ U)
    (hqinv : ∀ m : N.obj.V, (qinv * q) • m = m)
    (hFr : ∀ m : N.obj.V, eN (qinv • (N.obj.ρ Φ).asHom.hom m) = (frModMatrix b Fr n).mulVec (eN m))
    (hPmod : ∀ p : Pmod.obj.V, ePmod ((Pmod.obj.ρ (Φ : D ⧸ I)).asHom.hom p) =
      seqRingLimProj cycTransition n ((σ⁻¹ : cycIwasawaRingˣ) : cycIwasawaRing) * ePmod p) :
    ((subgroupCoh I 1 (levelTwist I Pmod N)).obj.V ⧸
        ((frobSub (D ⧸ I) (Φ : D ⧸ I)).app (subgroupCoh I 1 (levelTwist I Pmod N))).hom.range) ≃+
      (cycConeLevel ι n ⧸ (cycConeN b Fr σ n).toAddMonoidHom.range) :=
  cokerEquivOfConjNeg (levelCycEquivDeckMod I Pmod n hq N htriv eN ePmod γ hdeck) _ _
    (levelCycEquivDeckMod_frob_sub I Pmod n b Fr σ hq N htriv eN ePmod γ hdeck Φ q qinv htame
      hqinv hFr hPmod)

end Deck

end ZInQ.Contrib.K16LocalCone
