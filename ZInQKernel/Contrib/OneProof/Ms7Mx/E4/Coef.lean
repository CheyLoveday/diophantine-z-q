import ZInQKernel.Contrib.OneProof.Ms7Mx.E4.ModT
import ZInQKernel.Contrib.OneProof.MsHeegnerStages.FibreStage
import ZInQKernel.Contrib.OneProof.RC.KummerMaps.LocalGlobal

/-!
# The coefficient map `T₂E → M_s` at the fibre `t = 0` (piece (a) of Lemma 8.8)

Manuscript `diophantine_zq.tex`, Lemma 8.8 (tex 3895–3986: at `t = 0` the stage coefficients
`M_s = (T₂E ⊗ A_s)(χ_h (1 + t)^ξ)` reduce to `T₂E ⊗ ℤ/2^s`), (5.7c) (tex 5315–5324), and the
coefficient modules of tex 2724–2727.

* `gTors`, `gTorsEquiv`: the comparison `E(K_S)[N] → E(K̄)[N]` along `K_S ⊂ K̄`, equivariant for
  `G_K` through the restriction `G_K → G_{K,S}`, bijective when `E[N] ⊂ E(K_S)` (PROVED; the
  global counterpart of lane RC28's local `compTors`).
* `tauS`: the resulting identification `E(K_S)[N] ≃ E(K_{S₀})[N]` for two supports with full
  `N`-torsion, and `tauS_infl`: it intertwines the inflations from `G_{K,S'}` for `S, S₀ ⊆ S'`
  (PROVED).

Kinds: definitions and PROVED. No inputs.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E4

open NumberField IsDedekindDomain WeierstrassCurve
open scoped TensorProduct
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Contrib.CloudB3RC53.RankCounts (unramifiedOutside resAbs resAbs_apply_coe
  resAbs_surjective resUnr_comp)

/-! ### Torsion over `K_S` inside torsion over `K̄` -/

section GlobalTorsion

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}

omit [NumberField K] in
/-- `σ ∈ G_K` acts on `K_S ⊂ K̄` through its restriction to `K_S`. PROVED. -/
theorem inclS_resAbsCont (σ : Field.absoluteGaloisGroup K) (x : KS K S) :
    inclS K S (galS K S (resAbsCont K S σ) x) = σ.toAlgHom (inclS K S x) :=
  resAbs_apply_coe K S σ x

variable (W : WeierstrassCurve K)

/-- **The point map `E(K_S) → E(K̄)`** along `K_S ⊂ K̄`. Definition. -/
def gPt : (W.baseChange (KS K S)).toAffine.Point →+ PtAlg K W :=
  Affine.Point.map (W' := W) (inclS K S)

omit [NumberField K] in
theorem gPt_some {x y : KS K S} (hxy : (W.baseChange (KS K S)).toAffine.Nonsingular x y) :
    gPt W (.some x y hxy) =
      ptEquiv K W (.some (inclS K S x) (inclS K S y)
        ((W.toAffine.baseChange_nonsingular (inclS K S).injective x y).mpr hxy)) :=
  rfl

omit [NumberField K] in
theorem gPt_injective : Function.Injective (gPt (S := S) W) :=
  Affine.Point.map_injective (inclS K S)

omit [NumberField K] in
/-- **The point map is `G_K`-equivariant** through the restriction `G_K → G_{K,S}`. PROVED. -/
theorem gPt_smul (σ : Field.absoluteGaloisGroup K) (P : (W.baseChange (KS K S)).toAffine.Point) :
    gPt W (Affine.Point.map (galS K S (resAbsCont K S σ)).toAlgHom P) = σ • gPt W P := by
  rcases P with _ | ⟨x, y, hxy⟩
  · rw [← Affine.Point.zero_def, map_zero, map_zero, smul_zero]
  · rw [Affine.Point.map_some, gPt_some, gPt_some, smul_ptEquiv]
    congr 1
    change _ = Affine.Point.some (σ.toAlgHom (inclS K S x)) (σ.toAlgHom (inclS K S y)) _
    exact some_eq_some (inclS_resAbsCont σ x) (inclS_resAbsCont σ y) _ _

variable (N : ℕ)

/-- **The torsion comparison `E(K_S)[N] → E(K̄)[N]`.** Definition. -/
def gTors : TorsS K S W N →+ TorsAlg K W N where
  toFun P := ⟨gPt W (P : (W.baseChange (KS K S)).toAffine.Point), by
    rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.1 P.2,
      map_zero]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add (gPt W) _ _)

omit [NumberField K] in
theorem coe_gTors (P : TorsS K S W N) :
    (gTors W N P : PtAlg K W) = gPt W (P : (W.baseChange (KS K S)).toAffine.Point) :=
  rfl

omit [NumberField K] in
theorem gTors_injective : Function.Injective (gTors (S := S) W N) := fun _ _ h =>
  Subtype.ext (gPt_injective W (congrArg Subtype.val h))

omit [NumberField K] in
/-- **The torsion comparison is `G_K`-equivariant.** PROVED. -/
theorem gTors_smul (σ : Field.absoluteGaloisGroup K) (P : TorsS K S W N) :
    gTors W N (resAbsCont K S σ • P) = σ • gTors W N P := by
  apply Subtype.ext
  rw [coe_gTors, coe_smul_torsS, gPt_smul, coe_smul_torsAlg, coe_gTors]

/-- `E(K̄)[N]` has `N²` points (`N ≠ 0`, characteristic zero; vendored Tau Ceti
`WeierstrassCurve.natCard_torsionBy`). PROVED. -/
theorem natCard_torsAlg_global [W.IsElliptic] [NeZero N] :
    Nat.card (TorsAlg K W N) = N ^ 2 := by
  classical
  have hN : ((N : ℤ) : AlgebraicClosure K) ≠ 0 := by
    exact_mod_cast (Nat.cast_ne_zero.2 (NeZero.ne N) : ((N : ℕ) : AlgebraicClosure K) ≠ 0)
  have h := (W.baseChange (AlgebraicClosure K)).natCard_torsionBy (n := (N : ℤ)) hN
  rw [Int.natAbs_natCast] at h
  exact h

/-- **Under `E[N] ⊂ E(K_S)` the torsion comparison is bijective.** PROVED from GLUE
(`FullTorsion`). -/
theorem gTors_bijective [W.IsElliptic] [NeZero N] (hW : FullTorsion K S W N) :
    Function.Bijective (gTors (S := S) W N) :=
  (gTors_injective W N).bijective_of_nat_card_le (by rw [natCard_torsAlg_global, hW])

/-- The identification `E(K_S)[N] ≃+ E(K̄)[N]` under `FullTorsion`. Definition. -/
def gTorsEquiv [W.IsElliptic] [NeZero N] (hW : FullTorsion K S W N) :
    TorsS K S W N ≃+ TorsAlg K W N :=
  AddEquiv.ofBijective (gTors W N) (gTors_bijective W N hW)

theorem gTorsEquiv_apply [W.IsElliptic] [NeZero N] (hW : FullTorsion K S W N) (P : TorsS K S W N) :
    gTorsEquiv W N hW P = gTors W N P :=
  rfl

end GlobalTorsion

/-! ### Two supports with full torsion -/

section TwoSupports

variable {K : Type} [Field K] [NumberField K] {S S₀ : Set (HeightOneSpectrum (𝓞 K))}
  (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) [NeZero N]
  (hW : FullTorsion K S W N) (hW₀ : FullTorsion K S₀ W N)

/-- **The identification `E(K_S)[N] ≃ E(K_{S₀})[N]`** of two supports with full `N`-torsion,
through `E(K̄)[N]`. Definition. -/
def tauS : TorsS K S W N ≃+ TorsS K S₀ W N :=
  (gTorsEquiv W N hW).trans (gTorsEquiv W N hW₀).symm

/-- `tauS` is `G_K`-equivariant through the two restrictions. PROVED. -/
theorem tauS_resAbsCont (σ : Field.absoluteGaloisGroup K) (P : TorsS K S W N) :
    tauS W N hW hW₀ (resAbsCont K S σ • P) = resAbsCont K S₀ σ • tauS W N hW hW₀ P := by
  apply (gTorsEquiv W N hW₀).injective
  have e1 : gTorsEquiv W N hW₀ (tauS W N hW hW₀ (resAbsCont K S σ • P)) =
      gTors W N (resAbsCont K S σ • P) :=
    AddEquiv.apply_symm_apply _ _
  have e2 : gTorsEquiv W N hW₀ (tauS W N hW hW₀ P) = gTors W N P :=
    AddEquiv.apply_symm_apply _ _
  rw [e1, gTors_smul, gTorsEquiv_apply, gTors_smul, ← gTorsEquiv_apply W N hW₀, e2]

/-- **`tauS` intertwines the inflations** from `G_{K,S'}` for `S, S₀ ⊆ S'`. PROVED. -/
theorem tauS_infl {S' : Set (HeightOneSpectrum (𝓞 K))} (h : S ⊆ S') (h₀ : S₀ ⊆ S')
    (g : GKS K S') (P : TorsS K S W N) :
    tauS W N hW hW₀ (inflMap K h g • P) = inflMap K h₀ g • tauS W N hW hW₀ P := by
  obtain ⟨σ, rfl⟩ : ∃ σ, resAbsCont K S' σ = g := resAbs_surjective K S' g
  have e1 : inflMap K h (resAbsCont K S' σ) = resAbsCont K S σ := resUnr_comp K h σ
  have e2 : inflMap K h₀ (resAbsCont K S' σ) = resAbsCont K S₀ σ := resUnr_comp K h₀ σ
  rw [e1, e2, tauS_resAbsCont]

end TwoSupports

/-! ### The coefficient map at a stage -/

section StageRingFacts

open ZInQ.Manuscript.RC.Wiring (StageRing stageMk LamI)
open ZInQ.Manuscript.RC.Limits (stageIdeal stageEquiv stageEquiv_mk stageMap X_pow_dvd_sub_trunc)
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef tA)
open ZInQ.Contrib.OneProof.MsHeegnerStages (fib0 fib0_stageMk Rz)

/-- **`ℤ₂ → A_s` factors through `ℤ/2^s`**: the image of `a` is that of its residue `resN s a`.
PROVED. -/
theorem algebraMap_stageRing (s : ℕ) (a : ℤ_[2]) :
    algebraMap ℤ_[2] (StageRing s) a = ((resN s a : ℕ) : StageRing s) := by
  have hk : a - ((resN s a : ℕ) : ℤ_[2]) ∈ RingHom.ker (PadicInt.toZModPow (p := 2) s) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, resN, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hk
  obtain ⟨b, hb⟩ := hk
  have e : algebraMap ℤ_[2] (StageRing s) a - ((resN s a : ℕ) : StageRing s) =
      (2 : StageRing s) ^ s * algebraMap ℤ_[2] (StageRing s) b := by
    rw [← map_natCast (algebraMap ℤ_[2] (StageRing s)), ← map_sub, hb, map_mul, map_pow,
      map_natCast, Nat.cast_ofNat]
  have h2 : (2 : StageRing s) ^ s = 0 := by
    have h : stageMk s ((2 : LamI) ^ s) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_insert _ _))
    rwa [map_pow, map_ofNat] at h
  rw [← sub_eq_zero, e, h2, zero_mul]

/-- **`stageEquiv` sends `t` to `t`.** PROVED. -/
theorem stageEquiv_t (s : ℕ) : stageEquiv s (stageMk s PowerSeries.X) = tA s := by
  rw [stageEquiv_mk]
  change Ideal.Quotient.mk _ (PowerSeries.trunc s (PowerSeries.map (PadicInt.toZModPow s)
    PowerSeries.X)) = Ideal.Quotient.mk _ Polynomial.X
  rw [PowerSeries.map_X, Ideal.Quotient.eq, ← neg_sub, Ideal.neg_mem_iff]
  have h := X_pow_dvd_sub_trunc s (Polynomial.X : Polynomial (ZMod (2 ^ s)))
  rw [Polynomial.coe_X] at h
  exact Ideal.mem_span_singleton.2 h

/-- `t ↦ 0` kills `t`. PROVED. -/
theorem fib0_t (s : ℕ) : fib0 s (stageMk s PowerSeries.X) = 0 := by
  rw [fib0_stageMk, PowerSeries.constantCoeff_X, map_zero]

/-- `t ↦ 0` is compatible with the two structures over `ℤ₂`. PROVED. -/
theorem fib0_algebraMap (s : ℕ) (a : ℤ_[2]) :
    fib0 s (algebraMap ℤ_[2] (StageRing s) a) = algebraMap ℤ_[2] (Rz s) a := by
  change fib0 s (stageMk s (PowerSeries.C a)) = Ideal.Quotient.mk _ a
  rw [fib0_stageMk, PowerSeries.constantCoeff_C]

end StageRingFacts

/-! ### The coefficient map of a stage -/

section TateSmul

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  {W : WeierstrassCurve K}

/-- The projection to level `n` turns the `ℤ₂`-action into the action of the residue. PROVED. -/
theorem projLev_padicSmul (n : ℕ) (a : ℤ_[2]) (y : TateS K S W) :
    projLev n (a • y) = resN n a • projLev n y :=
  Subtype.ext (TateS.pt_padicSmul a y n)

end TateSmul

/-- **`h_0 = 1`**: at the address `0` all exponents vanish (tex 2726). PROVED. -/
theorem family_h_zero (Fam : ZInQ.Manuscript.RC.Family) : Fam.h 0 = 1 := by
  simp [ZInQ.Manuscript.RC.Family.h]

section Stage

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef tA isUnit_one_add_tA unitPowHom_apply)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ) {S : Set (HeightOneSpectrum (𝓞 C.K))}
  (hFull : ∀ n : ℕ, FullTorsion C.K S ((Ecurve ℓ).baseChange C.K) (2 ^ n)) (s : ℕ)

/-- **`E(K_S)[2^s] ≃ E(K_{S₀ s})[2^s]`** (full `2^s`-torsion over both: `hFull` and the
presentation's `full`). Definition. -/
def stageTors : Lev C.K S ((Ecurve ℓ).baseChange C.K) s ≃+
    TorsS C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) ((2 ^ s : ℕ) : ℤ) :=
  tauS ((Ecurve ℓ).baseChange C.K) (2 ^ s) (hFull s) ((P.full s).full s)

/-- `stageTors` intertwines the inflations from `G_{K,S s}`. PROVED. -/
theorem stageTors_infl (hSs : S ⊆ P.S s) (g : GKS C.K (P.S s))
    (z : Lev C.K S ((Ecurve ℓ).baseChange C.K) s) :
    stageTors P hFull s (inflMap C.K hSs g • z) = inflMap C.K (P.hS s) g • stageTors P hFull s z :=
  tauS_infl ((Ecurve ℓ).baseChange C.K) (2 ^ s) (hFull s) ((P.full s).full s) hSs (P.hS s) g z

/-- An element of `A_s ⊗ E(K_{S₀ s})[2^s]` as an element of `M_s`. Definition. -/
def famMk (z : Acoef s ⊗[ℤ] TorsS C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) ((2 ^ s : ℕ) : ℤ)) :
    famM P s s :=
  CoefMod.equiv (Acoef s) (P.alphaF s s) _ z

omit [(Ecurve ℓ).IsElliptic] in
theorem famMk_add (a b : Acoef s ⊗[ℤ] TorsS C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K)
    ((2 ^ s : ℕ) : ℤ)) : famMk P s (a + b) = famMk P s a + famMk P s b :=
  map_add (CoefMod.equiv (Acoef s) (P.alphaF s s) _) a b

omit [(Ecurve ℓ).IsElliptic] in
theorem famMk_sub (a b : Acoef s ⊗[ℤ] TorsS C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K)
    ((2 ^ s : ℕ) : ℤ)) : famMk P s (a - b) = famMk P s a - famMk P s b :=
  map_sub (CoefMod.equiv (Acoef s) (P.alphaF s s) _) a b

omit [(Ecurve ℓ).IsElliptic] in
theorem famMk_nsmul (n : ℕ) (a : Acoef s ⊗[ℤ] TorsS C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K)
    ((2 ^ s : ℕ) : ℤ)) : famMk P s (n • a) = n • famMk P s a :=
  map_nsmul (CoefMod.equiv (Acoef s) (P.alphaF s s) _) n a

omit [(Ecurve ℓ).IsElliptic] in
theorem famMk_smul (r : Acoef s) (a : Acoef s ⊗[ℤ] TorsS C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K)
    ((2 ^ s : ℕ) : ℤ)) : famMk P s (r • a) = r • famMk P s a :=
  map_smul (CoefMod.equiv (Acoef s) (P.alphaF s s) _) r a

omit [(Ecurve ℓ).IsElliptic] in
/-- The Galois action on `M_s = (E[2^s] ⊗ A_s)(α)` inflated to `G_{K,S s}`. PROVED. -/
theorem smul_famMk (g : GKS C.K (P.S s)) (a : Acoef s)
    (y : TorsS C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) ((2 ^ s : ℕ) : ℤ)) :
    g • famMk P s (a ⊗ₜ[ℤ] y) = famMk P s
      ((((P.alphaF s s (inflMap C.K (P.hS s) g) : (Acoef s)ˣ) : Acoef s) * a) ⊗ₜ[ℤ]
        (inflMap C.K (P.hS s) g • y)) :=
  CoefMod.smul_tmul (Acoef s) (P.alphaF s s) _ (inflMap C.K (P.hS s) g) a y

omit [(Ecurve ℓ).IsElliptic] in
/-- The stage ring acts on `M_s` through `stageEquiv`. PROVED. -/
theorem smul_famM (r : StageRing s) (m : famM P s s) :
    r • m = (ZInQ.Manuscript.RC.Limits.stageEquiv s r : Acoef s) • m :=
  rfl

/-- **The coefficient map `T₂E → M_s`** at the fibre `t = 0` (tex 2724–2727, 3912–3916):
`y ↦ 1 ⊗ (y mod 2^s)`, semilinear over `ℤ₂ → A_s`. Definition. -/
def stageCoef : TateS C.K S ((Ecurve ℓ).baseChange C.K) →ₛₗ[algebraMap ℤ_[2] (StageRing s)]
    famM P s s where
  toFun y := famMk P s ((1 : Acoef s) ⊗ₜ[ℤ] stageTors P hFull s (projLev s y))
  map_add' y y' := by
    simp only [map_add, TensorProduct.tmul_add, famMk_add]
  map_smul' a y := by
    rw [projLev_padicSmul, map_nsmul,
      show (1 : Acoef s) ⊗ₜ[ℤ] (resN s a • stageTors P hFull s (projLev s y)) =
        resN s a • ((1 : Acoef s) ⊗ₜ[ℤ] stageTors P hFull s (projLev s y)) from
        map_nsmul (TensorProduct.mk ℤ (Acoef s) _ (1 : Acoef s)) _ _,
      famMk_nsmul, algebraMap_stageRing, Nat.cast_smul_eq_nsmul]

theorem stageCoef_apply (y : TateS C.K S ((Ecurve ℓ).baseChange C.K)) :
    stageCoef P hFull s y = famMk P s ((1 : Acoef s) ⊗ₜ[ℤ] stageTors P hFull s (projLev s y)) :=
  rfl

/-- The coefficient map is continuous (it factors through the discrete level `2^s`). PROVED. -/
theorem continuous_stageCoef : Continuous (stageCoef P hFull s) := by
  let _ : TopologicalSpace (Lev C.K S ((Ecurve ℓ).baseChange C.K) s) := ⊥
  have _ : DiscreteTopology (Lev C.K S ((Ecurve ℓ).baseChange C.K) s) := ⟨rfl⟩
  exact (continuous_of_discreteTopology (f := fun z : Lev C.K S ((Ecurve ℓ).baseChange C.K) s =>
    famMk P s ((1 : Acoef s) ⊗ₜ[ℤ] stageTors P hFull s z))).comp (continuous_projLev s)

omit [(Ecurve ℓ).IsElliptic] in
/-- **At `h_x = 1` the quadratic character is trivial**: `√h = ±1` is fixed. PROVED. -/
theorem sh_fixed (hh : Fam.h x = 1) (g : GKS C.K (P.S₀ s)) :
    galS C.K (P.S₀ s) g (P.sh s) = P.sh s := by
  have h1 : P.sh s ^ 2 = 1 := by rw [P.hs s, hh]; simp
  have h2 : (P.sh s - 1) * (P.sh s + 1) = 0 := by linear_combination h1
  rcases mul_eq_zero.1 h2 with h | h
  · rw [sub_eq_zero.1 h, map_one]
  · rw [eq_neg_of_add_eq_zero_left h, map_neg, map_one]

omit [(Ecurve ℓ).IsElliptic] in
theorem quadChar_eq_one_of_h (hh : Fam.h x = 1) (g : GKS C.K (P.S₀ s)) :
    quadChar (P.sh s) (P.hs s) (P.hs0 s) g = 1 := by
  have hspec := quadChar_spec (P.sh s) (P.hs s) (P.hs0 s) g
  rw [sh_fixed P s hh g] at hspec
  rcases Int.units_eq_one_or (quadChar (P.sh s) (P.hs s) (P.hs0 s) g) with hq | hq
  · exact hq
  · exfalso
    rw [hq, Units.val_neg, Units.val_one, neg_one_zsmul] at hspec
    have h2 : (2 : KS C.K (P.S₀ s)) * P.sh s = 0 := by linear_combination hspec
    exact P.hs0 s ((mul_eq_zero.mp h2).resolve_left two_ne_zero)

omit [(Ecurve ℓ).IsElliptic] in
/-- **At `h_x = 1` the stage character is `(1 + t)^ξ`.** PROVED. -/
theorem alphaF_val (hh : Fam.h x = 1) (g : GKS C.K (P.S₀ s)) :
    ((P.alphaF s s g : (Acoef s)ˣ) : Acoef s) =
      (1 + tA s) ^ (Multiplicative.toAdd (P.ξ s g)).val := by
  change ((charMul ((intUnitsTo (Acoef s)).comp (quadChar (P.sh s) (P.hs s) (P.hs0 s)))
    ((P.ψf s s).comp (P.ξ s)) g : (Acoef s)ˣ) : Acoef s) = _
  rw [charMul_apply, MonoidHom.comp_apply, MonoidHom.comp_apply, quadChar_eq_one_of_h P s hh g,
    map_one, one_mul, P.hψf s, unitPowHom_apply, Units.val_pow_eq_pow_val]
  rfl

omit [(Ecurve ℓ).IsElliptic] in
/-- **`α(g) − 1` is divisible by `t`** at `h_x = 1`. PROVED. -/
theorem alphaF_sub_one (hh : Fam.h x = 1) (g : GKS C.K (P.S₀ s)) :
    ((P.alphaF s s g : (Acoef s)ˣ) : Acoef s) - 1 =
      tA s * ∑ i ∈ Finset.range (Multiplicative.toAdd (P.ξ s g)).val, (1 + tA s) ^ i := by
  rw [alphaF_val P s hh g]
  have h := geom_sum_mul (1 + tA s) (Multiplicative.toAdd (P.ξ s g)).val
  rw [add_sub_cancel_left] at h
  rw [← h, mul_comm]

/-- **The action defect of the coefficient map lies in `t • M_s`** (at `h_x = 1`): for
`g ∈ G_{K,S s}`, `g • c(y) − c(infl(g) • y) = t • z`. PROVED. -/
theorem stageCoef_defect (hh : Fam.h x = 1) (hSs : S ⊆ P.S s) (g : GKS C.K (P.S s))
    (y : TateS C.K S ((Ecurve ℓ).baseChange C.K)) :
    ∃ z : famM P s s, g • stageCoef P hFull s y - stageCoef P hFull s (inflMap C.K hSs g • y) =
      stageMk s PowerSeries.X • z := by
  refine ⟨famMk P s
    ((∑ i ∈ Finset.range (Multiplicative.toAdd (P.ξ s (inflMap C.K (P.hS s) g))).val,
      (1 + tA s) ^ i) ⊗ₜ[ℤ] (inflMap C.K (P.hS s) g • stageTors P hFull s (projLev s y))), ?_⟩
  rw [stageCoef_apply, stageCoef_apply, smul_famMk, projLev_smul, stageTors_infl P hFull s hSs,
    mul_one, ← famMk_sub, ← TensorProduct.sub_tmul, alphaF_sub_one P s hh, smul_famM,
    stageEquiv_t, ← famMk_smul, TensorProduct.smul_tmul']
  rfl

/-- **Where the stage character is trivial, the coefficient map is equivariant.** PROVED. -/
theorem stageCoef_smul_of_alpha (hSs : S ⊆ P.S s) (g : GKS C.K (P.S s))
    (hα : ((P.alphaF s s (inflMap C.K (P.hS s) g) : (Acoef s)ˣ) : Acoef s) = 1)
    (y : TateS C.K S ((Ecurve ℓ).baseChange C.K)) :
    g • stageCoef P hFull s y = stageCoef P hFull s (inflMap C.K hSs g • y) := by
  rw [stageCoef_apply, stageCoef_apply, smul_famMk, projLev_smul, stageTors_infl P hFull s hSs, hα,
    mul_one]

omit [(Ecurve ℓ).IsElliptic] in
/-- **At `h_x = 1` the stage character is trivial on the decomposition groups above `2N`**
(`χ_h = 1`, and the moving part is trivial there: `PsiTrivialAt2N`). PROVED. -/
theorem alphaF_locMap_Pk (hh : Fam.h x = 1) {v : HeightOneSpectrum (𝓞 C.K)} (hv : v ∈ P.Pk)
    (σ : Gloc C.K v) :
    ((P.alphaF s s (inflMap C.K (P.hS s) (locMap C.K (P.S s) v σ)) : (Acoef s)ˣ) : Acoef s) = 1 := by
  rw [locMap_compat]
  change ((charMul ((intUnitsTo (Acoef s)).comp (quadChar (P.sh s) (P.hs s) (P.hs0 s)))
    ((P.ψf s s).comp (P.ξ s)) (locMap C.K (P.S₀ s) v σ) : (Acoef s)ˣ) : Acoef s) = 1
  rw [charMul_apply, MonoidHom.comp_apply, MonoidHom.comp_apply, quadChar_eq_one_of_h P s hh,
    map_one, one_mul, P.hΨ s s v hv σ, Units.val_one]

/-- **The coefficient map at a place `v`**, with `G_{K_v}` acting through the localizations
`G_{K_v} → G_{K,S}` and `G_{K_v} → G_{K,S s}` (the same map as `stageCoef`). Definition. -/
def stageCoefLoc (v : HeightOneSpectrum (𝓞 C.K)) :
    ResMod (locMap C.K S v) (TateS C.K S ((Ecurve ℓ).baseChange C.K)) →ₛₗ[algebraMap ℤ_[2] (StageRing s)]
      ResMod (locMap C.K (P.S s) v) (famM P s s) :=
  stageCoef P hFull s

theorem stageCoefLoc_apply (v : HeightOneSpectrum (𝓞 C.K))
    (y : ResMod (locMap C.K S v) (TateS C.K S ((Ecurve ℓ).baseChange C.K))) :
    stageCoefLoc P hFull s v y = stageCoef P hFull s y :=
  rfl

theorem continuous_stageCoefLoc (v : HeightOneSpectrum (𝓞 C.K)) :
    Continuous (stageCoefLoc P hFull s v) :=
  continuous_stageCoef P hFull s

/-- **The local action defect lies in `t • M_s`** (at `h_x = 1`). PROVED. -/
theorem stageCoefLoc_defect (hh : Fam.h x = 1) (hSs : S ⊆ P.S s) (v : HeightOneSpectrum (𝓞 C.K))
    (σ : Gloc C.K v) (y : ResMod (locMap C.K S v) (TateS C.K S ((Ecurve ℓ).baseChange C.K))) :
    ∃ z : ResMod (locMap C.K (P.S s) v) (famM P s s),
      σ • stageCoefLoc P hFull s v y - stageCoefLoc P hFull s v (σ • y) =
        stageMk s PowerSeries.X • z := by
  obtain ⟨z, hz⟩ := stageCoef_defect P hFull s hh hSs (locMap C.K (P.S s) v σ) y
  refine ⟨z, ?_⟩
  change locMap C.K (P.S s) v σ • stageCoef P hFull s y -
    stageCoef P hFull s (locMap C.K S v σ • (show TateS C.K S ((Ecurve ℓ).baseChange C.K) from y)) = _
  rw [← locMap_compat C.K hSs v σ]
  exact hz

/-- **Above `2N` the local coefficient map is equivariant** (at `h_x = 1`). PROVED. -/
theorem stageCoefLoc_smul_Pk (hh : Fam.h x = 1) (hSs : S ⊆ P.S s) {v : HeightOneSpectrum (𝓞 C.K)}
    (hv : v ∈ P.Pk) (σ : Gloc C.K v)
    (y : ResMod (locMap C.K S v) (TateS C.K S ((Ecurve ℓ).baseChange C.K))) :
    σ • stageCoefLoc P hFull s v y = stageCoefLoc P hFull s v (σ • y) := by
  change locMap C.K (P.S s) v σ • stageCoef P hFull s y =
    stageCoef P hFull s (locMap C.K S v σ • (show TateS C.K S ((Ecurve ℓ).baseChange C.K) from y))
  rw [← locMap_compat C.K hSs v σ]
  exact stageCoef_smul_of_alpha P hFull s hSs _ (alphaF_locMap_Pk P s hh hv σ) y

end Stage

end ZInQ.Contrib.OneProof.Ms7Mx.E4
