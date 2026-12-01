import ZInQKernel.Contrib.OneProof.Ms2Heegner.FibreTorsion
import ZInQKernel.Contrib.OneProof.MsHeegnerStages.FibreStage

/-!
# Global cohomology in degree one of the fibre `t = 0`, the class map and the Kummer map

Manuscript `diophantine_zq.tex`, display (4.5) "in the fibre `t = 0`" (tex 3895–3925, 3912–3916):
the class of `z_s(0)` and of `j_s(b₁)` live in `H¹(G_{K,S}, E[2^s])`, the class map is that of
the global complex of the fibre, and `δ` is the Kummer map `E(K) → H¹(G_{K,S}, E[2^s])`.

**The canonical `H¹`.** For a group `G` acting on an abelian group `Pt` and `n`, `KumH1 G Pt n` is
the group of functions `G → Pt` modulo the coboundaries `g ↦ g m − m` of the `n`-torsion points
`m`. For `Pt = E(K_S)` and `n = 2^s` (with the `2^s`-torsion of `E(K_S)` the coefficient
torsion, `TorsionFromSupport`) it contains `H¹(G_{K,S}, E[2^s]) = Z¹/B¹` (continuous cocycles
modulo coboundaries) as the subgroup of classes of `E[2^s]`-valued continuous cocycles: two such
cocycles have the same image iff they differ by `d m`, `m ∈ E[2^s]`. Equalities of classes
proved here are therefore equalities in `H¹(G_{K,S}, E[2^s])`.

* `cobHom`, `kumB`, `KumH1`, `kumCls` (definitions), `kumCls_torsion`, `kumCls_eq_of` (PROVED);
* **`kummerMap`** (definition): `δ(P) = [g ↦ g Q − Q]` for a division point `2^s Q = P`
  (`kummerMap_eq`: any division point gives the same class; additive, PROVED);
* **`fibCochain1 P s`** (definition): the comparison of the fibre global complex
  `ℤ₂/2^s ⊗_{A_s} C¹(G_{K,S}, M_s)` with `E(K_S)`-valued `1`-cochains, `b ⊗ c ↦ (g ↦ b · fib(c g))`
  (`fibCochain1_tmul`), compatible with `d⁰` where the character reduces to `1`
  (`fibCochain1_d_const0`);
* `fibCls P s` (definition): **the class map** `cls = [·] ∘ fibCochain1`;
* `alphaF_reduces` (PROVED): for `h_x = 1` the character `χ_{h_x}(1 + t)^ξ` reduces to `1` at
  `t = 0`;
* `FibreCochainInjective`, `TorsionFromSupport`, `FibreCochainComparison` (definitions of `Prop`s:
  the comparison in degrees `0, 1`, PROVED in `FibreComparison.lean` and `FibreClass.lean`);
  **`fibCls_exact`** (PROVED from them): a cocycle of the fibre complex with zero class is a
  coboundary.

Kinds: definitions and PROVED.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace ZInQ.Contrib.OneProof.Ms2Heegner

open TensorProduct
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Contrib.CloudB3E2.NormCochain
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Manuscript.RC.BaseZeroLimit (twoAdicStage)
open NumberField IsDedekindDomain
open scoped PowerSeries.WithPiTopology

attribute [local instance] ptSAction

/-! ### Cochains modulo torsion coboundaries; the Kummer map -/

section Kummer

variable (G Pt : Type) [Group G] [AddCommGroup Pt] [DistribMulAction G Pt] (n : ℕ)

/-- The coboundary `m ↦ (g ↦ g m − m)`. Kind: definition. -/
def cobHom : Pt →+ (G → Pt) where
  toFun m g := g • m - m
  map_zero' := by funext g; simp
  map_add' m m' := by funext g; simp only [smul_add, Pi.add_apply]; abel

theorem cobHom_apply (m : Pt) (g : G) : cobHom G Pt m g = g • m - m := rfl

/-- **The coboundaries of the `n`-torsion points.** Kind: definition. -/
def kumB : AddSubgroup (G → Pt) :=
  (AddSubgroup.torsionBy Pt (n : ℤ)).map (cobHom G Pt)

/-- **`1`-cochains modulo torsion coboundaries** (containing `H¹(G, Pt[n])`). Kind: definition. -/
abbrev KumH1 : Type := (G → Pt) ⧸ kumB G Pt n

/-- **The class of `g ↦ g Q − Q`** (a Kummer cocycle when `n Q` is fixed). Kind: definition. -/
def kumCls : Pt →+ KumH1 G Pt n := (QuotientAddGroup.mk' (kumB G Pt n)).comp (cobHom G Pt)

theorem kumCls_torsion {t : Pt} (ht : (n : ℤ) • t = 0) : kumCls G Pt n t = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2 ⟨t, ht, rfl⟩

/-- **The class depends only on `n Q`**. Kind: PROVED. -/
theorem kumCls_eq_of {Q Q' : Pt} (h : (n : ℤ) • Q = (n : ℤ) • Q') :
    kumCls G Pt n Q = kumCls G Pt n Q' := by
  rw [← sub_eq_zero, ← map_sub]
  exact kumCls_torsion G Pt n (by rw [smul_sub, h, sub_self])

variable {G Pt n} {Gp : Type} [AddCommGroup Gp] (incl : Gp →+ Pt)
  (hdiv : ∀ P : Gp, ∃ Q : Pt, (n : ℤ) • Q = incl P)

/-- **The Kummer map** `δ : Gp → KumH1`, `δ(P) = [g ↦ g Q − Q]` for `n Q = incl P`.
Kind: definition. -/
def kummerMap : Gp →+ KumH1 G Pt n where
  toFun P := kumCls G Pt n (Classical.choose (hdiv P))
  map_zero' := by
    rw [kumCls_eq_of G Pt n (Q' := 0) (by rw [Classical.choose_spec (hdiv 0), map_zero, smul_zero]),
      map_zero]
  map_add' P P' := by
    rw [← map_add]
    apply kumCls_eq_of
    rw [Classical.choose_spec (hdiv (P + P')), smul_add, Classical.choose_spec (hdiv P),
      Classical.choose_spec (hdiv P'), map_add]

/-- **Any division point computes the Kummer class**. Kind: PROVED. -/
theorem kummerMap_eq (P : Gp) (Q : Pt) (hQ : (n : ℤ) • Q = incl P) :
    kummerMap incl hdiv P = kumCls G Pt n Q :=
  kumCls_eq_of G Pt n (by rw [Classical.choose_spec (hdiv P), hQ])

end Kummer

/-! ### The fibre of the package's global complex -/

section Package

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.PairedFunctional
  ZInQ.Contrib.OneProof.MsHeegnerStages

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ) [∀ s, DecidableEq (Places C.K (P.S₀ s))]

/-- **The fibre `t = 0` of the coefficient module, read in `E(K_S)`**:
`M_s → E[2^s] ⊂ E(K_{S₀}) ⊂ E(K_S)`. Kind: definition. -/
def fibPt (s : ℕ) [NeZero s] : famM P s s →+ PtS C.K (P.S s) ((Ecurve ℓ).baseChange C.K) :=
  (torsInclS (P.hS s) ((Ecurve ℓ).baseChange C.K) s).toAddMonoidHom.comp
    (fibT ((Ecurve ℓ).baseChange C.K) s (P.alphaF s s))

theorem fibPt_kill (s : ℕ) [NeZero s] (m : famM P s s) : (2 ^ s : ℕ) • fibPt P s m = 0 := by
  change (2 ^ s : ℕ) • torsInclS (P.hS s) _ s (fibT _ s (P.alphaF s s) m) = 0
  rw [← map_nsmul, tors_kill, map_zero]

theorem fibPt_smul (s : ℕ) [NeZero s] (a : StageRing s) (m : famM P s s) :
    fibPt P s (a • m) = (c0 s (ZInQ.Manuscript.RC.Limits.stageEquiv s a)).val • fibPt P s m := by
  change (torsInclS (P.hS s) ((Ecurve ℓ).baseChange C.K) s) (fibT _ s (P.alphaF s s)
    (ZInQ.Manuscript.RC.Limits.stageEquiv s a • (show Mcoef C.K (P.S₀ s) _ s (P.alphaF s s)
      from m))) = _
  rw [fibT_smul, map_nsmul]
  rfl

/-- The function `(b, c, g) ↦ b · fib(c g)`. Kind: definition. -/
def fibFun (s : ℕ) [NeZero s] (b : Rz s) (c : (stageSelData P s).G.X 1) (g : GKS C.K (P.S s)) :
    PtS C.K (P.S s) ((Ecurve ℓ).baseChange C.K) :=
  (nu s b).val • fibPt P s (gval (show (globalCx (StageRing s) (GKS C.K (P.S s))
    (famM P s s)).X 1 from c) (fun _ => g))

theorem fibFun_add_left (s : ℕ) [NeZero s] (b b' : Rz s) (c : (stageSelData P s).G.X 1)
    (g : GKS C.K (P.S s)) : fibFun P s (b + b') c g = fibFun P s b c g + fibFun P s b' c g := by
  unfold fibFun
  rw [map_add]
  exact (vsmul s _ (fibPt_kill P s _)).map_add _ _

theorem fibFun_add_right (s : ℕ) [NeZero s] (b : Rz s) (c c' : (stageSelData P s).G.X 1)
    (g : GKS C.K (P.S s)) : fibFun P s b (c + c') g = fibFun P s b c g + fibFun P s b c' g := by
  unfold fibFun
  rw [show (show (globalCx (StageRing s) (GKS C.K (P.S s)) (famM P s s)).X 1 from c + c') =
    (show (globalCx (StageRing s) (GKS C.K (P.S s)) (famM P s s)).X 1 from c) +
    (show (globalCx (StageRing s) (GKS C.K (P.S s)) (famM P s s)).X 1 from c') from rfl,
    gval_add, Pi.add_apply, map_add, nsmul_add]

/-- **The comparison of the fibre global complex with `E(K_S)`-valued `1`-cochains**
(tex 3912–3916): `ℤ₂/2^s ⊗_{A_s} C¹(G_{K,S}, M_s) → (G_{K,S} → E(K_S))`,
`b ⊗ c ↦ (g ↦ b · fib(c(g)))`. Kind: definition. -/
def fibCochain1 (s : ℕ) [NeZero s] :
    (stageFibreData P s).G.X 1 →+ (GKS C.K (P.S s) → PtS C.K (P.S s) ((Ecurve ℓ).baseChange C.K)) :=
  letI := (fib0 s).toAlgebra
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun b => AddMonoidHom.mk' (fun c g => fibFun P s b c g)
      (fun c c' => funext fun g => fibFun_add_right P s b c c' g))
      (fun b b' => AddMonoidHom.ext fun c => funext fun g => fibFun_add_left P s b b' c g))
    (fun r b c => by
      funext g
      change fibFun P s (r • b) c g = fibFun P s b (r • c) g
      unfold fibFun
      rw [show (show (globalCx (StageRing s) (GKS C.K (P.S s)) (famM P s s)).X 1 from r • c) =
        r • (show (globalCx (StageRing s) (GKS C.K (P.S s)) (famM P s s)).X 1 from c) from rfl,
        gval_smul, Pi.smul_apply, fibPt_smul, Algebra.smul_def, RingHom.algebraMap_toAlgebra,
        map_mul, nu_fib0, val_mul_nsmul s (fibPt_kill P s _), smul_comm])

theorem fibCochain1_tmul (s : ℕ) [NeZero s] (b : Rz s)
    (c : (globalCx (StageRing s) (GKS C.K (P.S s)) (famM P s s)).X 1) (g : GKS C.K (P.S s)) :
    letI := (fib0 s).toAlgebra
    fibCochain1 P s (b ⊗ₜ[StageRing s] c) g = (nu s b).val • fibPt P s (gval c (fun _ => g)) := by
  letI := (fib0 s).toAlgebra
  unfold fibCochain1
  erw [TensorProduct.liftAddHom_tmul]
  rfl

/-- **The class map of the fibre**: `cls = [·] ∘ fibCochain1` into
`KumH1 G_{K,S} E(K_S) 2^s ⊇ H¹(G_{K,S}, E[2^s])` (tex 3912–3916). Kind: definition. -/
def fibCls (s : ℕ) [NeZero s] :
    (stageFibreData P s).G.X 1 →+
      KumH1 (GKS C.K (P.S s)) (PtS C.K (P.S s) ((Ecurve ℓ).baseChange C.K)) (2 ^ s) :=
  (QuotientAddGroup.mk' _).comp (fibCochain1 P s)

/-! ### The character at `t = 0` -/

/-- `c0 (1 + t) = 1`. Kind: PROVED. -/
theorem c0_onePlusT (s : ℕ) [NeZero s] : c0 s (onePlusT s : Acoef s) = 1 := by
  change c0 s (1 + Ideal.Quotient.mk _ Polynomial.X) = 1
  rw [map_add, map_one, c0_mk, Polynomial.constantCoeff_apply, Polynomial.coeff_X_zero, add_zero]

/-- **`√h = ±1` is fixed when `h = 1`**: the quadratic character is trivial. Kind: PROVED. -/
theorem quadChar_eq_one {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
    (u : KS K S) (hsq : u ^ 2 = algebraMap K (KS K S) ((1 : ℤ) : K)) (hsq0 : u ≠ 0)
    (g : GKS K S) : quadChar u hsq hsq0 g = 1 := by
  have h1 : u * u = 1 := by rw [← sq, hsq, Int.cast_one, map_one]
  have hfix : galS K S g u = u := by
    rcases mul_self_eq_one_iff.1 h1 with h | h
    · rw [h, map_one]
    · rw [h, map_neg, map_one]
  unfold quadChar
  simp [hfix]

/-- **For `h_x = 1` the character `χ_{h_x}(1 + t)^{ξ_s}` reduces to `1` at `t = 0`**
(tex 2726, 2781–2783, 3912–3916). Kind: PROVED. -/
theorem alphaF_reduces (hh : Fam.h x = 1) (s : ℕ) [NeZero s] (g : GKS C.K (P.S₀ s)) :
    c0 s (P.alphaF s s g : Acoef s) = 1 := by
  have hq : quadChar (P.sh s) (P.hs s) (P.hs0 s) g = 1 :=
    quadChar_eq_one (P.sh s) (by rw [P.hs s, hh]) (P.hs0 s) g
  change c0 s (((intUnitsTo (Acoef s)) (quadChar (P.sh s) (P.hs s) (P.hs0 s) g) *
    P.ψf s s (P.ξ s g) : (Acoef s)ˣ) : Acoef s) = 1
  rw [hq, map_one, one_mul, P.hψf s]
  change c0 s (((onePlusT s) ^ (Multiplicative.toAdd (P.ξ s g)).val : (Acoef s)ˣ) : Acoef s) = 1
  rw [Units.val_pow_eq_pow_val, map_pow, c0_onePlusT, one_pow]

/-- **The comparison commutes with `d⁰`** where the character reduces (tex 3912–3916):
the fibre of `d(const m)` is the coboundary of the fibre of `m`. Kind: PROVED. -/
theorem fibCochain1_d_const0 (hh : Fam.h x = 1) (s : ℕ) [NeZero s] (m : famM P s s) :
    letI := (fib0 s).toAlgebra
    fibCochain1 P s ((stageFibreData P s).G.d 0 1 rfl ((1 : ℤ_[2] ⧸ twoAdicStage s) ⊗ₜ[StageRing s]
      (const0 m : (globalCx (StageRing s) (GKS C.K (P.S s)) (famM P s s)).X 0))) =
      cobHom (GKS C.K (P.S s)) (PtS C.K (P.S s) ((Ecurve ℓ).baseChange C.K)) (fibPt P s m) := by
  letI := (fib0 s).toAlgebra
  funext g
  change fibCochain1 P s (((globalCx (StageRing s) (GKS C.K (P.S s)) (famM P s s)).d 0 1
    rfl).baseChange (ℤ_[2] ⧸ twoAdicStage s) ((1 : ℤ_[2] ⧸ twoAdicStage s) ⊗ₜ[StageRing s]
      (const0 m : (globalCx (StageRing s) (GKS C.K (P.S s)) (famM P s s)).X 0))) g = _
  rw [LinearMap.baseChange_tmul]
  erw [fibCochain1_tmul]
  rw [map_one, val_one_nsmul, gval_d_const0,
    map_sub, cobHom_apply]
  congr 1
  change (torsInclS (P.hS s) ((Ecurve ℓ).baseChange C.K) s) (fibT _ s (P.alphaF s s)
    (inflMap C.K (P.hS s) g • (show Mcoef C.K (P.S₀ s) _ s (P.alphaF s s) from m))) = _
  rw [fibT_galois _ s _ _ (alphaF_reduces P hh s _)]
  exact ptMap_smul (P.hS s) _ g
    (torsIncl C.K (P.S₀ s) _ s (fibT _ s (P.alphaF s s) m))

/-! ### The comparison in degrees `0, 1` and the exactness of the class map -/

/-- **The degree-one comparison is injective** (statement): the comparison
`ℤ₂/2^s ⊗_{A_s} C¹(G_{K,S}, M_s) → C¹(G_{K,S}, E[2^s])` is injective (`ℤ₂/2^s ⊗_{A_s} M_s =
M_s/tM_s = E[2^s]`, `A_s/(t) = ℤ/2^s`, tex 2725, 3912–3916). PROVED as `fibreCochainInjective`
(`FibreComparison.lean`). Kind: definition of a `Prop` (not assumed anywhere). -/
def FibreCochainInjective (s : ℕ) [NeZero s] : Prop :=
  ∀ c : (stageFibreData P s).G.X 1, fibCochain1 P s c = 0 → c = 0

/-- **The torsion of `E(K_S)` is the coefficient torsion** (statement): every `2^s`-torsion
point of `E(K_S)` is a point of `E(K_{S₀})[2^s]` (tex 2836–2838). PROVED from the inputs of a
positive stage as `torsionFromSupport_of_inputs` (`FibreClass.lean`). Kind: definition of a `Prop`
(not assumed anywhere). -/
def TorsionFromSupport (s : ℕ) : Prop :=
  ∀ m : PtS C.K (P.S s) ((Ecurve ℓ).baseChange C.K), ((2 ^ s : ℕ) : ℤ) • m = 0 →
    ∃ t : TorsT (P.S₀ s) ((Ecurve ℓ).baseChange C.K) s,
      torsInclS (P.hS s) ((Ecurve ℓ).baseChange C.K) s t = m

/-- **The fibre cochain comparison** in degrees `0, 1` (the two statements above; PROVED at a
positive stage as `fibreCochainComparison_of_inputs`). Kind: definition of a `Prop`. -/
def FibreCochainComparison (s : ℕ) [NeZero s] : Prop :=
  FibreCochainInjective P s ∧ TorsionFromSupport P s

/-- **`hexact` for the canonical class map** (tex 3917–3918: "the equality in global cohomology
lifts"): from the comparison, a cocycle of the fibre global complex with zero class is a
coboundary. Kind: PROVED (from the comparison). -/
theorem fibCls_exact (hh : Fam.h x = 1) (s : ℕ) [NeZero s] (hC : FibreCochainComparison P s)
    (c : (stageFibreData P s).G.X 1) (_hc : (stageFibreData P s).G.d 1 2 rfl c = 0)
    (h0 : fibCls P s c = 0) :
    ∃ g : (stageFibreData P s).G.X 0, (stageFibreData P s).G.d 0 1 rfl g = c := by
  letI := (fib0 s).toAlgebra
  obtain ⟨m, hm, hmc⟩ := (QuotientAddGroup.eq_zero_iff _).1 h0
  obtain ⟨t, rfl⟩ := hC.2 m hm
  set y : famM P s s := (CoefMod.equiv (Acoef s) (P.alphaF s s) _ ((1 : Acoef s) ⊗ₜ t) :
    Mcoef C.K (P.S₀ s) _ s (P.alphaF s s))
  have hy : fibPt P s y = torsInclS (P.hS s) ((Ecurve ℓ).baseChange C.K) s t := by
    change torsInclS (P.hS s) _ s (fibT _ s (P.alphaF s s) (CoefMod.equiv (Acoef s)
      (P.alphaF s s) _ ((1 : Acoef s) ⊗ₜ t))) = _
    rw [fibT_tmul, map_one, val_one_nsmul]
  refine ⟨(1 : ℤ_[2] ⧸ twoAdicStage s) ⊗ₜ[StageRing s]
    (const0 y : (globalCx (StageRing s) (GKS C.K (P.S s)) (famM P s s)).X 0), ?_⟩
  have hd := fibCochain1_d_const0 P hh s y
  rw [hy] at hd
  have key : fibCochain1 P s (c - (stageFibreData P s).G.d 0 1 rfl
      ((1 : ℤ_[2] ⧸ twoAdicStage s) ⊗ₜ[StageRing s]
        (const0 y : (globalCx (StageRing s) (GKS C.K (P.S s)) (famM P s s)).X 0))) = 0 := by
    rw [map_sub, hd]
    exact sub_eq_zero.2 hmc.symm
  exact (sub_eq_zero.1 (hC.1 _ key)).symm

end Package

end ZInQ.Contrib.OneProof.Ms2Heegner
