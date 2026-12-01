import ZInQKernel.Contrib.OneProof.Ms7Mx.E6.RouteB.Global
import ZInQKernel.Contrib.OneProof.Ms7Mx.E6.RouteB.Cls
import ZInQKernel.Contrib.OneProof.Ms7Mx.E6.RouteB.Pairing
import ZInQKernel.Contrib.OneProof.Ms7E6.Stage.MovingInertia
import ZInQKernel.Contrib.CloudB3RC53.SelmerDuality.SelfInjective
import ZInQKernel.Contrib.OneProof.RC.Wiring.StageSupportConvention

/-!
# Route B, step 4: global solvability from the Poitou–Tate tail

At a positive stage `s = s' + 1`, with `M = M_s` the stage module, `N = M(α⁻¹)` the module with the
inverse character, `T = (ℤ/2^s)(1)` and `β` the Weil pairing followed by the Frobenius form of
`A_s` (`Pairing.lean`), the Poitou–Tate row gives local maps `lam_v` and the exactness of
`H²(G_S, M) → ⊕_v H²(G_v, M) → H⁰(G_S, N)^∨`. The moving-prime inertia element acts on `N` by
`(1 + t)⁻¹` (it is trivial on `E[2^s]` and `α` takes the value `1 + t` on it), so `t` kills
`H⁰(G_S, N)`; with the `A_s`-balance of `lam_v`, every family `t·[l_v]` lies in the kernel of the
second map, hence comes from a global class.

* `acoefTr` (definition), `acoefTr_nondeg` (PROVED): the Frobenius form of `A_i`;
* `stNM` (definition): the module `N`, with its stage-ring structure;
* **`stNM_t_smul_of_fixed`** (PROVED): `t` kills the `G_S`-invariants of `N`;
* **`globalSolveAt_of_pt`** (PROVED): `PoitouTateH2Tail → GlobalSolveAt P s'`, in the setting of
  the stage complex, from the inertia rows `NOSInertiaTwoPower`, `SqrtInertiaFixed` and
  `MovingPrimeOffH`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E6

open NumberField IsDedekindDomain Polynomial TensorProduct
open ZInQ.Manuscript.MsEq35 ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.FibreDuality
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef tA)
open ZInQ.Manuscript.RC.Limits (stageEquiv)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53.Duality (baseChangeAct)
open ZInQ.Contrib.OneProof.Ms3Eq35 (tS)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open scoped PowerSeries.WithPiTopology Classical

section Frob

/-- The power basis `1, t, …, t^{i−1}` of `A_i = (ℤ/2^i)[t]/(t^i)`. -/
def acoefPB (i : ℕ) (hi : 0 < i) : PowerBasis (ZMod (2 ^ i)) (Acoef i) :=
  haveI : Fact (1 < 2 ^ i) := ⟨Nat.one_lt_two_pow hi.ne'⟩
  AdjoinRoot.powerBasis' (monic_X_pow i)

theorem acoefPB_dim (i : ℕ) (hi : 0 < i) : (acoefPB i hi).dim = i := by
  have : Fact (1 < 2 ^ i) := ⟨Nat.one_lt_two_pow hi.ne'⟩
  change (X ^ i : (ZMod (2 ^ i))[X]).natDegree = i
  exact natDegree_X_pow i

/-- **The Frobenius form of `A_i`**: the coefficient of `t^{i−1}`. -/
def acoefTr (i : ℕ) (hi : 0 < i) : Acoef i →ₗ[ZMod (2 ^ i)] ZMod (2 ^ i) :=
  ZInQ.Contrib.CloudB3RC53.SelmerDuality.topCoord (acoefPB i hi)
    (by rw [acoefPB_dim i hi]; exact hi)

/-- The Frobenius form is nondegenerate. Kind: PROVED. -/
theorem acoefTr_nondeg (i : ℕ) (hi : 0 < i) (a : Acoef i)
    (h : ∀ b, acoefTr i hi (a * b) = 0) : a = 0 :=
  ZInQ.Contrib.CloudB3RC53.SelmerDuality.topCoord_nondegenerate (acoefPB i hi) _ (by
    rw [acoefPB_dim i hi]
    change (AdjoinRoot.root (X ^ i : (ZMod (2 ^ i))[X])) ^ i = 0
    rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]) a (fun b => by
      change ZMod.toRatAddCircle _ (acoefTr i hi (a * b)) = 0
      rw [h b, map_zero])

end Frob

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {h k : ℤ} (P : RIPresentation ℓ h k)

/-- `μ_{2^s} ⊆ K_{S₀ s}`. Kind: PROVED. -/
theorem stHμ (s : ℕ) : HasRootsOfUnity P.K (P.S₀ s) (2 ^ s) :=
  hasRootsOfUnity_of_fullTorsion P.K (P.S₀ s) ((Ecurve ℓ).baseChange P.K) (2 ^ s)
    (HasFullTwoTorsion.full s)

/-- The stage-ring structure of `M(α⁻¹)` (a local instance of this file). -/
abbrev stNMcoefModule (s : ℕ) : Module (StageRing s)
    (Mcoef P.K (P.S₀ s) ((Ecurve ℓ).baseChange P.K) s (charInv (P.alphaF s s))) :=
  stageCompModule s (charInv (P.alphaF s s)) _

attribute [local instance] stNMcoefModule

omit [(Ecurve ℓ).IsElliptic] in
/-- The Galois action commutes with the stage ring on `M(α⁻¹)`. Kind: PROVED. -/
theorem stNMcoef_smulComm (s : ℕ) : SMulCommClass (GKS P.K (P.S₀ s)) (StageRing s)
    (Mcoef P.K (P.S₀ s) ((Ecurve ℓ).baseChange P.K) s (charInv (P.alphaF s s))) :=
  stageComp_smulCommClass s (charInv (P.alphaF s s)) _

attribute [local instance] stNMcoef_smulComm

/-- **The module `N = M(α⁻¹)`**: `E[2^s] ⊗ A_s` with the inverse character, in the same form
as `riM P s s` (lane E2's `MinS` over `G_{K,S₀ s}`). -/
abbrev stNM (s : ℕ) : Type :=
  MinS (subset_refl (P.S₀ s)) ((Ecurve ℓ).baseChange P.K) s (charInv (P.alphaF s s))

omit [(Ecurve ℓ).IsElliptic] in
/-- On `(A ⊗ T)(α⁻¹)`: if `g` is trivial on `T` and `α(g)` acts on `A ⊗ T` as `c`, then a fixed
vector of `g` is fixed by `c`. Kind: PROVED. -/
theorem fixed_charInv {G A T : Type} [Group G] [CommRing A] [AddCommGroup T]
    [DistribMulAction G T] (α : G →* Aˣ) (g : G) (c : A)
    (hbc : ∀ x : A ⊗[ℤ] T, baseChangeAct A T g x = x)
    (hα : ∀ x : A ⊗[ℤ] T, ((α g : Aˣ) : A) • x = c • x) (y : CoefMod A (charInv α) T)
    (hy : g • y = y) : c • (show A ⊗[ℤ] T from y) = (show A ⊗[ℤ] T from y) := by
  have h1 : (((α g)⁻¹ : Aˣ) : A) • (show A ⊗[ℤ] T from y) = (show A ⊗[ℤ] T from y) := by
    have e : (((charInv α) g : Aˣ) : A) • (show A ⊗[ℤ] T from y) = (show A ⊗[ℤ] T from y) :=
      (congrArg (fun z => (((charInv α) g : Aˣ) : A) • z) (hbc y)).symm.trans hy
    rw [charInv_apply] at e
    exact e
  rw [← hα]
  calc ((α g : Aˣ) : A) • (show A ⊗[ℤ] T from y)
      = ((α g : Aˣ) : A) • ((((α g)⁻¹ : Aˣ) : A) • (show A ⊗[ℤ] T from y)) := by rw [h1]
    _ = (show A ⊗[ℤ] T from y) := by
      rw [smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]

/-- **`t` kills the `G_S`-invariants of `N`**: the moving-prime inertia element acts on `M_s` as
`1 + t` and trivially on `E[2^s]`, hence on `N` as `(1 + t)⁻¹`. Kind: PROVED. -/
theorem stNM_t_smul_of_fixed (hN : ZInQ.Contrib.OneProof.Ms7E6.NOSInertiaTwoPower ℓ)
    (hQ : ZInQ.Contrib.OneProof.Ms7E6.SqrtInertiaFixed) (s : ℕ)
    (hr : ZInQ.Contrib.OneProof.Ms7E6.MovingPrimeOffH P s) :
    ∃ γ : GKS P.K (P.S₀ s), ∀ y : stNM P s, γ • y = y → tS s • y = 0 := by
  obtain ⟨σ, hσI, hσ⟩ := P.Ψ.inertia_onto s 1
  have hT := hN P.K (P.S₀ s) (P.Ψ.r s) (P.Ψ.r_prime s) (P.Ψ.r_not_twoN s) _
    (P.Ψ.placeR_over s) σ hσI s
  have hq := hQ P.K (P.S₀ s) (P.sh s) h (P.hs s) (P.Ψ.r s) (P.Ψ.r_prime s)
    (ZInQ.Contrib.OneProof.Ms7E6.not_dvd_two_mul_h P s hr) _ (P.Ψ.placeR_over s) σ hσI
  have hM := ZInQ.Contrib.OneProof.Ms7E6.riM_smul_of_inertia P s σ hT hq hσ
  refine ⟨locMap P.K (P.S₀ s) (P.Ψ.placeR s) σ, fun y hy => ?_⟩
  set γ := locMap P.K (P.S₀ s) (P.Ψ.placeR s) σ with hγ
  have hinf : inflMap P.K (subset_refl (P.S₀ s)) γ = γ :=
    ZInQ.Manuscript.RC.Wiring.StageSupport.inflMap_refl_apply (P.S₀ s) γ
  have hbc : ∀ x : (Acoef s) ⊗[ℤ] TorsS P.K (P.S₀ s) ((Ecurve ℓ).baseChange P.K)
      ((2 ^ s : ℕ) : ℤ), baseChangeAct (Acoef s) _ γ x = x :=
    ZInQ.Contrib.OneProof.Ms7E6.baseChangeAct_eq_self _ _ _ hT
  have hα : ∀ x : (Acoef s) ⊗[ℤ] TorsS P.K (P.S₀ s) ((Ecurve ℓ).baseChange P.K)
      ((2 ^ s : ℕ) : ℤ), ((P.alphaF s s γ : (Acoef s)ˣ) : Acoef s) • x =
        stageEquiv s (1 + tS s) • x := fun x => by
    have e0 : γ • (show Mcoef P.K (P.S₀ s) ((Ecurve ℓ).baseChange P.K) s (P.alphaF s s) from x) =
        (1 + tS s) • (show riM P s s from x) :=
      (congrArg (fun g => g • (show Mcoef P.K (P.S₀ s) ((Ecurve ℓ).baseChange P.K) s
        (P.alphaF s s) from x)) hinf).symm.trans (hM x)
    have e1 := (CoefMod.act_apply (Acoef s) (P.alphaF s s) _ γ x).symm.trans
      ((CoefMod.smul_def (Acoef s) (P.alphaF s s) _ γ x).symm.trans e0)
    rw [hbc] at e1
    exact e1
  have hy' : γ • (show Mcoef P.K (P.S₀ s) ((Ecurve ℓ).baseChange P.K) s
      (charInv (P.alphaF s s)) from y) = (show Mcoef P.K (P.S₀ s) ((Ecurve ℓ).baseChange P.K) s
      (charInv (P.alphaF s s)) from y) :=
    (congrArg (fun g => g • (show Mcoef P.K (P.S₀ s) ((Ecurve ℓ).baseChange P.K) s
      (charInv (P.alphaF s s)) from y)) hinf).symm.trans hy
  have h1 : (1 + tS s) • y = y := fixed_charInv (P.alphaF s s) _ _ hbc hα _ hy'
  rw [add_smul, one_smul] at h1
  exact add_eq_left.mp h1

/-- **`t` kills `H⁰(G_S, N)`**. Kind: PROVED. -/
theorem stNM_H0_killed (hN : ZInQ.Contrib.OneProof.Ms7E6.NOSInertiaTwoPower ℓ)
    (hQ : ZInQ.Contrib.OneProof.Ms7E6.SqrtInertiaFixed) (s : ℕ)
    (hr : ZInQ.Contrib.OneProof.Ms7E6.MovingPrimeOffH P s)
    (y : contH (StageRing s) (GKS P.K (P.S₀ s)) (stNM P s) 0) : tS s • y = 0 := by
  obtain ⟨γ, hγ⟩ := stNM_t_smul_of_fixed P hN hQ s hr
  obtain ⟨x, hx, rfl⟩ :=
    gcls_surjective (globalCx (StageRing s) (GKS P.K (P.S₀ s)) (stNM P s)) 0 y
  have hx' : ((contCochains (StageRing s) (GKS P.K (P.S₀ s)) (stNM P s)).d 0 1).hom x = 0 := hx
  have hfix : γ • contFun x Fin.elim0 = contFun x Fin.elim0 := by
    have e := contCochains_d_apply 0 x (fun _ => γ)
    have e0 : contFun (((contCochains (StageRing s) (GKS P.K (P.S₀ s)) (stNM P s)).d 0 1).hom x)
        (fun _ => γ) = 0 := by rw [hx']; rfl
    have hv : ∀ v w : Fin 0 → GKS P.K (P.S₀ s), v = w := fun v w => Subsingleton.elim v w
    change contFun _ (fun _ => γ) = _ at e
    rw [e0, Fin.sum_univ_one, hv (fun i => (fun _ => γ : Fin 1 → GKS P.K (P.S₀ s)) i.succ)
      Fin.elim0, hv (Fin.contractNth 0 (· * ·) (fun _ => γ)) Fin.elim0] at e
    have e2 : γ • contFun x Fin.elim0 - contFun x Fin.elim0 = 0 := by
      rw [sub_eq_add_neg, ← neg_one_smul (StageRing s) (contFun x Fin.elim0)]
      simpa using e.symm
    exact sub_eq_zero.mp e2
  have hx0 : tS s • x = 0 := by
    apply contCochains_ext
    intro v
    rw [Subsingleton.elim v Fin.elim0]
    change tS s • contFun x Fin.elim0 = 0
    exact hγ _ hfix
  rw [← gcls_smul _ 0 (tS s) x hx (by rw [map_smul, hx, smul_zero])]
  refine (gcls_eq_zero_iff _ 0 _ _).2 ⟨0, ?_⟩
  rw [map_zero, hx0]

/-- **The Poitou–Tate row at the stage** (Milne, ADT I.4.10(b), `r = 2`): local maps `lam_v`,
balanced for the stage ring, and exactness at `⊕_v H²(G_v, M_s)`. Kind: PROVED. -/
theorem pt_stage (hPT : PoitouTateH2Tail) (s' : ℕ) (hK : ∀ w : InfinitePlace P.K, w.IsComplex)
    (h2 : ∀ v : HeightOneSpectrum (𝓞 P.K), (2 : 𝓞 P.K) ∈ v.asIdeal → v ∈ P.S₀ (s' + 1))
    (hfin : (P.S₀ (s' + 1)).Finite) :
    ∃ lam : ∀ v : Places P.K (P.S₀ (s' + 1)),
        contH (StageRing (s' + 1)) (Gloc P.K v.1)
          (ResMod (locMap P.K (P.S₀ (s' + 1)) v.1) (riM P (s' + 1) (s' + 1))) 2 →+
        (contH (StageRing (s' + 1)) (Gloc P.K v.1)
          (ResMod (locMap P.K (P.S₀ (s' + 1)) v.1) (stNM P (s' + 1))) 0 →+ ZMod (2 ^ (s' + 1))),
      (∀ v (r : StageRing (s' + 1)) c y, lam v (r • c) y = lam v c (r • y)) ∧
      (∀ c : ∀ v : Places P.K (P.S₀ (s' + 1)), contH (StageRing (s' + 1)) (Gloc P.K v.1)
          (ResMod (locMap P.K (P.S₀ (s' + 1)) v.1) (riM P (s' + 1) (s' + 1))) 2,
        (∃ z : contH (StageRing (s' + 1)) (GKS P.K (P.S₀ (s' + 1))) (riM P (s' + 1) (s' + 1)) 2,
          ∀ v, (HomologicalComplex.homologyMap
          (ZInQ.Contrib.CloudB3RC53.SelmerDuality.GHom.toCC
          (natHom (resCochains (k := StageRing (s' + 1)) (M := riM P (s' + 1) (s' + 1))
            (locMap P.K (P.S₀ (s' + 1)) v.1)))) 2).hom z = c v) ↔
        ∀ y : contH (StageRing (s' + 1)) (GKS P.K (P.S₀ (s' + 1))) (stNM P (s' + 1)) 0,
          ∑ᶠ v, lam v (c v) ((HomologicalComplex.homologyMap
          (ZInQ.Contrib.CloudB3RC53.SelmerDuality.GHom.toCC
          (natHom (resCochains (k := StageRing (s' + 1)) (M := stNM P (s' + 1))
            (locMap P.K (P.S₀ (s' + 1)) v.1)))) 0).hom y) = 0) := by
  have hμ := stHμ P (s' + 1)
  have : HasTwoPowerRoots P.K (P.S₀ (s' + 1)) :=
    hasTwoPowerRoots_of_fullTwoTorsion P.K (P.S₀ (s' + 1)) ((Ecurve ℓ).baseChange P.K)
  have : Finite (stNM P (s' + 1)) := inferInstanceAs (Finite (Mcoef P.K (P.S₀ (s' + 1))
    ((Ecurve ℓ).baseChange P.K) (s' + 1) (charInv (P.alphaF (s' + 1) (s' + 1)))))
  have hi : 0 < s' + 1 := Nat.succ_pos s'
  have H1 := hPT P.K ⟨hK⟩ (P.S₀ (s' + 1)) hfin h2 (s' + 1)
    (StageRing (s' + 1)) (riM P (s' + 1) (s' + 1)) (stNM P (s' + 1))
    (Tate1 (ZMod (2 ^ (s' + 1))) hμ) inferInstance inferInstance (tateEquiv hμ)
    (fun g a => by rw [tateEquiv_smul, toZModPow_cyc2 (s' + 1) hμ g])
  have H2 := H1 (weilTr ((Ecurve ℓ).baseChange P.K) hμ (Acoef (s' + 1))
    (P.alphaF (s' + 1) (s' + 1)) (acoefTr (s' + 1) hi))
  have H3 := H2 (fun g m y =>
    (weilTr_smul _ hμ _ _ _ (inflMap P.K (subset_refl (P.S₀ (s' + 1))) g) m y).trans
      (congrArg (· • weilTr ((Ecurve ℓ).baseChange P.K) hμ (Acoef (s' + 1))
        (P.alphaF (s' + 1) (s' + 1)) (acoefTr (s' + 1) hi) m y)
        (ZInQ.Manuscript.RC.Wiring.StageSupport.inflMap_refl_apply (P.S₀ (s' + 1)) g)))
  have H4 := H3 (fun r m y => weilTr_balanced _ hμ _ _ _ (stageEquiv (s' + 1) r) m y)
  have H5 := H4 (weilTr_perfect _ hμ _ _ _ (acoefTr_nondeg (s' + 1) hi)
    (HasFullTwoTorsion.full (s' + 1)))
  have H6 := H5 (weilTr_flip_perfect _ hμ _ _ _ (acoefTr_nondeg (s' + 1) hi)
    (HasFullTwoTorsion.full (s' + 1)))
  obtain ⟨lam, -, hlR, hex, -⟩ := H6
  exact ⟨lam, hlR, hex⟩

omit [(Ecurve ℓ).IsElliptic] in
/-- A balanced pairing against `t`-multiples vanishes on the image of a module killed by `t`.
Kind: PROVED. -/
theorem kill_aux {R H V W : Type} [CommRing R] [AddCommGroup H] [Module R H] [AddCommGroup V]
    [Module R V] [AddCommGroup W] [Module R W] {n : ℕ} (lamv : V →+ (W →+ ZMod n))
    (hb : ∀ (r : R) (c : V) (y : W), lamv (r • c) y = lamv c (r • y)) (f : H →ₗ[R] W) (t : R)
    (hH : ∀ y : H, t • y = 0) (d : V) (y : H) : lamv (t • d) (f y) = 0 := by
  rw [hb, ← f.map_smul, hH, map_zero, map_zero]

/-- **Every family `t · d_v` of local classes is global** (Poitou–Tate exactness with `t`
killing `H⁰(G_S, N)`). Kind: PROVED. -/
theorem pt_kernel (hPT : PoitouTateH2Tail)
    (hN : ZInQ.Contrib.OneProof.Ms7E6.NOSInertiaTwoPower ℓ)
    (hQ : ZInQ.Contrib.OneProof.Ms7E6.SqrtInertiaFixed) (s' : ℕ)
    (hr : ZInQ.Contrib.OneProof.Ms7E6.MovingPrimeOffH P (s' + 1))
    (hK : ∀ w : InfinitePlace P.K, w.IsComplex)
    (h2 : ∀ v : HeightOneSpectrum (𝓞 P.K), (2 : 𝓞 P.K) ∈ v.asIdeal → v ∈ P.S₀ (s' + 1))
    (hfin : (P.S₀ (s' + 1)).Finite)
    (d : ∀ v : Places P.K (P.S₀ (s' + 1)), contH (StageRing (s' + 1)) (Gloc P.K v.1)
      (ResMod (locMap P.K (P.S₀ (s' + 1)) v.1) (riM P (s' + 1) (s' + 1))) 2) :
    ∃ z : contH (StageRing (s' + 1)) (GKS P.K (P.S₀ (s' + 1))) (riM P (s' + 1) (s' + 1)) 2,
      ∀ v, (HomologicalComplex.homologyMap
          (ZInQ.Contrib.CloudB3RC53.SelmerDuality.GHom.toCC
          (natHom (resCochains (k := StageRing (s' + 1)) (M := riM P (s' + 1) (s' + 1))
            (locMap P.K (P.S₀ (s' + 1)) v.1)))) 2).hom z = tS (s' + 1) • d v := by
  obtain ⟨lam, hlR, hex⟩ := pt_stage P hPT s' hK h2 hfin
  have hH0 := stNM_H0_killed P hN hQ (s' + 1) hr
  have h0 : ∀ (y : contH (StageRing (s' + 1)) (GKS P.K (P.S₀ (s' + 1))) (stNM P (s' + 1)) 0)
      (v : Places P.K (P.S₀ (s' + 1))) (d : contH (StageRing (s' + 1)) (Gloc P.K v.1)
        (ResMod (locMap P.K (P.S₀ (s' + 1)) v.1) (riM P (s' + 1) (s' + 1))) 2),
      lam v (tS (s' + 1) • d) ((HomologicalComplex.homologyMap
        (ZInQ.Contrib.CloudB3RC53.SelmerDuality.GHom.toCC
        (natHom (resCochains (k := StageRing (s' + 1)) (M := stNM P (s' + 1))
          (locMap P.K (P.S₀ (s' + 1)) v.1)))) 0).hom y) = 0 := fun y v d =>
    kill_aux (lam v) (hlR v) _ (tS (s' + 1)) hH0 d y
  exact (hex (fun v => tS (s' + 1) • d v)).2 (fun y =>
    (finsum_congr (fun v => h0 y v (d v))).trans finsum_zero)

/-- **Global solvability from the Poitou–Tate tail** (Milne, ADT I.4.10(b), `r = 2`), in the
setting of the stage complex, with the moving-prime inertia rows. Kind: PROVED. -/
theorem globalSolveAt_of_pt (hPT : PoitouTateH2Tail)
    (hN : ZInQ.Contrib.OneProof.Ms7E6.NOSInertiaTwoPower ℓ)
    (hQ : ZInQ.Contrib.OneProof.Ms7E6.SqrtInertiaFixed) (s' : ℕ)
    (hr : ZInQ.Contrib.OneProof.Ms7E6.MovingPrimeOffH P (s' + 1))
    (hK : ∀ w : InfinitePlace P.K, w.IsComplex)
    (h2 : ∀ v : HeightOneSpectrum (𝓞 P.K), (2 : 𝓞 P.K) ∈ v.asIdeal → v ∈ P.S₀ (s' + 1))
    (hfin : (P.S₀ (s' + 1)).Finite) : GlobalSolveAt P s' := by
  intro l hl
  let dc : ∀ v : Places P.K (P.S₀ (s' + 1)), contH (StageRing (s' + 1)) (Gloc P.K v.1)
      (ResMod (locMap P.K (P.S₀ (s' + 1)) v.1) (riM P (s' + 1) (s' + 1))) 2 := fun v =>
    if hv : v.1 ∈ P.Pk then gcls (stLoc P s' v) 2 (l v) (hl v hv) else 0
  obtain ⟨z, hz⟩ := pt_kernel P hPT hN hQ s' hr hK h2 hfin dc
  obtain ⟨a, ha, rfl⟩ := gcls_surjective (stGlob P s') 2 z
  let ra : ∀ w : Places P.K (P.S₀ (s' + 1)), (stLoc P s' w).X 2 := fun w =>
    (natHom (resCochains (k := StageRing (s' + 1)) (locMap P.K (P.S₀ (s' + 1)) w.1))).f 2 2 rfl a
  have hra : ∀ w : Places P.K (P.S₀ (s' + 1)), (stLoc P s' w).d 2 (2 + 1) rfl (ra w) = 0 :=
    fun w => ((natHom (resCochains (k := StageRing (s' + 1))
      (locMap P.K (P.S₀ (s' + 1)) w.1))).comm 2 (2 + 1) 2 (2 + 1) rfl rfl rfl rfl a).symm.trans
        ((congrArg _ ha).trans (map_zero _))
  have key : ∀ w : Places P.K (P.S₀ (s' + 1)), w.1 ∈ P.Pk → ∃ c : (stLoc P s' w).X 1,
      ra w - (stLoc P s' w).d 1 2 rfl c = tS (s' + 1) • l w := fun w hw => by
    have htl : (stLoc P s' w).d 2 (2 + 1) rfl (tS (s' + 1) • l w) = 0 :=
      ((stLoc P s' w).d 2 (2 + 1) rfl).map_smul (tS (s' + 1)) (l w) ▸
        ((congrArg (tS (s' + 1) • ·) (hl w hw)).trans (smul_zero _))
    have hdc : dc w = gcls (stLoc P s' w) 2 (l w) (hl w hw) := dite_eq_left_of_eq_true (eq_true hw)
    have e2 : tS (s' + 1) • dc w = gcls (stLoc P s' w) 2 (tS (s' + 1) • l w) htl :=
      (congrArg (tS (s' + 1) • ·) hdc).trans (gcls_smul _ 2 _ _ (hl w hw) htl).symm
    have e3 : gcls (stLoc P s' w) 2 (ra w) (hra w) =
        gcls (stLoc P s' w) 2 (tS (s' + 1) • l w) htl :=
      (gcls_map _ 2 a ha (hra w)).symm.trans ((hz w).trans e2)
    have hsd : (stLoc P s' w).d 2 (2 + 1) rfl (ra w - tS (s' + 1) • l w) = 0 := by
      rw [map_sub, hra w, htl, sub_zero]
    have hz0 : gcls (stLoc P s' w) 2 (ra w - tS (s' + 1) • l w) hsd = 0 :=
      (gcls_sub (stLoc P s' w) 2 _ _ (hra w) htl hsd).trans (by rw [e3, sub_self])
    obtain ⟨c, hc⟩ := (gcls_eq_zero_iff _ 2 _ _).1 hz0
    exact ⟨c, (congrArg (ra w - ·) hc).trans (sub_sub_cancel _ _)⟩
  refine ⟨a, fun w => if hw : w.1 ∈ P.Pk then Classical.choose (key w hw) else 0, ha,
    fun w hw => ?_⟩
  simp only [hw]
  exact Classical.choose_spec (key w hw)

end ZInQ.Contrib.OneProof.Ms7Mx.E6
