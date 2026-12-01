import ZInQKernel.Contrib.OneProof.Ms2Retained.RiRetained
import ZInQKernel.Contrib.OneProof.Ms7Mx.EM.MattuckCount

/-!
# The retained models of the ring instances without Silverman VII.6.3

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-inner-limit` (tex 4391–4451), Lemma
`ex:limits-residual-bound` (tex 4453–4648, with the local count
`#E^{(h)}(K_w)/2E^{(h)}(K_w) = 2^{2+d_w}` of Mattuck, tex 4551–4556) and the squareness of the
minimal completed models (tex 4938).

`Ms2Retained.RIPrints` bundles eight printed inputs. Its field `hS : SilvermanVII_6_3` is read
once, by `Ms2Retained.riKummerResidualCount`, through `riLocalKummerCount_of_silverman`. The
statement of that local count is PROVED without Silverman VII.6.3 by
`Ms7Mx.EM.riLocalKummerCount_mattuck` (from the tree's Mattuck theorem). Here the retained-model
layer of `Ms2Retained/RiEuler.lean` and `Ms2Retained/RiRetained.lean` is restated without `hS`:

* `RIPrintsM` (definition): the fields of `RIPrints` other than `hS`; `riPrintsM_of_riPrints`
  (PROVED);
* `riKummerResidualCountM`, `ri_countsM`, `riCx_eulerM` (PROVED): the statements of
  `riKummerResidualCount`, `ri_counts` and `riCx_euler` without `SilvermanVII_6_3`, by the same
  proofs with `riLocalKummerCount_mattuck` in place of `riLocalKummerCount_of_silverman`;
* `riRetained_existsM` (PROVED from the prints): Lemma 9.1 for the ring instances from
  `RIPrintsM`;
* `RetainedInstanceData.retained_specM`, `aM`, `GM`, `RMM`, `eulerM`, `lamMM`, `stageModelM`,
  `limit2M` (definitions and PROVED): the retained models of a `RetainedInstanceData` from
  `RIPrintsM`;
* `RetainedClaimsM`, `RetainedInstanceData.toInstanceDataM`, `RetainedPackageM`,
  `RetainedPackageM.toPackage`, `eq35Target_of_retainedPackageM`: the claims, the derived
  `InstanceData`, the package and (3.5), as in `RiRetained.lean`;
* `aM_eq`, `GM_eq`, `limit2M_eq`, `retainedClaimsM_of`, `retainedPackageM_of`,
  `retainedPackageM_of_toPackage` (PROVED): at `riPrintsM_of_riPrints pr` the derived data are
  those of `RiRetained.lean` at `pr` (they are chosen from the same proposition), so the
  restatement asks nothing more.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.RSV

open Filter IsLocalRing NumberField IsDedekindDomain Matrix
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.Limits (residualCohomologyAt stageEquiv MilneADT_I_2_8
  MilneADT_I_2_3_trivial)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx selCx)
open ZInQ.Contrib.RC53Assist.ResidualBounds
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness
  gcxBaseChange)
open ZInQ.Contrib.CloudB3RC53.RankCounts (MilneADT_I_4_10_totallyComplex
  MilneADT_I_5_1_totallyComplex)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape (KummerResidualCount twoDeg
  residualSel_counts)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.KummerFree (LocalKummerCount
  LocalTwoTorsionRational residual_kummer_count twoTorsion_rational coef_span coef_sep)
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.HeegnerAlgebra ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Manuscript.RC.TwistDictionary
open ZInQ.Manuscript.MsEq35
open ZInQ.Manuscript.RC.Wiring.Eq35Leaf (RingInstance)
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Manuscript.RC.Rings (LambdaTwo)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.OneProof.Ms2Retained
open scoped TensorProduct PowerSeries.WithPiTopology

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass
attribute [local instance] acoefTop acoefTop_discrete

/-! ### The printed inputs without Silverman VII.6.3 -/

/-- **The named printed inputs of the retained models without Silverman VII.6.3**: the fields of
`Ms2Retained.RIPrints` other than `hS` (Milne, Arithmetic Duality Theorems (2nd ed.) I.2.1,
I.2.3, I.2.8, I.4.10, I.4.15, I.5.1 and the local cohomological dimension, as stated in the
tree). Kind: definition (a proposition). -/
structure RIPrintsM : Prop where
  h410 : MilneADT_I_4_10_totallyComplex
  h51 : MilneADT_I_5_1_totallyComplex
  h28 : MilneADT_I_2_8
  h23 : MilneADT_I_2_3_trivial
  hlcd : MilneLocalDimensionTwo
  hloc : MilneLocalFiniteness
  hglob : MilneGlobalFiniteness

/-- `RIPrints` gives `RIPrintsM` (its field `hS` is dropped). Kind: PROVED. -/
theorem riPrintsM_of_riPrints (pr : RIPrints) : RIPrintsM :=
  ⟨pr.h410, pr.h51, pr.h28, pr.h23, pr.hlcd, pr.hloc, pr.hglob⟩

/-! ### The counts without Silverman VII.6.3 -/

section Counts

variable {ℓ : ℕ} {h k : ℤ} [(Ecurve ℓ).IsElliptic] (P : RIPresentation ℓ h k)

open scoped Classical in
/-- **The residual Kummer count at the places above `2N`** (tex 3413–3438, 4551–4556): the
statement of `Ms2Retained.riKummerResidualCount` without `SilvermanVII_6_3`. The proof is the
proof of `riKummerResidualCount` with the local count `Ms7Mx.EM.riLocalKummerCount_mattuck` (the
tree's Mattuck theorem) in place of `riLocalKummerCount_of_silverman`. Kind: PROVED. -/
theorem riKummerResidualCountM (s j : ℕ) (v : Places P.K (P.S₀ s))
    (hv : v.1 ∈ P.S₀ s) (hP : v.1 ∈ P.Pk) :
    KummerResidualCount (riRefOld P s j v hv).U (twoDeg v.1) := by
  unfold KummerResidualCount
  rw [riRefOld_U_eq P s j v hv hP]
  let pb := AdjoinRoot.powerBasis' (Polynomial.monic_X_pow (R := ZMod (2 ^ (j + 1))) (j + 1))
  have hT : ∀ t : TorsS P.K (P.S₀ s) (riW P) ((2 ^ (j + 1) : ℕ) : ℤ),
      (2 ^ (j + 1)) • t = 0 := fun t => Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.1 t.2)
  let ψe : TorsAlg (v.1.adicCompletion P.K) (localTwist (riW P) (riH P) v.1) (2 ^ (j + 1)) ≃+
      TorsS P.K (P.S₀ s) (riW P) ((2 ^ (j + 1) : ℕ) : ℤ) :=
    (twistTors ((riW P).baseChange (v.1.adicCompletion P.K))
      (algebraMap P.K (v.1.adicCompletion P.K) (riH P))
      two_ne_zero (localSqrt_ne_zero (P.sh s) (P.hs0 s) v.1)
      (localSqrt_sq (P.sh s) (P.hs s) v.1) (2 ^ (j + 1))).trans
      (compTorsEquiv (riW P) (2 ^ (j + 1)) (HasFullTwoTorsion.full (j + 1)) v.1).symm
  let Θ : CoefMod (Acoef (j + 1)) (P.alphaF s (j + 1))
      (TorsS P.K (P.S₀ s) (riW P) ((2 ^ (j + 1) : ℕ) : ℤ)) ≃+
      ResMod (locMap P.K (P.S₀ s) v.1)
        (MinS (subset_refl (P.S₀ s)) (riW P) (j + 1) (P.alphaF s (j + 1))) :=
    AddEquiv.refl _
  have hΘ : ∀ (c : Acoef (j + 1)) x, Θ (RingEquiv.refl (Acoef (j + 1)) c • x) = c • Θ x :=
    fun _ _ => rfl
  have hιeq : ∀ u, riIota P s j v u =
      Θ (oneTmul (Acoef (j + 1)) (P.alphaF s (j + 1)) _ (ψe u)) := by
    intro u
    rw [riIota_eq P s j v hP]
    rfl
  let b0 : Module.Basis (Fin 2) (Acoef (j + 1))
      (Mcoef P.K (P.S₀ s) ((Ecurve ℓ).baseChange P.K) (j + 1) (P.alphaF s (j + 1))) :=
    (P.mcoefBasis s (j + 1)).mapCoeffs (stageEquiv (j + 1)) (fun _ _ => rfl)
  exact residual_kummer_count (k := Acoef (j + 1)) (m := 2 ^ (j + 1))
    (dvd_pow_self 2 (Nat.succ_ne_zero j)) (riTwoTorsionRational P v.1)
    (show Nat.card _ = 2 ^ (2 + twoDeg v.1) from
      ZInQ.Contrib.OneProof.Ms7Mx.EM.riLocalKummerCount_mattuck P v.1)
    (riIota P s j v) (riIota_smul P s j v)
    (coef_span _ (RingEquiv.refl _) Θ hΘ ψe _ hιeq)
    (fun i => (pb.basis.coord i).toAddMonoidHom)
    (fun i => Classical.choose (coef_sep _ hT (RingEquiv.refl _) Θ hΘ ψe _ hιeq
      (pb.basis.coord i).toAddMonoidHom))
    (fun i a t => Classical.choose_spec (coef_sep _ hT (RingEquiv.refl _) Θ hΘ ψe _ hιeq
      (pb.basis.coord i).toAddMonoidHom) a t)
    (fun a ha => pb.basis.forall_coord_eq_zero_iff.1 ha) b0

open scoped Classical in
/-- **The two counts for the reference complex** (tex 4519–4575): the statement of
`Ms2Retained.ri_counts` without `SilvermanVII_6_3`, by its proof with `riKummerResidualCountM`.
Kind: PROVED from the prints. -/
theorem ri_countsM (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hk0 : k < 0) (s j : ℕ) (hSfin : (P.S₀ s).Finite) :
    riRefRk P s j 0 + riRefRk P s j 2 = riRefRk P s j 1 + riRefRk P s j 3 ∧
      2 * ({v : Places P.K (P.S₀ s) | v.1 ∈ P.S₀ s ∧ v.1 ∉ P.Pk}.ncard : ℤ) ≤
        (riRefRk P s j 1 : ℤ) - riRefRk P s j 0 + 2 :=
  residualSel_counts (subset_refl (P.S₀ s)) (riW P) j (P.alphaF s (j + 1))
    (riRefOld P s j) ((P.full s).full (j + 1)) ((P.full s).full j)
    (ri_fullTorsion_two P s) (riW_eq_cubic P) h410 h51 h28 h23 hlcd hloc hglob
    (ri_finrank_eq_two P hk0)
    (ZInQ.Contrib.CloudB3E2.St0Shape.isTotallyComplex_of_sqrt P.hr hk0) hSfin
    (ri_two_mem P s) P.Pk (ri_two_mem_Pk P) (riRefOld_full P s j)
    (riRefOld_term P s j) (fun v hv _ n => riRefOld_finite P hloc hlcd s j v hv n)
    (fun v hv hP => riKummerResidualCountM P s j v hv hP)

/-- **Euler characteristic zero at every stage** (tex 4519–4575, 4938): the statement of
`Ms2Retained.riCx_euler` without `SilvermanVII_6_3`, by its proof with `ri_countsM`.
Kind: PROVED from the prints. -/
theorem riCx_eulerM (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hk0 : k < 0) {S₁ : Set (HeightOneSpectrum (𝓞 P.K))}
    (hpin : RISupportPinned P S₁) (s : ℕ) :
    resRk (riCx P) s 0 + resRk (riCx P) s 2 = resRk (riCx P) s 1 + resRk (riCx P) s 3 := by
  cases s with
  | zero => simp only [resRk, ↓reduceDIte]
  | succ j =>
    have hSfin := riS0_finite_of_pinned P hpin (j + 1)
    have e0 := riCx_resRk_eq P hloc hglob hlcd j hSfin 0
    have e1 := riCx_resRk_eq P hloc hglob hlcd j hSfin 1
    have e2 := riCx_resRk_eq P hloc hglob hlcd j hSfin 2
    have e3 := riCx_resRk_eq P hloc hglob hlcd j hSfin 3
    have hc := (ri_countsM P h410 h51 h28 h23 hlcd hloc hglob hk0 (j + 1) j hSfin).1
    simp only [riRefRk] at hc
    omega

end Counts

/-! ### Lemma 9.1 for the ring instances -/

section Exists

variable {ℓ : ℕ} {h k : ℤ} [(Ecurve ℓ).IsElliptic] (P : RIPresentation ℓ h k)

/-- **Retained stage models of a ring instance** (Lemma `ex:limits-inner-limit`, tex 4391–4451,
4401–4406): the statement of `Ms2Retained.riRetained_exists` from `RIPrintsM`, by its proof with
the Euler characteristic `riCx_eulerM`. Kind: PROVED from the prints. -/
theorem riRetained_existsM (pr : RIPrintsM) (hk0 : k < 0)
    {S₁ : Set (HeightOneSpectrum (𝓞 P.K))}
    (hpin : RISupportPinned P S₁) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) :
    ∃ (r : Fin 4 → ℕ) (G' : Set ℕ), (∀ s ∈ G', 0 < s) ∧ (∀ᶠ s in (U : Filter ℕ), s ∈ G') ∧
      (∀ s ∈ G', ∀ j : Fin 4, resRk (riCx P) s ((j : ℕ) : ℤ) = r j) ∧
      Nonempty (∀ s (_ : s ∈ G'), RetainedModel (riCx P s) (Fin (r 0)) (Fin (r 1)) (Fin (r 2))
        (Fin (r 3))) ∧
      r 1 + r 3 = r 0 + r 2 := by
  have hpos : ∀ s ∈ {s : ℕ | 0 < s}, 0 < s := fun s hs => hs
  have hG : ∀ᶠ s in (U : Filter ℕ), s ∈ {s : ℕ | 0 < s} := by
    have : ({0}ᶜ : Set ℕ) ∈ (U : Filter ℕ) := hU (Set.finite_singleton 0).compl_mem_cofinite
    filter_upwards [this] with s hs
    exact Nat.pos_of_ne_zero hs
  obtain ⟨B, hB⟩ := riResidualBound_of_pinned P pr.h410 pr.h51 pr.h28 pr.h23 pr.hlcd pr.hloc
    pr.hglob hk0 hpin
  obtain ⟨r, G', hG'G, hG', hrk, hRM⟩ := exists_minimal_retainedModels_of_bound (riCx P)
    {s : ℕ | 0 < s} U hpos hG (fun s _ _ n => riCx_flat_of_pinned P hpin s n)
    (fun s _ _ n => riCx_finite_of_pinned P pr.hloc pr.hglob pr.hlcd hpin s n)
    (fun s _ => ⟨riCx_out_of_pinned P pr.h410 pr.hlcd pr.hloc pr.hglob hk0 hpin s (-1)
        (Or.inl (by norm_num)),
      riCx_out_of_pinned P pr.h410 pr.hlcd pr.hloc pr.hglob hk0 hpin s 4 (Or.inr (by norm_num))⟩)
    (fun s _ n => hB s n)
  refine ⟨r, G', fun s hs => hG'G hs, hG', hrk, hRM, ?_⟩
  obtain ⟨s, hs⟩ := hG'.exists
  have he := riCx_eulerM P pr.h410 pr.h51 pr.h28 pr.h23 pr.hlcd pr.hloc pr.hglob hk0 hpin s
  have h0 := hrk s hs 0
  have h1 := hrk s hs 1
  have h2 := hrk s hs 2
  have h3 := hrk s hs 3
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat] at h0 h1 h2 h3
  have h3' : resRk (riCx P) s 3 = r 3 := h3
  omega

end Exists

/-! ### The ring-instance data with derived models -/

section Data

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] (W : WData ℓ)

namespace RetainedInstanceData

variable {W} {r : RingInstance W} (pr : RIPrintsM) (D : Ms2Retained.RetainedInstanceData W r)

include pr in
/-- The retained models given by Lemma 9.1 from `RIPrintsM` (`k' < 0` is the first
rough-companion condition), as `Ms2Retained.RetainedInstanceData.retained_spec`.
Kind: PROVED (an existence statement). -/
theorem retained_specM :
    ∃ (r : Fin 4 → ℕ) (G' : Set ℕ), (∀ s ∈ G', 0 < s) ∧ (∀ᶠ s in (D.U : Filter ℕ), s ∈ G') ∧
      (∀ s ∈ G', ∀ j : Fin 4, resRk (riCx D.P) s ((j : ℕ) : ℤ) = r j) ∧
      Nonempty (∀ s (_ : s ∈ G'), RetainedModel (riCx D.P s) (Fin (r 0)) (Fin (r 1)) (Fin (r 2))
        (Fin (r 3))) ∧
      r 1 + r 3 = r 0 + r 2 :=
  riRetained_existsM D.P pr r.rough.1 D.hpin D.U D.hU

/-- **The rank tuple of the retained models** (tex 4401–4406). Kind: definition. -/
def aM : Fin 4 → ℕ := (retained_specM pr D).choose

/-- **The stage set of the retained models** (tex 4401–4406). Kind: definition. -/
def GM : Set ℕ := (retained_specM pr D).choose_spec.choose

theorem G_posM : ∀ s ∈ GM pr D, 0 < s := (retained_specM pr D).choose_spec.choose_spec.1

theorem hGM : ∀ᶠ s in (D.U : Filter ℕ), s ∈ GM pr D :=
  (retained_specM pr D).choose_spec.choose_spec.2.1

/-- The residual ranks of `riCx P s` on the stage set are the rank tuple. Kind: PROVED. -/
theorem resRk_eqM :
    ∀ s ∈ GM pr D, ∀ j : Fin 4, resRk (riCx D.P) s ((j : ℕ) : ℤ) = aM pr D j :=
  (retained_specM pr D).choose_spec.choose_spec.2.2.1

/-- **The retained stage models** (Lemma `ex:limits-inner-limit`, tex 4391–4440).
Kind: definition. -/
def RMM : ∀ s, s ∈ GM pr D → RetainedModel (riCx D.P s) (Fin (aM pr D 0)) (Fin (aM pr D 1))
    (Fin (aM pr D 2)) (Fin (aM pr D 3)) :=
  (retained_specM pr D).choose_spec.choose_spec.2.2.2.1.some

/-- **Euler characteristic zero** (tex 4938, 4519–4575): `a 1 + a 3 = a 0 + a 2`.
Kind: PROVED from the prints. -/
theorem eulerM : aM pr D 1 + aM pr D 3 = aM pr D 0 + aM pr D 2 :=
  (retained_specM pr D).choose_spec.choose_spec.2.2.2.2

/-- **The functional on the models**: the genuine functional transported by the inclusion
(tex 4436–4440). Kind: definition. -/
def lamMM (s : ℕ) (hs : s ∈ GM pr D) : Fin (aM pr D 2) → StageRing s :=
  transportRow (RMM pr D s hs) (D.lam s)

theorem lamM_closedM (s : ℕ) (hs : s ∈ GM pr D) :
    lamMM pr D s hs ᵥ* matIn (RMM pr D s hs).b.e1 (RMM pr D s hs).b.e2
      ((RMM pr D s hs).Y.d 1 2 (by norm_num)) = 0 :=
  transportRow_closed (RMM pr D s hs) (D.lam s) (D.hlam s)

/-- **The stage models lifted to `Λ`** (tex 4401–4406). Kind: definition. -/
abbrev stageModelM : ℕ → FourModel LamL (aM pr D) :=
  stageSeq D.P D.dec (aM pr D) (GM pr D) (RMM pr D) (fun s _ => D.x s) (lamMM pr D)

/-- **The inner limit over `Λ_{(2)}`** of the retained stage models (tex 4444–4448).
Kind: definition. -/
def limit2M : FourModel LambdaTwo (aM pr D) :=
  (limitModel (stageModelM pr D) D.U).map (algebraMap Lambda LambdaTwo)

end RetainedInstanceData

/-- **The remaining claims of the text on the retained limit model** (tex 4767–4772, 2765–2777,
4928–4934), the fields of `Ms2Retained.RetainedClaims` on the model derived from `RIPrintsM`:
residual `H⁰ = 0` (`resH0`), residual `H³ = 0` (`resH3`), the class not a boundary (`notBdry`).
Kind: definition (a proposition; NOT proved here). -/
structure RetainedClaimsM {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} {r : RingInstance W}
    (pr : RIPrintsM) (D : Ms2Retained.RetainedInstanceData W r) : Prop where
  resH0 : ResLeftInv (RetainedInstanceData.limit2M pr D).d0
  resH3 : ResRightInv (RetainedInstanceData.limit2M pr D).d2
  notBdry : ∀ y, (RetainedInstanceData.limit2M pr D).z ≠
    (RetainedInstanceData.limit2M pr D).d0 *ᵥ y

namespace RetainedInstanceData

variable {W} {r : RingInstance W} (pr : RIPrintsM) (D : Ms2Retained.RetainedInstanceData W r)

/-- **`InstanceData` from the retained data** (tex 4391–4451, 4927–4940), as
`Ms2Retained.RetainedInstanceData.toInstanceData`. Kind: definition. -/
def toInstanceDataM (hc : RetainedClaimsM pr D) : InstanceData W r where
  P := D.P
  dec := D.dec
  U := D.U
  hU := D.hU
  a := aM pr D
  G := GM pr D
  hG := hGM pr D
  RM := RMM pr D
  x := fun s _ => D.x s
  hx := fun s _ => D.hx s
  lam := lamMM pr D
  hlam := lamM_closedM pr D
  resH0 := hc.resH0
  resH3 := hc.resH3
  euler := eulerM pr D
  notBdry := hc.notBdry

/-- The model data of the derived `InstanceData` are the retained ones (definitional).
Kind: PROVED. -/
theorem toInstanceData_RMM (hc : RetainedClaimsM pr D) :
    (toInstanceDataM pr D hc).RM = RMM pr D ∧ (toInstanceDataM pr D hc).a = aM pr D ∧
      (toInstanceDataM pr D hc).G = GM pr D ∧ (toInstanceDataM pr D hc).lam = lamMM pr D :=
  ⟨rfl, rfl, rfl, rfl⟩

end RetainedInstanceData

/-- **The ring-instance package from retained data** (tex 2403–2446, 4909–4972), as
`Ms2Retained.RetainedPackage`, from `RIPrintsM`. Kind: definition (data). -/
structure RetainedPackageM (pr : RIPrintsM) : Type 1 where
  D : ∀ r : RingInstance W, Ms2Retained.RetainedInstanceData W r
  claims : ∀ r, RetainedClaimsM pr (D r)
  corank : ∀ r,
    (RetainedInstanceData.toInstanceDataM pr (D r) (claims r)).reductionHyp.GenericCorankOne

/-- The package of `MsEq35/Package.lean` from a retained package. Kind: definition. -/
def RetainedPackageM.toPackage {pr : RIPrintsM} (Q : RetainedPackageM W pr) :
    RingInstancePackage W where
  inst r := ⟨RetainedInstanceData.toInstanceDataM pr (Q.D r) (Q.claims r), Q.corank r⟩

/-- **(3.5) from a retained package and the stagewise inputs** (tex 2441–2446, 4909–5202).
Kind: PROVED (from the inputs). -/
theorem eq35Target_of_retainedPackageM {pr : RIPrintsM} (Q : RetainedPackageM W pr)
    (hin : ZInQ.Contrib.OneProof.MsRetarget.Eq35StagewiseInputs Q.toPackage) : Eq35Target W :=
  ZInQ.Contrib.OneProof.MsRetarget.Eq35LeafStagewise.toTarget ⟨Q.toPackage, hin⟩

end Data

/-! ### Agreement with `RiRetained.lean` -/

section Agree

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} {r : RingInstance W} (pr : RIPrints)
  (D : Ms2Retained.RetainedInstanceData W r)

/-- The rank tuples agree: both are chosen from the same proposition. Kind: PROVED. -/
theorem aM_eq : RetainedInstanceData.aM (riPrintsM_of_riPrints pr) D = D.a pr :=
  rfl

/-- The stage sets agree. Kind: PROVED. -/
theorem GM_eq : RetainedInstanceData.GM (riPrintsM_of_riPrints pr) D = D.G pr :=
  rfl

/-- The inner limits agree. Kind: PROVED. -/
theorem limit2M_eq :
    RetainedInstanceData.limit2M (riPrintsM_of_riPrints pr) D = D.limit2 pr :=
  rfl

/-- The claims of `RiRetained.lean` are the claims here. Kind: PROVED. -/
theorem retainedClaimsM_of (hc : RetainedClaims pr D) :
    RetainedClaimsM (riPrintsM_of_riPrints pr) D :=
  ⟨hc.resH0, hc.resH3, hc.notBdry⟩

/-- A retained package of `RiRetained.lean` gives a retained package here. Kind: definition. -/
def retainedPackageM_of (Q : RetainedPackage W pr) :
    RetainedPackageM W (riPrintsM_of_riPrints pr) where
  D := Q.D
  claims r := retainedClaimsM_of pr (Q.D r) (Q.claims r)
  corank := Q.corank

/-- The two packages of `MsEq35/Package.lean` agree. Kind: PROVED. -/
theorem retainedPackageM_of_toPackage (Q : RetainedPackage W pr) :
    (retainedPackageM_of pr Q).toPackage = Q.toPackage :=
  rfl

end Agree

end ZInQ.Contrib.OneProof.Ms7Mx.RSV
