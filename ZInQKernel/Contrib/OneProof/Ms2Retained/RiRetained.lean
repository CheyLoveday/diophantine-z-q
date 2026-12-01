import ZInQKernel.Contrib.OneProof.Ms2Retained.RiEuler
import ZInQKernel.Contrib.OneProof.MsRetarget.Eq35Stagewise

/-!
# Retained stage models of the ring instances (Lemma 9.1) and the ring-instance package built
# from them

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-inner-limit` (tex 4391–4451: "a complex of flat
`A`-modules [with] finite bounded residual cohomology [...] admits a bounded finite free model
with actual inclusion, projection and contraction homotopy. Every fixed finite diagram of maps
[...] transports to these models [...] retain a tuple whose model ranks are bounded over the
finite coefficient stages. One fixed nonprincipal ultrafilter gives a diagram over `Λ`"; the
transport is `f ↦ p' f i`, tex 4436–4440), the proof of Proposition
`ex:limits-uniform-lower-bound` (tex 4927–4940) and the squareness of tex 4938.

The package `MsEq35/Package.lean` carries, at each ring instance, the retained stage models `RM`
of `riCx P s`, their ranks `a`, the stage set `G` and the functional `lam` on the model as DATA,
and the Euler characteristic `euler` as a field. Here they are derived:

* `RIPrints` (definition): the named printed inputs (Milne ADT I.2.1, I.2.3, I.2.8, I.4.10,
  I.4.15, I.5.1, the local cohomological dimension, Silverman AEC VII.6.3), bundled;
* **`riRetained_exists`** (PROVED from the prints): under the pinned support and `k' < 0`, for any
  nonprincipal ultrafilter there are one rank tuple `r`, a `U`-large set `G'` of positive stages on
  which the residual ranks of `riCx P s` are `r`, retained models of `riCx P s` of ranks `r` at
  every `s ∈ G'` (Lemma 9.1), and `r 1 + r 3 = r 0 + r 2` (Euler characteristic zero);
* `transportRow`, **`transportRow_closed`** (definition, PROVED): a closed functional
  `λ : C² → A_s` of the genuine complex transports to the model as `λ ∘ i`, and stays closed;
* `RetainedInstanceData W r` (definition): the data of a ring instance with NO model data: the
  presentation with its pinned support, the ultrafilter, the genuine stage cycle `x s` and the
  genuine closed stage functional `λ s` on `riCx P s`;
* `RetainedInstanceData.a`, `.G`, `.RM` (definitions): the rank tuple, the stage set and the
  retained models, chosen by `riRetained_exists` (Lemma 9.1);
* **`RetainedInstanceData.euler`** (PROVED from the prints): `a 1 + a 3 = a 0 + a 2`;
* `RetainedInstanceData.limit2` (definition): the inner limit over `Λ_{(2)}` of the stage models
  with the transported class `p(x s)` and functional `λ s ∘ i`;
* `RetainedClaims D` (definition): the remaining claims of the text on this limit model, each a
  precise statement: residual `H⁰ = 0` (`resH0`), residual `H³ = 0` (`resH3`), the class not a
  boundary (`notBdry`);
* **`RetainedInstanceData.toInstanceData`** (PROVED): `InstanceData W r` with `RM`, `a`, `G`,
  `lam` the retained ones and `euler` proved;
* `RetainedPackage W` (definition) and **`RetainedPackage.toPackage`** (definition): the
  ring-instance package from retained instance data, the claims and generic corank one;
* **`eq35Target_of_retainedPackage`** (PROVED): `Eq35Target W` from a retained package and the
  stagewise inputs.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Retained

open Filter IsLocalRing NumberField IsDedekindDomain Matrix
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.Limits (residualCohomologyAt MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx)
open ZInQ.Contrib.RC53Assist.ResidualBounds (MilneLocalDimensionTwo)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)
open ZInQ.Contrib.CloudB3RC53.RankCounts (MilneADT_I_4_10_totallyComplex
  MilneADT_I_5_1_totallyComplex)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.MattuckCount (SilvermanVII_6_3)
open ZInQ.Manuscript.MsEq35
open ZInQ.Manuscript.RC.Wiring.Eq35Leaf (RingInstance)
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Manuscript.RC.Rings (LambdaTwo)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)

/-- **The named printed inputs** of the retained models, bundled: Milne, Arithmetic Duality
Theorems (2nd ed.) I.2.1, I.2.3, I.2.8, I.4.10, I.4.15, I.5.1 and the local cohomological
dimension, and Silverman, The Arithmetic of Elliptic Curves (2nd ed.) VII.6.3, as stated in the
tree. Kind: definition (a proposition). -/
structure RIPrints : Prop where
  h410 : MilneADT_I_4_10_totallyComplex
  h51 : MilneADT_I_5_1_totallyComplex
  h28 : MilneADT_I_2_8
  h23 : MilneADT_I_2_3_trivial
  hlcd : MilneLocalDimensionTwo
  hloc : MilneLocalFiniteness
  hglob : MilneGlobalFiniteness
  hS : SilvermanVII_6_3

/-! ### Lemma 9.1 for the ring instances -/

section Exists

variable {ℓ : ℕ} {h k : ℤ} [(Ecurve ℓ).IsElliptic] (P : RIPresentation ℓ h k)

/-- **Retained stage models of a ring instance** (Lemma `ex:limits-inner-limit`, tex 4391–4451,
4401–4406): under the pinned support and `k' < 0`, for a nonprincipal ultrafilter `U` there are
one rank tuple `r`, a `U`-large set `G'` of positive stages on which the residual ranks of
`riCx P s` are `r`, retained finite free models of `riCx P s` of ranks `r` at every `s ∈ G'`, and
`r 1 + r 3 = r 0 + r 2`. The flatness, the finiteness, the uniform bound, the vanishing outside
`[0, 3]` and the Euler characteristic are PROVED (`riCx_flat_of_pinned`, `riCx_finite_of_pinned`,
`riResidualBound_of_pinned`, `riCx_out_of_pinned`, `riCx_euler`). Kind: PROVED from the prints. -/
theorem riRetained_exists (pr : RIPrints) (hk0 : k < 0) {S₁ : Set (HeightOneSpectrum (𝓞 P.K))}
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
  have he := riCx_euler P pr.h410 pr.h51 pr.h28 pr.h23 pr.hlcd pr.hloc pr.hglob pr.hS hk0 hpin s
  have h0 := hrk s hs 0
  have h1 := hrk s hs 1
  have h2 := hrk s hs 2
  have h3 := hrk s hs 3
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat] at h0 h1 h2 h3
  have h3' : resRk (riCx P) s 3 = r 3 := h3
  omega

end Exists

/-! ### Transport of a closed functional to the model -/

section Transport

variable {A : Type} [CommRing A] {X : GCx A} {a : Fin 4 → ℕ}

/-- **The transported functional** `λ ∘ i` on the model in degree two, in coordinates
(tex 4436–4440: "Transport any fixed finite collection of arithmetic maps by `f ↦ p' f i`").
Kind: definition. -/
def transportRow (RM : RetainedModel X (Fin (a 0)) (Fin (a 1)) (Fin (a 2)) (Fin (a 3)))
    (lam : X.X 2 →ₗ[A] A) : Fin (a 2) → A :=
  fun i => lam (RM.R.i.f 2 2 rfl (RM.b.e2.symm (Pi.single i 1)))

/-- `∑ᵢ L(eᵢ) vᵢ = L v`. Kind: PROVED. -/
theorem sum_single_mul {n : ℕ} (L : (Fin n → A) →ₗ[A] A) (v : Fin n → A) :
    ∑ i, L (Pi.single i 1) * v i = L v := by
  conv_rhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (Pi.single i (v i) : Fin n → A) = v i • Pi.single i 1 by
    rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]

/-- **The transported functional is closed** (tex 4436–4440): if `λ ∘ d¹ = 0` on the genuine
complex then `(λ ∘ i) ∘ d¹_Y = 0` on the model, since `i` is a chain map. Kind: PROVED. -/
theorem transportRow_closed (RM : RetainedModel X (Fin (a 0)) (Fin (a 1)) (Fin (a 2)) (Fin (a 3)))
    (lam : X.X 2 →ₗ[A] A) (hlam : lam ∘ₗ X.d 1 2 rfl = 0) :
    transportRow RM lam ᵥ* matIn RM.b.e1 RM.b.e2 (RM.Y.d 1 2 (by norm_num)) = 0 := by
  funext j
  let L : (Fin (a 2) → A) →ₗ[A] A := lam ∘ₗ (RM.R.i.f 2 2 rfl) ∘ₗ RM.b.e2.symm.toLinearMap
  have hM : ∀ i, matIn RM.b.e1 RM.b.e2 (RM.Y.d 1 2 (by norm_num)) i j =
      RM.b.e2 (RM.Y.d 1 2 (by norm_num) (RM.b.e1.symm (Pi.single j 1))) i := by
    intro i
    rw [matIn, LinearMap.toMatrix'_apply]
    rfl
  change ∑ i, transportRow RM lam i * matIn RM.b.e1 RM.b.e2 (RM.Y.d 1 2 (by norm_num)) i j = 0
  simp only [hM]
  have hT : ∀ i, transportRow RM lam i = L (Pi.single i 1) := fun i => rfl
  simp only [hT]
  rw [sum_single_mul L]
  simp only [L, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.symm_apply_apply]
  have hc := RM.R.i.comm 1 2 1 2 rfl (by norm_num) (by norm_num) rfl
    (RM.b.e1.symm (Pi.single j 1))
  rw [hc]
  exact congrFun (congrArg DFunLike.coe hlam) _

end Transport

/-! ### The ring-instance data with derived models -/

section Data

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] (W : WData ℓ)

/-- **The data of a ring instance with no model data** (tex 2720–2760, 4385–4451, 4927–4940).
Fields and kinds:

* `P`, `dec` (definition; tex 2720–2760): the per-instance presentation over `K = ℚ(√k')`;
* `S₁`, `hpin` (definition; tex 2729–2741, 4470–4472): the support of each stage lies in the
  finite set `S₁` (the places above `2N`) together with the places above the moving prime;
* `U`, `hU` (definition; tex 4444): one nonprincipal ultrafilter on the coefficient stages;
* `x`, `hx` (definition; tex 4928–4930): at each stage a genuine cycle of `riCx P s` in degree
  one, the stage class (its identification with the Kummer image of the ring-class point,
  tex 2418–2446, is not formalized here);
* `lam`, `hlam` (definition; tex 3864–3869): at each stage a genuine closed functional on
  `riCx P s` in degree two, the paired functional (its identification with the cup product with
  the conjugate class is not formalized here).

The retained models, their ranks and stage set, and the functional on the models are NOT fields:
they are derived (`a`, `G`, `RM`, `lamM`). Kind: definition (data). -/
structure RetainedInstanceData (r : RingInstance W) : Type 1 where
  P : RIPresentation ℓ r.h r.k
  dec : ∀ s, DecidableEq (Places P.K (P.S₀ s))
  S₁ : Set (HeightOneSpectrum (𝓞 P.K))
  hpin : RISupportPinned P S₁
  U : Ultrafilter ℕ
  hU : (U : Filter ℕ) ≤ cofinite
  x : ∀ s, ((riCx P s).X 1 : Type)
  hx : ∀ s, (riCx P s).d 1 2 (by norm_num) (x s) = 0
  lam : ∀ s, (riCx P s).X 2 →ₗ[StageRing s] StageRing s
  hlam : ∀ s, lam s ∘ₗ (riCx P s).d 1 2 rfl = 0

namespace RetainedInstanceData

variable {W} {r : RingInstance W} (pr : RIPrints) (D : RetainedInstanceData W r)

include pr in
/-- The retained models given by Lemma 9.1 (`k' < 0` is the first rough-companion condition).
Kind: PROVED (an existence statement). -/
theorem retained_spec :
    ∃ (r : Fin 4 → ℕ) (G' : Set ℕ), (∀ s ∈ G', 0 < s) ∧ (∀ᶠ s in (D.U : Filter ℕ), s ∈ G') ∧
      (∀ s ∈ G', ∀ j : Fin 4, resRk (riCx D.P) s ((j : ℕ) : ℤ) = r j) ∧
      Nonempty (∀ s (_ : s ∈ G'), RetainedModel (riCx D.P s) (Fin (r 0)) (Fin (r 1)) (Fin (r 2))
        (Fin (r 3))) ∧
      r 1 + r 3 = r 0 + r 2 :=
  riRetained_exists D.P pr r.rough.1 D.hpin D.U D.hU

/-- **The rank tuple of the retained models** (tex 4401–4406). Kind: definition. -/
def a : Fin 4 → ℕ := (D.retained_spec pr).choose

/-- **The stage set of the retained models** (tex 4401–4406). Kind: definition. -/
def G : Set ℕ := (D.retained_spec pr).choose_spec.choose

theorem G_pos : ∀ s ∈ D.G pr, 0 < s := (D.retained_spec pr).choose_spec.choose_spec.1

theorem hG : ∀ᶠ s in (D.U : Filter ℕ), s ∈ D.G pr :=
  (D.retained_spec pr).choose_spec.choose_spec.2.1

/-- The residual ranks of `riCx P s` on the stage set are the rank tuple. Kind: PROVED. -/
theorem resRk_eq : ∀ s ∈ D.G pr, ∀ j : Fin 4, resRk (riCx D.P) s ((j : ℕ) : ℤ) = D.a pr j :=
  (D.retained_spec pr).choose_spec.choose_spec.2.2.1

/-- **The retained stage models** (Lemma `ex:limits-inner-limit`, tex 4391–4440): at each stage
of `G`, a retract of the genuine complex `riCx P s` onto a finite free complex of ranks `a` in
degrees `0, …, 3`, with actual inclusion, projection and contraction homotopy.
Kind: definition. -/
def RM : ∀ s, s ∈ D.G pr → RetainedModel (riCx D.P s) (Fin (D.a pr 0)) (Fin (D.a pr 1))
    (Fin (D.a pr 2)) (Fin (D.a pr 3)) :=
  (D.retained_spec pr).choose_spec.choose_spec.2.2.2.1.some

/-- **Euler characteristic zero** (tex 4938, 4519–4575): `a 1 + a 3 = a 0 + a 2`.
Kind: PROVED from the prints. -/
theorem euler : D.a pr 1 + D.a pr 3 = D.a pr 0 + D.a pr 2 :=
  (D.retained_spec pr).choose_spec.choose_spec.2.2.2.2

/-- **The functional on the models**: the genuine functional transported by the inclusion
(tex 4436–4440). Kind: definition. -/
def lamM (s : ℕ) (hs : s ∈ D.G pr) : Fin (D.a pr 2) → StageRing s :=
  transportRow (D.RM pr s hs) (D.lam s)

theorem lamM_closed (s : ℕ) (hs : s ∈ D.G pr) :
    D.lamM pr s hs ᵥ* matIn (D.RM pr s hs).b.e1 (D.RM pr s hs).b.e2
      ((D.RM pr s hs).Y.d 1 2 (by norm_num)) = 0 :=
  transportRow_closed (D.RM pr s hs) (D.lam s) (D.hlam s)

/-- **The stage models lifted to `Λ`** of the retained models with the transported class and
functional (tex 4401–4406). Kind: definition. -/
abbrev stageModel : ℕ → FourModel LamL (D.a pr) :=
  stageSeq D.P D.dec (D.a pr) (D.G pr) (D.RM pr) (fun s _ => D.x s) (D.lamM pr)

/-- **The inner limit over `Λ_{(2)}`** of the retained stage models (tex 4444–4448).
Kind: definition. -/
def limit2 : FourModel LambdaTwo (D.a pr) :=
  (limitModel (D.stageModel pr) D.U).map (algebraMap Lambda LambdaTwo)

end RetainedInstanceData

/-- **The remaining claims of the text on the retained limit model** (tex 4767–4772, 2765–2777,
4928–4934), each a statement about the derived model `D.limit2 pr`:

* `resH0` (tex 4767–4772): the residual `H⁰` of the limit model over `Λ_{(2)}` vanishes (`d⁰`
  has a residual left inverse). The stage residual ranks do not give this: residually at a
  finite stage `h⁰ = dim E[2] = 2` (`riCx` has `E[2]` rational); the vanishing is generic, after
  inverting `t`, from the moving character `(1 + t)^ξ`;
* `resH3` (tex 2765–2777): the residual `H³` vanishes (the dual statement, by Lemma
  `ex:arith-conjugate-duality`);
* `notBdry` (tex 4928–4934): the limit class is not a boundary (the central value of the actual
  lifted cycle is nonzero).

Kind: definition (a proposition; NOT proved here). -/
structure RetainedClaims {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} {r : RingInstance W}
    (pr : RIPrints) (D : RetainedInstanceData W r) : Prop where
  resH0 : ResLeftInv (D.limit2 pr).d0
  resH3 : ResRightInv (D.limit2 pr).d2
  notBdry : ∀ y, (D.limit2 pr).z ≠ (D.limit2 pr).d0 *ᵥ y

namespace RetainedInstanceData

variable {W} {r : RingInstance W} (pr : RIPrints) (D : RetainedInstanceData W r)

/-- **`InstanceData` from the retained data** (tex 4391–4451, 4927–4940): the retained models,
ranks and stage set of Lemma 9.1, the genuine stage class, the transported functional, and
`euler` PROVED; the residual vanishing and the non-boundary class from the claims.
Kind: definition. -/
def toInstanceData (hc : RetainedClaims pr D) : InstanceData W r where
  P := D.P
  dec := D.dec
  U := D.U
  hU := D.hU
  a := D.a pr
  G := D.G pr
  hG := D.hG pr
  RM := D.RM pr
  x := fun s _ => D.x s
  hx := fun s _ => D.hx s
  lam := D.lamM pr
  hlam := D.lamM_closed pr
  resH0 := hc.resH0
  resH3 := hc.resH3
  euler := D.euler pr
  notBdry := hc.notBdry

/-- The model data of the derived `InstanceData` are the retained ones (definitional).
Kind: PROVED. -/
theorem toInstanceData_RM (hc : RetainedClaims pr D) :
    (D.toInstanceData pr hc).RM = D.RM pr ∧ (D.toInstanceData pr hc).a = D.a pr ∧
      (D.toInstanceData pr hc).G = D.G pr ∧ (D.toInstanceData pr hc).lam = D.lamM pr :=
  ⟨rfl, rfl, rfl, rfl⟩

end RetainedInstanceData

/-- **The ring-instance package from retained data** (tex 2403–2446, 4909–4972): at every ring
instance the retained data, the remaining claims, and generic corank one of the derived minimal
completed model (tex 4931–4934; a statement, NOT proved here). Kind: definition (data). -/
structure RetainedPackage (pr : RIPrints) : Type 1 where
  D : ∀ r : RingInstance W, RetainedInstanceData W r
  claims : ∀ r, RetainedClaims pr (D r)
  corank : ∀ r, ((D r).toInstanceData pr (claims r)).reductionHyp.GenericCorankOne

/-- The package of `MsEq35/Package.lean` from a retained package. Kind: definition. -/
def RetainedPackage.toPackage {pr : RIPrints} (Q : RetainedPackage W pr) :
    RingInstancePackage W where
  inst r := ⟨(Q.D r).toInstanceData pr (Q.claims r), Q.corank r⟩

/-- **(3.5) from a retained package and the stagewise inputs** (tex 2441–2446, 4909–5202).
Kind: PROVED (from the inputs). -/
theorem eq35Target_of_retainedPackage {pr : RIPrints} (Q : RetainedPackage W pr)
    (hin : ZInQ.Contrib.OneProof.MsRetarget.Eq35StagewiseInputs Q.toPackage) : Eq35Target W :=
  ZInQ.Contrib.OneProof.MsRetarget.Eq35LeafStagewise.toTarget ⟨Q.toPackage, hin⟩

end Data

end ZInQ.Contrib.OneProof.Ms2Retained
