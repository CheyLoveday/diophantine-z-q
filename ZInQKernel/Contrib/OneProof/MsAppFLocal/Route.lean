import ZInQKernel.Contrib.OneProof.MsAppFLocal.Source

/-!
# The App F realization from the constructed local components

`principalInputsLeaf_of_ms` proves the per-source leaf `PrincipalInputsLeaf` of the
realization producer, and `scopedRealizations_of_ms` the scoped realizations, from:

* the constructed local components `msComponent` (no input; `ν₁(q) = a_q / q` is built in, so
  the Whittaker normalization holds by construction);
* their Whittaker normalization and the interchange of inducing characters (proved,
  `msComponent_whittaker`, `msComponent_interchange`);
* the leaves `MsPrintedLeaves`, stated at the constructed components: Casselman's Theorem 1
  and his oldspace dimension (PRINT, each in the form of its print), and the Carayol leaf
  `CarayolThmALeaf` at `msComponent`, which is GLUE: Carayol's Théorème A together with the
  identification of the local component of the source with `msComponent`;
* Miyake's absolute value of `a_q` (`MiyakeThm4617`, PRINT).

The route goes through `ramifiedPrincipalInputsAt_of_components` directly rather than
through `LocalComponents`: the components are built from the moving and unary character
facts of the row, which `PrincipalInputsLeaf` supplies and `LocalComponents` does not.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.MsAppFLocal

open ZInQ.Manuscript AddressGenuine AuxInputs Wiring EvenBudget EvenJoin EvenExpansion
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Odd ZInQ.Manuscript.RC.EvenAuxFaithful
open O12 O12Local BlocksPerU ThetaCoeff Matrix
open ZInQ.Contrib.CloudB3RC53
open IsDedekindDomain NumberField
open ZInQ.Manuscript.RC.AppFRealization

variable {ℓ : ℕ} {W : WData ℓ} {C : CentralNormalization (Ecurve ℓ)}
variable {τ : SqClass (conductor W.S)}
variable (hS : SupportSpec W)

/-- **The leaves at the constructed components**, at every component `msComponent` of one
source with scoped data. PRINT: Casselman, Math. Ann. 201 (1973), Theorem 1, pp. 302–306, the
Corollary on p. 306 and Theorem 4 on p. 313. GLUE: the Carayol leaf `CarayolThmALeaf` at
`msComponent`, i.e. Carayol, Ann. Sci. ENS 19 (1986), Théorème A, pp. 409–411 (UNREAD), together
with the identification of the local component of the source with `msComponent` (whose
`ν₁(q) = a_q / q` is fixed by construction). -/
def MsPrintedLeaves (Q : EvenSource W C τ) (S : ScopedSource Q)
    (htwo : (2 : 𝓞 S.F) ∈ S.v.asIdeal) (hCarayol : CarayolRefold.CarayolThmAFrob)
    (hMiy : MiyakeThm4617) : Prop :=
  ∀ (U : Finset ℕ) (hU : ∀ p ∈ U, (evenTypes W.S hS.1).Good p),
    letI : NeZero (movingLevel Q U) := ⟨movingLevel_ne (P := Q) (hS := hS) hU⟩
    ∀ (A : ∀ b : EvenBlock U, CuspBlockExpansion (evenBlockLevel Q b)
        (evenBlockSeries Q hS S.i b))
      (hB : IsMovingCharacter Q U (A none).χ)
      (hJ : ∀ j : ↥(subscripts U), IsUnaryCharacter Q S.i j.val (A (some j)).χ)
      (D : PlacedCuspLists A (evenBlockLevel_dvd (P := Q)) S.v) (q : ℕ) (hq : q ∈ U),
      letI : Fact q.Prime := ⟨(hU q hq).1⟩
      ∀ (s : RowSources A) (hs : q ∣ s.val.level),
        (∀ r : (FixedField D.w)ˣ, D.κ (r : FixedField D.w) = (Real.sqrt (q : ℝ) : ℂ) →
          (msComponent D hU hB hJ hq hMiy s hs).CasselmanThm1Leaf (halfModulusOfRoot q r)) ∧
        (msComponent D hU hB hJ hq hMiy s hs).CasselmanOldspaceLeaf ∧
        ∀ (Qp : LocalPair q) (r : (FixedField D.w)ˣ),
          D.κ (r : FixedField D.w) = (Real.sqrt (q : ℝ) : ℂ) →
          (msComponent D hU hB hJ hq hMiy s hs).CarayolThmALeaf
            ((D.attachmentsOfCarayol (T := evenTypes W.S hS.1) oldNewIndependenceWeightTwo_proved
              htwo hCarayol) s).ρ
            (localWeilReciprocity Qp) (halfModulusOfRoot q r)

/-- **The per-source leaf of the producer from the constructed local components.** -/
theorem principalInputsLeaf_of_ms (Q : EvenSource W C τ) (S : ScopedSource Q)
    (htwo : (2 : 𝓞 S.F) ∈ S.v.asIdeal) (hCarayol : CarayolRefold.CarayolThmAFrob)
    (hMiy : MiyakeThm4617) (hL : MsPrintedLeaves hS Q S htwo hCarayol hMiy) :
    PrincipalInputsLeaf hS Q S htwo hCarayol := by
  intro U hU A hB hJ D _ q hq Qp r hr
  let : NeZero (movingLevel Q U) := ⟨movingLevel_ne (P := Q) (hS := hS) hU⟩
  let : Fact q.Prime := ⟨(hU q hq).1⟩
  exact ramifiedPrincipalInputsAt_of_components D oldNewIndependenceWeightTwo_proved
    (D.attachmentsOfCarayol oldNewIndependenceWeightTwo_proved htwo hCarayol) hU hB hJ hq
    (localWeilReciprocity Qp) (halfModulusOfRoot q r)
    (fun s hs => msComponent D hU hB hJ hq hMiy s hs)
    (fun s hs => msComponent_whittaker D hU hB hJ hq hMiy s hs)
    (fun s hs => (hL U hU A hB hJ D q hq s hs).1 r hr)
    (fun s hs => (hL U hU A hB hJ D q hq s hs).2.1)
    (fun s hs => msComponent_interchange D hU hB hJ hq hMiy s hs r hr)
    (fun s hs => (hL U hU A hB hJ D q hq s hs).2.2 Qp r hr)

/-- **`ScopedRealizations` from the constructed local components**, Carayol's leaf
`CarayolThmAFrob`, Miyake's leaf and the printed leaves at the components. -/
theorem scopedRealizations_of_ms (P : SourceFamily W C)
    (hO : ∀ τ h, EvenPlace.PhaseOrigin (P τ h).phaseData)
    (hCarayol : CarayolRefold.CarayolThmAFrob) (hMiy : MiyakeThm4617)
    (hL : ∀ τ h, MsPrintedLeaves hS (P τ h) (scopedOfOrigin hS P hO τ h)
      (origin_two hS (P τ h) (hO τ h)) hCarayol hMiy) :
    ScopedRealizations hS (scopedOfOrigin hS P hO) :=
  scopedRealizations_of_principal hS P hO hCarayol fun τ h =>
    principalInputsLeaf_of_ms hS (P τ h) _ _ hCarayol hMiy (hL τ h)

/-- **`PreparedScopedRealizations` from the constructed local components**, with the
printed leaves only at the prepared reference sources. -/
theorem preparedScopedRealizations_of_ms (P : SourceFamily W C)
    (hO : ∀ τ h, EvenPlace.PhaseOrigin (P τ h).phaseData)
    (hCarayol : CarayolRefold.CarayolThmAFrob) (hMiy : MiyakeThm4617)
    (hL : ∀ τ h, PreparedType W (evenTypes W.S hS.1) τ →
      MsPrintedLeaves hS (P τ h) (scopedOfOrigin hS P hO τ h)
        (origin_two hS (P τ h) (hO τ h)) hCarayol hMiy) :
    PreparedScopedRealizations hS ((scopedOfOrigin hS P hO).toPrepared hS) :=
  preparedScopedRealizations_of_principal hS P hO hCarayol fun τ h hp =>
    principalInputsLeaf_of_ms hS (P τ h) _ _ hCarayol hMiy (hL τ h hp)

end ZInQ.Manuscript.RC.MsAppFLocal
