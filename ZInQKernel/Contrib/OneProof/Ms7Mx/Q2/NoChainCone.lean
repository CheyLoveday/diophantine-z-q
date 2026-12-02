import ZInQKernel.Contrib.OneProof.Ms7Mx.Q2.IotaPrime
import ZInQKernel.Contrib.OneProof.Ms7Mx.Q2.MatrixBound
import ZInQKernel.Contrib.OneProof.Ms7Mx.Q2.NoChainIota

/-!
# Q2′, part 26: the stage inputs of `nc_centralKummerDims` (piece CP4b3a)

Lemma 8.8 (M: tex 3470–3530, 5315–5353). At the no-chain presentation `N` the stage comparisons
are `ι′ₛ` at `s = s' + 1` (`ncStage`) and zero at `s = 0` (`ncIotaP`); the homology of the stage
cones is killed by `2^{2(e + c_E)}` (`ncConeH`), from the PRINT `NekovarProp788ii` and the rows
`StageRowsAt` at the retained stages (R-K; R-h with `2^e`; R-mov, `FrobDetRow`,
`MovingTraceBound` with `c_E`). Kinds: definitions and PROVED; rows and PRINT are hypotheses.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.Q2

open NumberField IsDedekindDomain
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx GHom selCx)
open ZInQ.Manuscript.RC.SelmerComplex (GKS Places NekovarProp788ii)
open ZInQ.Manuscript.RC.CoefModules (KS FullTorsion IsOpenKer acoefTop acoefTop_discrete)
open ZInQ.Manuscript.RC.TwistDictionary (twistK)
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Manuscript.RC.Wiring (stageCompModule placesTwoN TateCoef)
open ZInQ.Manuscript.RC.KummerMaps (isElliptic_localTwist ne_zero_of_sqrt)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion levTop continuousSMul_lev)
open ZInQ.Manuscript.RC.BaseZeroLimit (twoAdicStage)
open ZInQ.Manuscript.RC53Assist.CentralKummer (tateKummerSelData)
open ZInQ.Contrib.OneProof.MsHeegnerStages (Rz bcCx fib0)
open ZInQ.Contrib.OneProof.Ms7E9 (NoChainPres cx0 placeE famXE famEUE)
open ZInQ.Contrib.CloudB3E2.NormCochain (alphaStage alphaShap PsiTrivialAt2N
  isLocallyQuadAt_stage)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open scoped PowerSeries.WithPiTopology

/-- Over `Rz 0 = 0` every chain map is bounded. PROVED. -/
theorem ghomBound_rz_zero {A B : GCx (Rz 0)} (f : GHom A B) (μ : Rz 0) : GHomBound f μ := by
  have : Subsingleton (Rz 0) := Ideal.Quotient.subsingleton_iff.2 (by simp [twoAdicStage])
  have e : ∀ {M : Type} [AddCommGroup M] [Module (Rz 0) M] (a b : M), a = b :=
    fun a b => (Module.subsingleton (Rz 0) _).elim a b
  exact ⟨fun _ _ _ _ _ _ => ⟨0, e _ _⟩, fun _ _ _ _ _ => ⟨0, 0, e _ _, e _ _⟩⟩

section Rows

variable {K : Type} [Field K] [NumberField K] {S S₀ : Set (HeightOneSpectrum (𝓞 K))}
  (hS : S ⊆ S₀) (E : WeierstrassCurve K) [E.IsElliptic] (s : ℕ) [NeZero s] (sh : KS K S₀)
  {h : K} (hsh : sh ^ 2 = algebraMap K (KS K S₀) h) (hsh0 : sh ≠ 0)
  (hFullE : FullTorsion K S₀ E (2 ^ s)) [TopologicalSpace (Acoef s)] [DiscreteTopology (Acoef s)]
  {Δ : Type} [CommGroup Δ] [Finite Δ] (π : GKS K S₀ →* Δ) (ψ : Δ →* (Acoef s)ˣ)
  [IsOpenKer (alphaShap sh hsh hsh0 π)] [IsOpenKer (alphaStage s sh hsh hsh0 π ψ)]
  (P : Set (HeightOneSpectrum (𝓞 K))) (hΨ : PsiTrivialAt2N s π ψ P)
  [(twistK E h).IsElliptic] (hFullW : ∀ n : ℕ, FullTorsion K S (twistK E h) (2 ^ n))

attribute [local instance] fibAlgebra stageCompModule
  ZInQ.Manuscript.RC.Wiring.stageComp_smulCommClass ZInQ.Contrib.CloudB3E2.NormCochain.stageIsoA
attribute [local instance] levTop continuousSMul_lev levRz levRz_smulCommClass

open scoped Classical in
/-- **The rows at one stage** (CP4b2 README §3): R-K above `P`, R-h at `S ∖ P` (`2^e`), and
R-mov, the Frobenius determinant identity and `MovingTraceBound` at the new places (`c_E`). -/
structure StageRowsAt (e c_E : ℕ) : Prop where
  rk : ∀ (v : Places K S) (hP : v.1 ∈ P),
    haveI := isElliptic_localTwist E (ne_zero_of_sqrt sh hsh hsh0) v.1
    GHomBound (muV E s sh hsh hsh0 hFullE π ψ hFullW ⟨v.1, hS v.2⟩
      (isLocallyQuadAt_stage s sh hsh hsh0 π ψ hΨ v.1 hP)) 1
  rh : ∀ v : Places K S, v.1 ∉ P → ConeBound (kumOld hS E s hFullW v) ((2 : Rz s) ^ e)
  rmov : RmovRow hS E s (h := h)
  fd : FrobDetRow (S := S) (S₀ := S₀) (twistK E h)
  mtb : MovingTraceBound (S := S) (S₀ := S₀) (twistK E h) c_E

end Rows

section NoChain

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)}
  {D : ZInQ.Manuscript.RC.RCData ℓ} {F : ZInQ.Manuscript.RC.Family}
  {x : ZInQ.Manuscript.RC.Addr F.b}
  {Ψ : ZInQ.Manuscript.RC.Wiring.FamilyMovingCharacter C.K ℓ F.Q} (N : NoChainPres C D F x Ψ)
  (hfin : ∀ s, Fintype (Places C.K (N.S₀ s))) {S : Set (HeightOneSpectrum (𝓞 C.K))}
  [(twistK ((Ecurve ℓ).baseChange C.K) (F.h x : C.K)).IsElliptic]
  (hFull : ∀ n : ℕ, FullTorsion C.K S (twistK ((Ecurve ℓ).baseChange C.K) (F.h x : C.K)) (2 ^ n))
  (hS : ∀ s, S ⊆ N.S₀ s) (hPS : placesTwoN C.K ℓ ⊆ S) (v₀ : HeightOneSpectrum (𝓞 C.K))

/-- **The stage comparison `ι′ₛ` of the no-chain slots at `s = s' + 1`.** Definition. -/
def ncStage (s' : ℕ) : GHom (bcCx (Rz (s' + 1)) (selCx (tateKummerSelData S
      (twistK ((Ecurve ℓ).baseChange C.K) (F.h x : C.K)) hFull)))
    (ZInQ.Contrib.OneProof.MsHeegnerStages.GCx.baseChange (fib0 (s' + 1)) (cx0 N (s' + 1))) :=
  letI := acoefTop (s' + 1)
  haveI := acoefTop_discrete (s' + 1)
  haveI := hfin (s' + 1)
  iotaPrime (hS (s' + 1)) ((Ecurve ℓ).baseChange C.K) (s' + 1) (N.sh (s' + 1)) (N.hs (s' + 1))
    (N.hs0 (s' + 1)) (HasFullTwoTorsion.full (s' + 1)) (N.ξ (s' + 1)) (N.ψf (s' + 1) (s' + 1))
    (placesTwoN C.K ℓ) (N.hΨ (s' + 1) (s' + 1)) hFull v₀
    (fun g => by
      rw [N.hψf (s' + 1)]
      exact acoefConst_alphaStage_expU (s' + 1) _ (N.sh (s' + 1)) (N.hs (s' + 1))
        (N.hs0 (s' + 1)) (N.ξ (s' + 1)) g)
    (placeE N (s' + 1)) (famXE N (s' + 1) (s' + 1)) (famEUE N (s' + 1) (s' + 1)) hPS

/-- **The `StageMaps` input of `nc_centralKummerDims`** (`ncStage`; zero at `s = 0`). Definition. -/
def ncIotaP (Gs : Set ℕ) :
    StageMaps S (twistK ((Ecurve ℓ).baseChange C.K) (F.h x : C.K)) hFull (fun s => cx0 N s) Gs where
  ι s _ := match s with
    | 0 => ZInQ.Contrib.CloudB3RC53.SelmerDuality.zeroGHom _ _
    | s' + 1 => ncStage N (hfin := hfin) (hFull := hFull) (hS := hS) (hPS := hPS) (v₀ := v₀) s'

/-- **The `StageConeH` input of `nc_centralKummerDims`**, `b = 2(e + c_E)`, from the PRINT, the
rows at the retained stages and `StageFibreMatch`. Definition. -/
def ncConeH [IsTotallyComplex C.K] [Fintype (Places C.K S)] {Gs m0 m1 m2 st hP T0 T1 T2}
    (Fm : StageFibreMatch (m0 := m0) (m1 := m1) (m2 := m2) (G := Gs) st T0 T1 T2)
    (hR : NekovarProp788ii C.K) (e c_E : ℕ)
    (hrows : ∀ s', s' + 1 ∈ Gs → letI := acoefTop (s' + 1); haveI := acoefTop_discrete (s' + 1)
      StageRowsAt (hS (s' + 1)) ((Ecurve ℓ).baseChange C.K) (s' + 1) (N.sh (s' + 1))
        (N.hs (s' + 1)) (N.hs0 (s' + 1)) (HasFullTwoTorsion.full (s' + 1)) (N.ξ (s' + 1))
        (N.ψf (s' + 1) (s' + 1)) (placesTwoN C.K ℓ) (N.hΨ (s' + 1) (s' + 1)) hFull e c_E) :
    StageConeH st (ncIotaP N (hfin := hfin) (hFull := hFull) (hS := hS) (hPS := hPS) (v₀ := v₀)
      Gs) hP T0 T1 T2 (2 * (e + c_E)) :=
  stageConeH_of_bound st _ hP T0 T1 T2 Fm _ (fun _ _ => 2 ^ (e + c_E))
    (fun _ _ => ⟨1, by simp only [mul_one, ← pow_add, two_mul]⟩) fun s hs => by
      cases s with
      | zero => exact ghomBound_rz_zero _ _
      | succ s' =>
        let _ := acoefTop (s' + 1)
        have _ := acoefTop_discrete (s' + 1)
        let _ := hfin (s' + 1)
        have Z := hrows s' hs
        show GHomBound (ncStage N (hfin := hfin) (hFull := hFull) (hS := hS) (hPS := hPS)
          (v₀ := v₀) s') (Ideal.Quotient.mk _ (2 ^ (e + c_E)))
        rw [map_pow, map_ofNat]
        exact iotaPrime_bound _ _ _ _ _ _ _ _ _ _ _ _ v₀ _ _ _ _ hR (Set.toFinite S)
          (Set.toFinite _) (fun v hv => hPS (show ((2 * _ : ℕ) : 𝓞 C.K) ∈ v.asIdeal by
            rw [Nat.cast_mul, Nat.cast_ofNat]; exact Ideal.mul_mem_right _ _ hv)) hPS _
          (coneBound_fCond _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
            (thetaLoc_bijective _ _ _ _ _ _ _ _ _ _ v₀ _) hPS _ Z.rk
            (fun v hv => (Z.rh v hv).of_dvd (pow_dvd_pow 2 (Nat.le_add_right e c_E)))
            (fun q => (coneBound_urInfl_of_rows _ _ _ c_E Z.rmov Z.fd Z.mtb q).of_dvd
              (pow_dvd_pow 2 (Nat.le_add_left c_E e))))

end NoChain

end ZInQ.Contrib.OneProof.Ms7Mx.Q2
