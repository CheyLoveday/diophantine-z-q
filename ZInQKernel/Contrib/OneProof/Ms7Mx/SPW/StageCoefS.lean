import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.StageCoef

/-!
# The stage coefficients inflated from a smaller support (S2-chain, lane a3-iii)

Manuscript `diophantine_zq.tex`: `A_s(1)` (tex 2800) over `G_{K,S}` when the roots of unity are
taken in `K_{S₀}` for a smaller support `S₀ ⊆ S` (the staged frame's `tateDS`, an inflation along
`S₀ ⊆ S`, tex 3455–3463, 4142–4166); the global trace (tex 3750–3752, 3820–3831, 3980–3981).

Lane a1-T's `stageConeInput` is stated for `A_s(1)` inflated along `S ⊆ S`. The chain frame
inflates along `P.hS s : P.S₀ s ⊆ P.S s`. Only the Galois equivariance of the Frobenius pairing
depends on the inflation; it is replaced here by the compatibility of the cyclotomic character with
inflation (`hcyc`). Everything else is a1-T's, reused:

* `stMS h s hμ₀` (abbreviation): `InflMod h (Tate1 (S := S₀) (Acoef s) hμ₀)`;
* `stBetaS`, `stBetaS_smul`, `stBetaS_balanced`, `stBetaS_bij_left/right`: the Frobenius pairing
  into `μ_{2^s}` over `G_{K,S}`;
* **`stageCoefPTS`** (definition): `PoitouTateH2Tail` at `M = stMS`, as a1-T's `stageCoefPT`;
* `stageCoefH3S` (PROVED): `H³(G_S, stMS) = 0` on cycles (`MilneGlobalDimensionTwo`);
* **`stageConeInputS`** (definition): the cone trace input, as a1-T's `stageConeInput`.

Inputs: the counted `PoitouTateH2Tail` and `MilneGlobalDimensionTwo`. Instances: local only.
Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.Wiring (StageRing)
open ZInQ.Manuscript.RC.Limits (stageIdeal stageEquiv)
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.FibreDuality
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.OneProof.Ms7Mx.E6

attribute [local instance] stN_openKer stNModule stN_smulComm

section CoefS

variable {K : Type} [Field K] [NumberField K] {S₀ S : Set (HeightOneSpectrum (𝓞 K))}
  (h : S₀ ⊆ S) (s : ℕ) (hμ₀ : HasRootsOfUnity K S₀ (2 ^ s)) (hμ : HasRootsOfUnity K S (2 ^ s))

/-- **`A_s(1)` over `G_{K,S}`, inflated along `S₀ ⊆ S`** (the staged frame's `tateDS`). -/
abbrev stMS : Type := InflMod h (Tate1 (S := S₀) (Acoef s) hμ₀)

/-- The stage ring acts through `stageEquiv` (as the staged frame's `tateDSModule`). -/
abbrev stMSModule : Module (StageRing s) (stMS h s hμ₀) :=
  Module.compHom _ (stageEquiv s).toRingHom

attribute [local instance] stMSModule

/-- The Galois action commutes with the stage ring. PROVED. -/
theorem stMS_smulComm : SMulCommClass (GKS K S) (StageRing s) (stMS h s hμ₀) :=
  ⟨fun g c m => smul_comm g (stageEquiv s c) m⟩

attribute [local instance] stMS_smulComm

/-- The stage ring acts continuously (discrete module). PROVED. -/
theorem stMS_contConstSMul : ContinuousConstSMul (StageRing s) (stMS h s hμ₀) :=
  ⟨fun _ => continuous_of_discreteTopology⟩

attribute [local instance] stMS_contConstSMul

/-- **The Frobenius pairing** `A_s(1) × A_s → μ_{2^s}`, `(m, b) ↦ t(m b)`, over `G_{K,S}`. -/
def stBetaS (hs : 0 < s) : stMS h s hμ₀ →+ stN K S s →+ CharMod (ZMod (2 ^ s)) (cycS hμ) where
  toFun m :=
    { toFun := fun b => (show ZMod (2 ^ s) from
        frobT s hs ((show Acoef s from m) * (show Acoef s from b)))
      map_zero' := by
        change frobT s hs ((show Acoef s from m) * 0) = 0
        rw [mul_zero, map_zero]
      map_add' := fun b b' => by
        change frobT s hs ((show Acoef s from m) * ((show Acoef s from b) + (show Acoef s from b'))) =
          frobT s hs ((show Acoef s from m) * (show Acoef s from b)) +
            frobT s hs ((show Acoef s from m) * (show Acoef s from b'))
        rw [mul_add, map_add] }
  map_zero' := by
    ext b
    change frobT s hs (0 * (show Acoef s from b)) = 0
    rw [zero_mul, map_zero]
  map_add' m m' := by
    ext b
    change frobT s hs (((show Acoef s from m) + (show Acoef s from m')) * (show Acoef s from b)) =
      frobT s hs ((show Acoef s from m) * (show Acoef s from b)) +
        frobT s hs ((show Acoef s from m') * (show Acoef s from b))
    rw [add_mul, map_add]

/-- **The Frobenius pairing is Galois-equivariant into `μ_{2^s}`**, given the compatibility of the
cyclotomic character with the inflation `S₀ ⊆ S`. PROVED. -/
theorem stBetaS_smul (hcyc : ∀ g : GKS K S, cycS hμ₀ (inflMap K h g) = cycS hμ g) (hs : 0 < s)
    (g : GKS K S) (m : stMS h s hμ₀) (b : stN K S s) :
    stBetaS h s hμ₀ hμ hs (g • m) (g • b) = g • stBetaS h s hμ₀ hμ hs m b := by
  rw [stN_triv]
  change frobT s hs ((((cycA (Acoef s) hμ₀ (inflMap K h g)) : (Acoef s)ˣ) :
      Acoef s) * (show Acoef s from m) * (show Acoef s from b)) =
    ((cycS hμ g : (ZMod (2 ^ s))ˣ) : ZMod (2 ^ s)) *
      frobT s hs ((show Acoef s from m) * (show Acoef s from b))
  rw [mul_assoc]
  change frobT s hs (algebraMap (ZMod (2 ^ s)) (Acoef s) ((cycS hμ₀ (inflMap K h g) :
      (ZMod (2 ^ s))ˣ) : ZMod (2 ^ s)) * _) = _
  rw [hcyc g, ← Algebra.smul_def, map_smul, smul_eq_mul]

/-- The Frobenius pairing is balanced over the stage ring. PROVED. -/
theorem stBetaS_balanced (hs : 0 < s) (r : StageRing s) (m : stMS h s hμ₀) (b : stN K S s) :
    stBetaS h s hμ₀ hμ hs (r • m) b = stBetaS h s hμ₀ hμ hs m (r • b) := by
  change frobT s hs ((stageEquiv s r) * (show Acoef s from m) * (show Acoef s from b)) =
    frobT s hs ((show Acoef s from m) * ((stageEquiv s r) * (show Acoef s from b)))
  rw [mul_assoc, mul_left_comm]

/-- The left bijectivity hypothesis of the Poitou–Tate row. PROVED. -/
theorem stBetaS_bij_left (hs : 0 < s) :
    Function.Bijective (fun m : stMS h s hμ₀ =>
      (CharMod.equiv (ZMod (2 ^ s)) (cycS hμ)).toAddEquiv.toAddMonoidHom.comp
        (stBetaS h s hμ₀ hμ hs m)) :=
  frobAdj_bijective s hs

/-- The right bijectivity hypothesis of the Poitou–Tate row. PROVED. -/
theorem stBetaS_bij_right (hs : 0 < s) :
    Function.Bijective (fun b : stN K S s =>
      (CharMod.equiv (ZMod (2 ^ s)) (cycS hμ)).toAddEquiv.toAddMonoidHom.comp
        ((stBetaS h s hμ₀ hμ hs).flip b)) := by
  have e : (fun b : stN K S s =>
      (CharMod.equiv (ZMod (2 ^ s)) (cycS hμ)).toAddEquiv.toAddMonoidHom.comp
        ((stBetaS h s hμ₀ hμ hs).flip b)) = fun b => frobAdj s hs b := by
    funext b
    ext m
    exact congrArg (frobT s hs) (mul_comm _ _)
  rw [e]
  exact frobAdj_bijective s hs

variable [HasTwoPowerRoots K S]

variable (K S) in
/-- **The Poitou–Tate data for the inflated stage coefficients** (definition): as a1-T's
`stageCoefPT`, at `M = stMS`. -/
def stageCoefPTS (hcyc : ∀ g : GKS K S, cycS hμ₀ (inflMap K h g) = cycS hμ g)
    (hPT : PoitouTateH2Tail) (hK : IsTotallyComplex K) (hS : S.Finite)
    (h2 : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S) (hs : 0 < s) :
    PTLam K S (fun v : Places K S => v.1) (StageRing s) (stMS h s hμ₀) (stN K S s) s :=
  have H := hPT K hK S hS h2 s (StageRing s) (stMS h s hμ₀) (stN K S s)
    (CharMod (ZMod (2 ^ s)) (cycS hμ)) (acoef_finite s) (acoef_finite s)
    (CharMod.equiv (ZMod (2 ^ s)) (cycS hμ)).toAddEquiv
    (fun g a => by
      rw [toZModPow_cyc2 s hμ g]
      rfl)
    (stBetaS h s hμ₀ hμ hs) (stBetaS_smul h s hμ₀ hμ hcyc hs) (stBetaS_balanced h s hμ₀ hμ hs)
    (stBetaS_bij_left h s hμ₀ hμ hs) (stBetaS_bij_right h s hμ₀ hμ hs)
  { lam := H.choose
    hsmul := H.choose_spec.2.1
    hexact := H.choose_spec.2.2.1
    hsurj := H.choose_spec.2.2.2
    Ψ := stPsi s hs
    hΨ := stPsi_bijective s hs
    hΨsmul := stPsi_smul s hs }

omit [HasTwoPowerRoots K S] in
/-- **`H³(G_S, A_s(1)) = 0` on cycles** for the inflated coefficients, from
`MilneGlobalDimensionTwo`. PROVED. -/
theorem stageCoefH3S (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (hK : IsTotallyComplex K) (hS : S.Finite)
    (h2 : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S) (hs : 0 < s)
    (a : (globalCx (StageRing s) (GKS K S) (stMS h s hμ₀)).X 3)
    (ha : (globalCx (StageRing s) (GKS K S) (stMS h s hμ₀)).d 3 4 rfl a = 0) :
    ∃ b : (globalCx (StageRing s) (GKS K S) (stMS h s hμ₀)).X 2,
      (globalCx (StageRing s) (GKS K S) (stMS h s hμ₀)).d 2 3 rfl b = a := by
  have hcard : ∀ v : HeightOneSpectrum (𝓞 K),
      ((Nat.card (stMS h s hμ₀) : ℕ) : 𝓞 K) ∈ v.asIdeal → v ∈ S := by
    intro v hv
    have e : Nat.card (stMS h s hμ₀) = 2 ^ (s * s) := natCard_acoef s hs
    rw [e, Nat.cast_pow, Nat.cast_ofNat] at hv
    exact h2 v (v.isPrime.mem_of_pow_mem _ hv)
  exact exists_coboundary_of_int
    (hGD K hK S hS (stMS h s hμ₀) (acoef_finite s) hcard 3 (by norm_num)) a ha

variable (K S) in
/-- **The cone trace input for the inflated stage coefficients** (definition), for the places of
any presentation in bijection with the places of `S` (as a1-T's `stageConeInput`). -/
def stageConeInputS (hcyc : ∀ g : GKS K S, cycS hμ₀ (inflMap K h g) = cycS hμ g)
    (hPT : PoitouTateH2Tail)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (hK : IsTotallyComplex K) (hS : S.Finite)
    (h2 : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S) (hs : 0 < s)
    {ι : Type} (pr : ι → HeightOneSpectrum (𝓞 K)) (hmem : ∀ w, pr w ∈ S)
    (hb : Function.Bijective (fun w => (⟨pr w, hmem w⟩ : Places K S))) :
    ConeTraceInput (resSS K S pr (StageRing s) (stMS h s hμ₀)) :=
  haveI : Finite (Places K S) := hS.to_subtype
  haveI : Finite ι := Finite.of_injective _ hb.1
  ((stageCoefPTS K S h s hμ₀ hμ hcyc hPT hK hS h2 hs).reindex hmem hb).coneTraceInput
    (stageCoefH3S h s hμ₀ hGD hK hS h2 hs)

end CoefS

end ZInQ.Contrib.OneProof.Ms7Mx.SPW
