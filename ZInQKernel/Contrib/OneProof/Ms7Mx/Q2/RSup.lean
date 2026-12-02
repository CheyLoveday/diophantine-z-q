import ZInQKernel.Contrib.OneProof.Ms7Mx.Q2.Transfers

/-!
# Q2′, part 19: the support change at level `s` (piece CP4b2)

Lemma 8.8 (M: tex 3483–3498). The stage comparison passes through the genuine support change
`C_f(G_{K,S}, E[2^s]; Δ) → C_f(G_{K,S'}, E[2^s]; Δ ∪ ur)` over `ℤ/2^s`, a quasi-isomorphism by
row R-sup (`NekovarProp788ii`, Nekovář 7.8.8(ii) pp. 186–187; a reader's fidelity notes F1–F3:
F1 the printed "(0, inf)" is read as `(res, −inf)`, F2 Nekovář's `Spec(K_v)`
is read as `K_v^h`, F3 the étale–Galois comparison 9.2.1 enters through ADT II.2.9).

* `rz_finite`, `rz_nontrivial`, `rz_isLocalRing`, `rz_selfInjective` (PROVED): `ℤ₂/2^s`
  (`s ≠ 0`) is a finite self-injective local ring (Frobenius form `x ↦ x/2^s ∈ ℚ/ℤ`).
* `nekovarFiniteSetting_rz` (PROVED): the finite standing hypotheses of Nekovář §5–§7 for
  `R = ℤ₂/2^s`, `p = 2`, given `S` finite, containing the places above `2`, `K` totally complex.
* **`levSupport_bound`** (PROVED from R-sup): the genuine support change with coefficients
  `E(K_S)[2^s]` and unramified conditions at the new places is a cohomology isomorphism
  (`GHomBound … 1`).

Kinds: PROVED; the PRINT `NekovarProp788ii` is a hypothesis of `levSupport_bound`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.Q2

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex (GKS NekovarFiniteSetting NekovarProp788ii
  galoisSupportDataUr supportChange_of_print_ur GaloisLocalConditions)
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (supportMap selfInjective_of_frobeniusForm)
open ZInQ.Contrib.OneProof.MsHeegnerStages (Rz)
open ZInQ.Manuscript.RC.BaseZeroLimit (twoAdicStage)
open ZInQ.Manuscript.RC.LambdaCoef (Lev levTop continuousSMul_lev)
open ZInQ.Manuscript.RC.CoefModules (FullTorsion)

/-! ### The coefficient ring `ℤ₂/2^s` -/

/-- `ℤ₂/2^s` is finite. PROVED. -/
theorem rz_finite (s : ℕ) : Finite (Rz s) :=
  Finite.of_equiv _ (rzEquiv s).symm.toEquiv

/-- `ℤ₂/2^s` is nontrivial for `s ≠ 0`. PROVED. -/
theorem rz_nontrivial (s : ℕ) [NeZero s] : Nontrivial (Rz s) := by
  have : Fact (1 < 2 ^ s) := ⟨Nat.one_lt_two_pow (NeZero.ne s)⟩
  exact (rzEquiv s).toEquiv.nontrivial

/-- `ℤ₂/2^s` is a local ring for `s ≠ 0`. PROVED. -/
theorem rz_isLocalRing (s : ℕ) [NeZero s] : IsLocalRing (Rz s) := by
  have := rz_nontrivial s
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk (twoAdicStage s))
    Ideal.Quotient.mk_surjective

attribute [local instance] rz_finite rz_isLocalRing

/-- **`ℤ₂/2^s` is self-injective**: `x ↦ x/2^s ∈ ℚ/ℤ` is a nondegenerate Frobenius form.
PROVED. -/
theorem rz_selfInjective (s : ℕ) : Module.Injective (Rz s) (Rz s) := by
  refine selfInjective_of_frobeniusForm
    ((ZMod.toRatAddCircle (2 ^ s)).comp (rzEquiv s).toRingHom.toAddMonoidHom) fun a ha => ?_
  have h1 := ha 1
  rw [mul_one] at h1
  have h2 : rzEquiv s a = 0 := (ZMod.toRatAddCircle_eq_zero (2 ^ s)).mp h1
  exact (map_eq_zero_iff (rzEquiv s) (rzEquiv s).injective).mp h2

/-- **The finite standing hypotheses of Nekovář §5–§7** for `R = ℤ₂/2^s` and `p = 2`.
PROVED. -/
theorem nekovarFiniteSetting_rz {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
    (S : Set (HeightOneSpectrum (𝓞 K))) (hfin : S.Finite)
    (h2 : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S) (s : ℕ) [NeZero s] :
    NekovarFiniteSetting K S 2 (Rz s) where
  prime := Nat.prime_two
  finite_S := hfin
  above_p v hv := h2 v (by exact_mod_cast hv)
  condP _ := inferInstance
  finite_R := rz_finite s
  nilpotent_p := ⟨s, by
    rw [Nat.cast_ofNat, show (2 : Rz s) = Ideal.Quotient.mk (twoAdicStage s) 2 from rfl, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)⟩
  selfInjective := rz_selfInjective s

/-! ### The genuine support change with coefficients `E(K_S)[2^s]` -/

attribute [local instance] levTop continuousSMul_lev levRz levRz_smulCommClass

/-- **Row R-sup at level `s`**: the genuine support change `S ⊆ S'` with coefficients
`E(K_S)[2^s]` (an `ℤ₂/2^s`-module), conditions `Δ` at `S` and the unramified conditions at the new
places is a cohomology isomorphism. PROVED from the PRINT `NekovarProp788ii`. -/
theorem levSupport_bound {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
    (hR : NekovarProp788ii K) {S S' : Set (HeightOneSpectrum (𝓞 K))} (hS : S ⊆ S')
    (hfin : S.Finite) (hS' : S'.Finite)
    (h2 : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S)
    (W : WeierstrassCurve K) (hFull : ∀ n : ℕ, FullTorsion K S W (2 ^ n)) (s : ℕ) [NeZero s]
    (Δ : GaloisLocalConditions K S (Rz s) (Lev K S W s)) :
    GHomBound (supportMap (galoisSupportDataUr K hS (Rz s) (Lev K S W s) Δ)) 1 := by
  have : Finite (Lev K S W s) := lev_finite (hFull s)
  exact ghomBound_of_quasiIso _
    (supportChange_of_print_ur K hR hS 2 (nekovarFiniteSetting_rz S hfin h2 s) hS' Δ)

end ZInQ.Contrib.OneProof.Ms7Mx.Q2
