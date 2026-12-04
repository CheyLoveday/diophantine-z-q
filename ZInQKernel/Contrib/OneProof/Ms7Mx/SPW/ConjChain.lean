import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.ConjSel

/-!
# A3, chain items: conjugation stability of the support and of the relaxed pairs

Manuscript `diophantine_zq.tex`: the conjugate datum `τ^*C` at a chain address permutes the places
of the support and swaps the two places `w_q, w̄_q = c(w_q)` above each split prime `q` of the chain
(tex 2794–2813, 3808–3810).

For a staged presentation `P` (in particular SV2's re-based `I.textPres`):

* `actualConj_kappa_kappa` (PROVED): the conjugation `κ` of an `ActualConj` is an involution;
* `trPlace_eq_conjPlace` (PROVED): main's `Q2.trPlace` is `conjPlace`;
* `conjPlace_mem_S₀` (PROVED): the support `S₀ s` is `conjPlace`-stable (from `(P.Cc s).hS`);
* `pl_true_eq_conjPlace`, `conjPlace_pl_true`, `conjPlace_pl` (PROVED): the relaxed pairs are
  swapped, `c(pl (i, b)) = pl (i, !b)` (from `P.places`).

Kind: PROVED.
-/

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.OneProof.Ms7Mx.Q2 (trPlace)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)

section Places

variable {K : Type} [Field K]

/-- **`Q2.trPlace` is `conjPlace`.** PROVED. -/
theorem trPlace_eq_conjPlace (κ : K ≃+* K) (v : HeightOneSpectrum (𝓞 K)) :
    trPlace κ v = conjPlace κ v := by
  ext1
  exact (Ideal.map_comap_of_equiv _).symm.trans rfl

variable [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}

/-- **The conjugation of an actual complex conjugation is an involution.** PROVED. -/
theorem actualConj_kappa_kappa (C : ActualConj K S) (x : K) : C.κ (C.κ x) = x :=
  (algebraMap K (AlgebraicClosure K)).injective (by rw [← C.hτ, ← C.hτ, C.hinv])

end Places

section Pres

variable {ℓ : ℕ} {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family} {x : Addr F.b}
  {Ψ : FamilyMovingCharacter C.K ℓ F.Q} (P : StagedPresentation C D F x Ψ)

/-- **The support is conjugation-stable** (tex 2794–2813). PROVED. -/
theorem conjPlace_mem_S₀ (s : ℕ) (v : HeightOneSpectrum (𝓞 C.K)) :
    conjPlace (P.Cc s).κ v ∈ P.S₀ s ↔ v ∈ P.S₀ s :=
  (mem_conjPlace_iff (P.Cc s).κ (P.S₀ s) (P.Cc s).hS v).symm

/-- The second place of a relaxed pair is the conjugate of the first. PROVED. -/
theorem pl_true_eq_conjPlace (s i : ℕ) (hi : i < P.ps.length) :
    P.pl (P.pidx i, true) = conjPlace (P.Cc s).κ (P.pl (P.pidx i, false)) :=
  (P.places s i hi).conj

/-- The first place of a relaxed pair is the conjugate of the second. PROVED. -/
theorem conjPlace_pl_true (s i : ℕ) (hi : i < P.ps.length) :
    conjPlace (P.Cc s).κ (P.pl (P.pidx i, true)) = P.pl (P.pidx i, false) := by
  rw [pl_true_eq_conjPlace P s i hi,
    conjPlace_conjPlace _ (actualConj_kappa_kappa (P.Cc s))]

/-- **The relaxed pairs are swapped by the conjugation**: `c(pl (i, b)) = pl (i, !b)`. PROVED. -/
theorem conjPlace_pl (s i : ℕ) (hi : i < P.ps.length) (b : Bool) :
    conjPlace (P.Cc s).κ (P.pl (P.pidx i, b)) = P.pl (P.pidx i, !b) := by
  cases b
  · exact (pl_true_eq_conjPlace P s i hi).symm
  · exact conjPlace_pl_true P s i hi

/-- The same through main's `Q2.trPlace`. PROVED. -/
theorem trPlace_pl (s i : ℕ) (hi : i < P.ps.length) (b : Bool) :
    trPlace (P.Cc s).κ (P.pl (P.pidx i, b)) = P.pl (P.pidx i, !b) := by
  rw [trPlace_eq_conjPlace]
  exact conjPlace_pl P s i hi b

end Pres

end ZInQ.Contrib.OneProof.Ms7Mx.SPW
