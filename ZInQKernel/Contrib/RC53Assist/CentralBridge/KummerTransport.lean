import ZInQKernel.Contrib.OneProof.Ms7Mx.Q2.TransportMain
import ZInQKernel.Contrib.OneProof.Ms7Mx.GE.FieldTransport

/-!
# The rank of the compact Kummer cohomology is a field invariant

Manuscript `diophantine_zq.tex`, the calibration rank (tex 3487–3510, 5208–5230): the coefficient
field of the class is presented both as `QuadraticField k` and as `C.K = quadField (sqrtQbar k)`.
Rank one of `H¹` of the compact Kummer complex, known over `QuadraticField k`, is needed over
`C.K`. Main's `Ms7Mx.Q2` transports the compact Kummer complex along any isomorphism of number
fields (`trHomologyEquiv`); this file packages that transport for the support `σ '' S` and records
the rank equality.

* `trPlacesRel_image` (PROVED): the support `trPlace σ '' S` is related to `S` under `σ`;
* `trTorsEquiv` (definition), **`fullTorsion_trans`** (PROVED): full `N`-torsion over `K_S` is
  transported along `σ` (main's `trPtS`);
* **`finrank_homology_trans`**, **`finrank_homology_trans_of_map_eq`** (PROVED): the `ℤ₂`-rank of
  every cohomology group of the compact Kummer complex is preserved, for the transported curve
  `W.map σ` or any curve equal to it;
* for a `ℚ`-algebra isomorphism `e` and the agreed support `placeEquiv e '' S`: `placeEquiv_eq_trPlace`
  (PROVED), **`fullTorsion_placeEquiv`**, **`finrank_compactKummer_homology_placeEquiv`** (PROVED).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Manuscript.RC53Assist.CentralBridge

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC53Assist.CentralKummer (compactKummerComplex)
open ZInQ.Manuscript.RC.CoefModules (FullTorsion)
open ZInQ.Manuscript.RC.LambdaCoef (Pt)
open ZInQ.Contrib.OneProof.Ms7Mx.Q2 (TrPlacesRel trPlace trPlace_eq_of_asIdeal trPtS
  trPtS_injective trPtS_surjective trPtS_mem_tors trHomologyEquiv trTau trTau_alg trBase_map)
open ZInQ.Contrib.OneProof.Ms7Mx.GE (placeEquiv)

/-! ### The support under `σ` -/

section Support

variable {K₁ K₂ : Type} [Field K₁] [Field K₂] (σ : K₁ ≃+* K₂)

/-- **The image support is related to the support** (PROVED). -/
theorem trPlacesRel_image (S : Set (HeightOneSpectrum (𝓞 K₁))) :
    TrPlacesRel σ S (trPlace σ '' S) := by
  intro v w h
  rw [trPlace_eq_of_asIdeal σ h]
  constructor
  · intro hv
    exact ⟨v, hv, rfl⟩
  · rintro ⟨v', hv', he⟩
    rwa [(trPlace σ).injective he] at hv'

end Support

/-! ### Full torsion -/

section Torsion

variable {K₁ K₂ : Type} [Field K₁] [NumberField K₁] [Field K₂] [NumberField K₂] (σ : K₁ ≃+* K₂)
  {S₁ : Set (HeightOneSpectrum (𝓞 K₁))} {S₂ : Set (HeightOneSpectrum (𝓞 K₂))}
  (hS : TrPlacesRel σ S₁ S₂) (W : WeierstrassCurve K₁)

/-- **The `N`-torsion over `K₁,S₁` and over `K₂,S₂` correspond** (definition, along main's
`trPtS`). -/
def trTorsEquiv (N : ℤ) :
    AddSubgroup.torsionBy (Pt K₁ S₁ W) N ≃
      AddSubgroup.torsionBy (Pt K₂ S₂ (W.map (σ : K₁ →+* K₂))) N :=
  (Equiv.ofBijective (trPtS σ (trTau σ) (trTau_alg σ) hS W)
    ⟨trPtS_injective σ (trTau σ) (trTau_alg σ) hS W,
      trPtS_surjective σ (trTau σ) (trTau_alg σ) hS W⟩).subtypeEquiv fun P => by
    constructor
    · exact trPtS_mem_tors σ (trTau σ) (trTau_alg σ) hS W
    · intro hP
      have h2 : N • trPtS σ (trTau σ) (trTau_alg σ) hS W P = 0 :=
        (Submodule.mem_torsionBy_iff _ _).mp hP
      have h3 : trPtS σ (trTau σ) (trTau_alg σ) hS W (N • P) =
          trPtS σ (trTau σ) (trTau_alg σ) hS W 0 := by
        rw [map_zsmul, h2, map_zero]
      exact (Submodule.mem_torsionBy_iff _ _).mpr
        (trPtS_injective σ (trTau σ) (trTau_alg σ) hS W h3)

include hS in
/-- **Full torsion is transported** (PROVED). -/
theorem fullTorsion_trans {N : ℕ} (h : FullTorsion K₁ S₁ W N) :
    FullTorsion K₂ S₂ (W.map (σ : K₁ →+* K₂)) N := by
  unfold FullTorsion at h ⊢
  rw [← h]
  exact (Nat.card_congr (trTorsEquiv σ hS W N)).symm

end Torsion

/-! ### The rank of the cohomology -/

section Rank

variable {K₁ K₂ : Type} [Field K₁] [NumberField K₁] [Field K₂] [NumberField K₂] (σ : K₁ ≃+* K₂)
  {S₁ : Set (HeightOneSpectrum (𝓞 K₁))} {S₂ : Set (HeightOneSpectrum (𝓞 K₂))}
  (hS : TrPlacesRel σ S₁ S₂) (W : WeierstrassCurve K₁) [W.IsElliptic]

include hS in
/-- **The rank of every cohomology group is preserved** (PROVED, from main's
`trHomologyEquiv`). -/
theorem finrank_homology_trans
    (hFull₁ : ∀ n : ℕ, FullTorsion K₁ S₁ W (2 ^ n))
    (hFull₂ : ∀ n : ℕ, FullTorsion K₂ S₂ (W.map (σ : K₁ →+* K₂)) (2 ^ n)) (n : ℤ) :
    Module.finrank ℤ_[2] ((compactKummerComplex S₁ W hFull₁).homology n) =
      Module.finrank ℤ_[2] ((compactKummerComplex S₂ (W.map (σ : K₁ →+* K₂)) hFull₂).homology n) :=
  LinearEquiv.finrank_eq (trHomologyEquiv σ (trTau σ) (trTau_alg σ) hS W hFull₁ hFull₂ n)

include hS in
/-- **The same for any curve equal to the transported one** (PROVED). -/
theorem finrank_homology_trans_of_map_eq (W' : WeierstrassCurve K₂) [W'.IsElliptic]
    (hW : W.map (σ : K₁ →+* K₂) = W')
    (hFull₁ : ∀ n : ℕ, FullTorsion K₁ S₁ W (2 ^ n))
    (hFull₂ : ∀ n : ℕ, FullTorsion K₂ S₂ W' (2 ^ n)) (n : ℤ) :
    Module.finrank ℤ_[2] ((compactKummerComplex S₁ W hFull₁).homology n) =
      Module.finrank ℤ_[2] ((compactKummerComplex S₂ W' hFull₂).homology n) := by
  have hFull₂' : ∀ n : ℕ, FullTorsion K₂ S₂ (W.map (σ : K₁ →+* K₂)) (2 ^ n) := by
    rw [hW]
    exact hFull₂
  rw [finrank_homology_trans σ hS W hFull₁ hFull₂' n,
    ZInQ.Contrib.RC53Assist.CalibrationShape.compactKummerComplex_curve_congr S₂
      (W.map (σ : K₁ →+* K₂)) W' hW hFull₂' hFull₂]

end Rank

/-! ### The agreed form: a `ℚ`-algebra isomorphism and the support `placeEquiv e '' S` -/

section Agreed

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] (e : K ≃ₐ[ℚ] L)

/-- **`placeEquiv e` is main's `trPlace` of the underlying ring isomorphism** (PROVED). -/
theorem placeEquiv_eq_trPlace : placeEquiv e = trPlace (e : K ≃+* L) := by
  have h : (RingOfIntegers.mapAlgEquiv e).toRingEquiv =
      RingOfIntegers.mapRingEquiv (e : K ≃+* L) :=
    RingEquiv.ext fun _ => rfl
  unfold placeEquiv trPlace
  rw [h]

/-- **(T1) Full torsion for the support `placeEquiv e '' S`** (PROVED). -/
theorem fullTorsion_placeEquiv (E : WeierstrassCurve ℚ) (S : Set (HeightOneSpectrum (𝓞 K)))
    {m : ℕ} (h : FullTorsion K S (E.baseChange K) m) :
    FullTorsion L (placeEquiv e '' S) (E.baseChange L) m := by
  rw [placeEquiv_eq_trPlace, ← trBase_map (e : K ≃+* L) E]
  exact fullTorsion_trans (e : K ≃+* L) (trPlacesRel_image _ S) _ h

/-- **(T2) The rank of the compact Kummer cohomology over `K` and over `L`** (PROVED). -/
theorem finrank_compactKummer_homology_placeEquiv (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (S : Set (HeightOneSpectrum (𝓞 K)))
    (hFullK : ∀ n : ℕ, FullTorsion K S (E.baseChange K) (2 ^ n))
    (hFullL : ∀ n : ℕ, FullTorsion L (placeEquiv e '' S) (E.baseChange L) (2 ^ n)) (n : ℤ) :
    Module.finrank ℤ_[2] ((compactKummerComplex S (E.baseChange K) hFullK).homology n) =
      Module.finrank ℤ_[2]
        ((compactKummerComplex (placeEquiv e '' S) (E.baseChange L) hFullL).homology n) := by
  have hS : TrPlacesRel (e : K ≃+* L) S (placeEquiv e '' S) := by
    rw [placeEquiv_eq_trPlace]
    exact trPlacesRel_image _ S
  exact finrank_homology_trans_of_map_eq (e : K ≃+* L) hS (E.baseChange K) (E.baseChange L)
    (trBase_map (e : K ≃+* L) E) hFullK hFullL n

end Agreed

end ZInQ.Manuscript.RC53Assist.CentralBridge
