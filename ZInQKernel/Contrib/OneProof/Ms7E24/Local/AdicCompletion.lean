import ZInQKernel.Contrib.OneProof.Ms7E24.Local.MilneP26
import ZInQKernel.Contrib.OneProof.Ms7E20.Dictionary.ResidueChar
import ZInQKernel.Contrib.OneProof.Ms7E20.FixedLevel.InertiaST
import ZInQKernel.Contrib.TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# The completion `K_v` as a local field (L0v) and its residue field (B4′)

For a number field `K` and a finite place `v`, with `K_v = v.adicCompletion K`:

* **L0v.** `K_v` is a nonarchimedean local field, `isNonarchimedeanLocalField_Kv`; this is the
  theorem `HeightOneSpectrum.isNonarchimedeanLocalField_adicCompletion` of the base. From it:
  `isMilneLocalField_Kv` (complete, unit ball a discrete valuation ring with finite residue field)
  and, with step N, `exists_milneP26_Kv`: `K_v` satisfies Milne's hypothesis of ADT p. 26, for a
  valuation `ord` whose ring of integers is the valuation ring of `K_v`.
* **B4′.** The residue field `k` of `K_v` is `𝓞 K / v`, `residueFieldEquiv_Kv`; this is the
  isomorphism `HeightOneSpectrum.residueFieldEquivAdicCompletion` of the base. Hence
  `2 ∉ v ↔ char k ≠ 2` (`two_not_mem_iff_ringChar_Kv`), `k` is finite (`finite_residueField_Kv`)
  and perfect (`perfectField_residueField_Kv`).
* **The inertia links with L0v explicit.** `inertiaST_le_ker_L0v` and `ker_le_inertiaST_L0v`:
  the two inclusions between Serre–Tate's inertia group `inertiaST K v` and the kernel of the
  restriction `urRes K v`, with the local-field instance on `K_v` supplied by L0v.

Kind: PROVED. Standard axioms.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E24

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Manuscript.RC.DivisionPoints
open ZInQ.Contrib.OneProof.Ms7E20 (IsMilneLocalField normValuationRing)

variable (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

/-- The residue field of `K_v`: the residue field of its valuation ring. -/
abbrev residueFieldKv : Type :=
  IsLocalRing.ResidueField (ValuativeRel.valuation (v.adicCompletion K)).integer

/-! ### L0v -/

/-- **L0v**: `K_v` is a nonarchimedean local field (the base's theorem). PROVED. -/
theorem isNonarchimedeanLocalField_Kv : IsNonarchimedeanLocalField (v.adicCompletion K) :=
  HeightOneSpectrum.isNonarchimedeanLocalField_adicCompletion v

/-- The unit ball of the norm of `K_v` is its valuation ring. PROVED. -/
theorem normValuationRing_Kv :
    (normValuationRing (v.adicCompletion K)).toSubring =
      (ValuativeRel.valuation (v.adicCompletion K)).integer := by
  ext x
  change x ∈ normValuationRing (v.adicCompletion K) ↔ _
  rw [mem_normValuationRing, Valuation.mem_integer_iff, Valued.toNormedField.norm_le_one_iff]
  exact (ValuativeRel.isEquiv (HeightOneSpectrum.adicCompletion.valuation K v)
    (ValuativeRel.valuation (v.adicCompletion K))).le_one_iff_le_one

/-! ### B4′ -/

/-- **B4′**: the residue field of `K_v` is `𝓞 K / v` (the base's isomorphism). -/
def residueFieldEquiv_Kv : Ms7E20.residueFieldAt v ≃+* residueFieldKv K v :=
  HeightOneSpectrum.residueFieldEquivAdicCompletion v

/-- Ring isomorphisms preserve the characteristic. PROVED. -/
theorem ringChar_eq_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    ringChar S = ringChar R := by
  rw [ringChar.eq_iff]
  refine ⟨fun n => ?_⟩
  rw [← ringChar.spec R n, ← map_natCast e n, map_eq_zero_iff e e.injective]

/-- **`2 ∉ v` iff the residue characteristic of `K_v` is not `2`.** PROVED. -/
theorem two_not_mem_iff_ringChar_Kv :
    (2 : 𝓞 K) ∉ v.asIdeal ↔ ringChar (residueFieldKv K v) ≠ 2 := by
  rw [Ms7E20.two_not_mem_iff_ringChar_ne_two, ringChar_eq_of_ringEquiv (residueFieldEquiv_Kv K v)]

/-- **The residue field of `K_v` is finite.** PROVED. -/
theorem finite_residueField_Kv : Finite (residueFieldKv K v) := by
  have := Ms7E20.finite_residueField v
  exact Finite.of_equiv _ (residueFieldEquiv_Kv K v).toEquiv

/-- **The residue field of `K_v` is perfect.** PROVED. -/
theorem perfectField_residueField_Kv : PerfectField (residueFieldKv K v) := by
  have := finite_residueField_Kv K v
  infer_instance

/-- **L0v in E20's form**: `K_v` is complete and its unit ball is a discrete valuation ring with
finite residue field. PROVED. -/
theorem isMilneLocalField_Kv : IsMilneLocalField (v.adicCompletion K) := by
  have := isNonarchimedeanLocalField_Kv K v
  have tD : ∀ A B : Subring (v.adicCompletion K), A = B → IsDiscreteValuationRing B →
      IsDiscreteValuationRing A := by
    rintro A B rfl h
    exact h
  refine ⟨inferInstance, ?_, ?_⟩
  · exact tD _ _ (normValuationRing_Kv K v) inferInstance
  · have hF : Finite (residueFieldKv K v) := finite_residueField_Kv K v
    let e : normValuationRing (v.adicCompletion K) ≃+*
        (ValuativeRel.valuation (v.adicCompletion K)).integer :=
      RingEquiv.subringCongr (normValuationRing_Kv K v)
    exact Finite.of_equiv _ (IsLocalRing.ResidueField.mapEquiv e).symm.toEquiv

/-- **L0v in Milne's form (ADT p. 26)**: `K_v` satisfies `MilneP26` for a valuation `ord` whose
ring of integers is the valuation ring of `K_v`. PROVED. -/
theorem exists_milneP26_Kv :
    ∃ ord : AddValuation (v.adicCompletion K) (WithTop ℤ), MilneP26 (v.adicCompletion K) ord ∧
      (ordRing ord).toSubring = (ValuativeRel.valuation (v.adicCompletion K)).integer := by
  obtain ⟨ord, h, hR⟩ := exists_milneP26 (isMilneLocalField_Kv K v)
  exact ⟨ord, h, by rw [hR]; exact normValuationRing_Kv K v⟩

/-! ### The inertia links, with L0v explicit -/

/-- `inertiaST ≤ ker urRes`, with the local-field structure of `K_v` given by L0v. PROVED. -/
theorem inertiaST_le_ker_L0v {ι : Gloc K v} (h : ι ∈ Ms7E20.inertiaST K v) : urRes K v ι = 1 :=
  (Ms7E17.urRes_eq_one_iff K v ι).2 fun x hx =>
    @Ms7E20.fix_maximalUnramified K _ _ v (isNonarchimedeanLocalField_Kv K v) _ h x hx

/-- `ker urRes ≤ inertiaST`, with the local-field structure of `K_v` given by L0v. PROVED. -/
theorem ker_le_inertiaST_L0v {ι : Gloc K v} (h : urRes K v ι = 1) : ι ∈ Ms7E20.inertiaST K v :=
  @Ms7E20.mem_normInertia_of_fix K _ _ v (isNonarchimedeanLocalField_Kv K v) _
    ((Ms7E17.urRes_eq_one_iff K v ι).1 h)

end ZInQ.Contrib.OneProof.Ms7E24
