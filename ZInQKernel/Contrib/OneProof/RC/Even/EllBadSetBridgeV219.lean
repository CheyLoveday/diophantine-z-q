import ZInQKernel.Contrib.OneProof.RC.Even.EllBadSetBridge
import ZInQKernel.Contrib.OneProof.RC.Even.EllNewformLevelV219

/-!
# App E v2.19: `EllBadSetBridge` with the newform provider

Each theorem here is the theorem of the same name without the suffix `_v219` in
`ZInQKernel.Contrib.OneProof.RC.Even.EllBadSetBridge`, with the binder `hNP :
NewformProvider.TwistNewformProviderE1` in place of `bcdtThmAPrinted : BCDTThmAPrinted` (Theorem A
of Breuil–Conrad–Diamond–Taylor) and the App E theorems it uses replaced by their `_v219` editions.
Statements and proofs are otherwise those of the original; no earlier file is changed.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.NewformLevel

open PkgI4 LadicCond HeckeRing.GL2 UpperHalfPlane ZInQ.Manuscript.PoleS12.HRankTwist.Local
open ZInQ.Manuscript.PoleS12.HRankV1 ZInQ.Manuscript.RC.Even.StrongNewform
open ZInQ.Manuscript.RC.Even.ExpStar ZInQ.Contrib.CloudB3RC53

/-- App E v2.19 edition of `strongNewform_of_rows_odd_badSet` (module
`ZInQKernel.Contrib.OneProof.RC.Even.EllBadSetBridge`): the same statement and proof, with the
binder `hNP : TwistNewformProviderE1` in place of `BCDTThmAPrinted`. -/
theorem strongNewform_of_rows_odd_badSet_v219
    (hNP : NewformProvider.TwistNewformProviderE1)
    (ddtProp212a : DDTProp212a) (serre1972Sec56a : Serre1972Sec56a)
    (ddtThm31ae : DDTThm31ae) (alThm3 : ALThm3)
    (serre1972Sec41Rem2Trace : Serre1972Sec41Rem2) (tate1974Thm2 : TateThm2)
    (carayolThmAFrob : CarayolRefold.CarayolThmAFrob) (l : ℕ) (hl : 0 < l)
    (hsf : Squarefree l) (h2l : ¬ 2 ∣ l) (h3l : ¬ 3 ∣ l) :
    ∃ (M : ℕ) (_ : NeZero M) (g : Newform M 2), g.χ = 1 ∧
      (∀ q : ℕ, q.Prime → (q ∣ M ↔ q ∈ ellBadSet l)) ∧
      ∀ n : ℕ, 0 < n → coeffN g n = (((Ecurve l).LFunction n : ℤ) : ℂ) := by
  obtain ⟨M, hM, g, hχ, -, hiff, hco⟩ := strongNewform_of_rows_odd_v219 hNP ddtProp212a
    serre1972Sec56a ddtThm31ae alThm3 serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob l hl
    hsf h2l h3l
  exact ⟨M, hM, g, hχ, fun q hq =>
    (hiff q ⟨hq⟩).trans (mem_ellBadSet_iff_not_good hl h3l q ⟨hq⟩).symm, hco⟩

/-- App E v2.19 edition of `strongNewform_cuspForm_odd_badSet` (module
`ZInQKernel.Contrib.OneProof.RC.Even.EllBadSetBridge`): the same statement and proof, with the
binder `hNP : TwistNewformProviderE1` in place of `BCDTThmAPrinted`. -/
theorem strongNewform_cuspForm_odd_badSet_v219
    (hNP : NewformProvider.TwistNewformProviderE1)
    (ddtProp212a : DDTProp212a) (serre1972Sec56a : Serre1972Sec56a)
    (ddtThm31ae : DDTThm31ae) (alThm3 : ALThm3)
    (serre1972Sec41Rem2Trace : Serre1972Sec41Rem2) (tate1974Thm2 : TateThm2)
    (carayolThmAFrob : CarayolRefold.CarayolThmAFrob) (l : ℕ) (hl : 0 < l)
    (hsf : Squarefree l) (h2l : ¬ 2 ∣ l) (h3l : ¬ 3 ∣ l) :
    ∃ (M : ℕ) (_ : NeZero M) (g : Newform M 2), g.χ = 1 ∧
      (∀ q : ℕ, q.Prime → (q ∣ M ↔ q ∈ ellBadSet l)) ∧
      ∀ n : ℕ, 0 < n → (UpperHalfPlane.qExpansion 1 g.toCuspForm).coeff n =
        (((Ecurve l).LFunction n : ℤ) : ℂ) := by
  obtain ⟨M, hM, g, hχ, hiff, hall⟩ := strongNewform_cuspForm_odd_v219 hNP ddtProp212a
    serre1972Sec56a ddtThm31ae alThm3 serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob l hl
    hsf h2l h3l
  exact ⟨M, hM, g, hχ, fun q hq =>
    (hiff q ⟨hq⟩).trans (mem_ellBadSet_iff_not_good hl h3l q ⟨hq⟩).symm, hall⟩

/-- App E v2.19 edition of `newform_level_eq_ellNW_badSet` (module
`ZInQKernel.Contrib.OneProof.RC.Even.EllBadSetBridge`): the same statement and proof, with the
binder `hNP : TwistNewformProviderE1` in place of `BCDTThmAPrinted`. -/
theorem newform_level_eq_ellNW_badSet_v219
    (hNP : NewformProvider.TwistNewformProviderE1)
    (ddtProp212a : DDTProp212a) (serre1972Sec56a : Serre1972Sec56a)
    (ddtThm31ae : DDTThm31ae) (alThm3 : ALThm3)
    (serre1972Sec41Rem2Trace : Serre1972Sec41Rem2) (tate1974Thm2 : TateThm2)
    (carayolThmAFrob : CarayolRefold.CarayolThmAFrob) (l : ℕ) (hl : 0 < l)
    (hsf : Squarefree l) (h2l : ¬ 2 ∣ l) (h3l : ¬ 3 ∣ l) (hNFE : NewformFE2)
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ l) p) :
    ∃ (M : ℕ) (_ : NeZero M) (g : Newform M 2), g.χ = 1 ∧
      (∀ q : ℕ, q.Prime → (q ∣ M ↔ q ∈ ellBadSet l)) ∧
      (∀ n : ℕ, 0 < n → coeffN g n = (((Ecurve l).LFunction n : ℤ) : ℂ)) ∧
      M = ellNW (hFE_proved_v219 hNP ddtProp212a serre1972Sec56a ddtThm31ae alThm3
        serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob l hl hsf h2l h3l hNFE hM94) := by
  obtain ⟨M, hM, g, hχ, hiff, hco, hMeq⟩ := newform_level_eq_ellNW_v219 hNP ddtProp212a
    serre1972Sec56a ddtThm31ae alThm3 serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob l hl
    hsf h2l h3l hNFE hM94
  exact ⟨M, hM, g, hχ, fun q hq =>
    (hiff q ⟨hq⟩).trans (mem_ellBadSet_iff_not_good hl h3l q ⟨hq⟩).symm, hco, hMeq⟩

/-- App E v2.19 edition of `strongNewform_cuspForm_badSet_adm` (module
`ZInQKernel.Contrib.OneProof.RC.Even.EllBadSetBridge`): the same statement and proof, with the
binder `hNP : TwistNewformProviderE1` in place of `BCDTThmAPrinted`. -/
theorem strongNewform_cuspForm_badSet_adm_v219
    (hNP : NewformProvider.TwistNewformProviderE1)
    (ddtProp212a : DDTProp212a) (serre1972Sec56a : Serre1972Sec56a)
    (ddtThm31ae : DDTThm31ae) (alThm3 : ALThm3)
    (serre1972Sec41Rem2Trace : Serre1972Sec41Rem2) (tate1974Thm2 : TateThm2)
    (carayolThmAFrob : CarayolRefold.CarayolThmAFrob) (l : ℕ) (hAdm : Adm l) :
    ∃ (M : ℕ) (_ : NeZero M) (g : Newform M 2), g.χ = 1 ∧
      (∀ q : ℕ, q.Prime → (q ∣ M ↔ q ∈ ellBadSet l)) ∧
      ∀ n : ℕ, 0 < n → (UpperHalfPlane.qExpansion 1 g.toCuspForm).coeff n =
        (((Ecurve l).LFunction n : ℤ) : ℂ) :=
  strongNewform_cuspForm_odd_badSet_v219 hNP ddtProp212a serre1972Sec56a ddtThm31ae
    alThm3 serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob l hAdm.1 hAdm.2.1
    (by have := hAdm.2.2; omega) (by have := hAdm.2.2; omega)

/-- App E v2.19 edition of `newform_level_eq_ellNW_badSet_adm` (module
`ZInQKernel.Contrib.OneProof.RC.Even.EllBadSetBridge`): the same statement and proof, with the
binder `hNP : TwistNewformProviderE1` in place of `BCDTThmAPrinted`. -/
theorem newform_level_eq_ellNW_badSet_adm_v219
    (hNP : NewformProvider.TwistNewformProviderE1)
    (ddtProp212a : DDTProp212a) (serre1972Sec56a : Serre1972Sec56a)
    (ddtThm31ae : DDTThm31ae) (alThm3 : ALThm3)
    (serre1972Sec41Rem2Trace : Serre1972Sec41Rem2) (tate1974Thm2 : TateThm2)
    (carayolThmAFrob : CarayolRefold.CarayolThmAFrob) (l : ℕ) (hAdm : Adm l)
    (hNFE : NewformFE2)
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ l) p) :
    ∃ (M : ℕ) (_ : NeZero M) (g : Newform M 2), g.χ = 1 ∧
      (∀ q : ℕ, q.Prime → (q ∣ M ↔ q ∈ ellBadSet l)) ∧
      (∀ n : ℕ, 0 < n → coeffN g n = (((Ecurve l).LFunction n : ℤ) : ℂ)) ∧
      M = ellNW (hFE_proved_adm_v219 hNP ddtProp212a serre1972Sec56a ddtThm31ae alThm3
        serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob l hAdm hNFE hM94) :=
  newform_level_eq_ellNW_badSet_v219 hNP ddtProp212a serre1972Sec56a ddtThm31ae alThm3
    serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob l hAdm.1 hAdm.2.1
    (by have := hAdm.2.2; omega) (by have := hAdm.2.2; omega) hNFE hM94

end ZInQ.Manuscript.RC.Even.NewformLevel
