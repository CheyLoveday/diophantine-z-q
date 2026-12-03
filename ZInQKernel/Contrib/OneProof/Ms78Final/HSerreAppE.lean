import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7E1_AssembledRestV220

/-!
# App E's `hSerre` at the tracked headline's binder

The `hSerre` field of App E's v2.20 rest structure (NC form) has exactly the type of the
`hSerre` binder of `Ms78Final.restrictedConverseGenuine_of_leavesMS78N6QERE`
(`∀ ℓ [NeZero ℓ], Adm ℓ → SerreOpenImage2 (Ecurve ℓ)`; syntactically equal after instantiating the
structure's parameters, under the curve's elliptic structure `katoK16Ell_isElliptic` used by the
headline's file), so the binder is closed by the field.

* `hSerre_of_appERestV220NC` (PROVED): the field, at the headline's binder type.

Provenance (c).
-/

namespace ZInQ.Contrib.OneProof.Ms78Final

open ZInQ.Contrib.CloudB3RC53 (Adm Ecurve)

attribute [local instance] ZInQ.Manuscript.RC.KatoSupport.katoK16Ell_isElliptic

/-- **App E's `hSerre`, at the tracked headline's binder.** PROVED. -/
theorem hSerre_of_appERestV220NC
    {C₀ : (ℓ : ℕ) → 0 < ℓ → ZInQ.Manuscript.RC.Even.CentralNormalizationNC (Ecurve ℓ)}
    {hD : ZInQ.Contrib.OneProof.Ms7Mx.R6b.CMLatticeDictionary}
    {ddtThm31ae : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTThm31ae}
    {tateThm2 : ZInQ.Manuscript.PoleS12.HRankTwist.Local.TateThm2}
    (R : ZInQ.Manuscript.RC.Even.AssembledV2.Ms7E1.AppERestV220NC C₀ hD ddtThm31ae tateThm2) :
    ∀ (ℓ : ℕ) [NeZero ℓ], Adm ℓ → ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 (Ecurve ℓ) :=
  R.hSerre

end ZInQ.Contrib.OneProof.Ms78Final
