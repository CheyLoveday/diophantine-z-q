import ZInQKernel.Contrib.PAdicHodge.KatoFormulaExists
import ZInQKernel.Contrib.PAdicHodge.Discharge

/-!
# Kato's formula from Tate–Sen alone

`katoFormulaLeaf_of_tateSen'` (PROVED): `TateSenH1 → KatoFormulaLeaf`. It is
`katoFormulaLeaf_of_tateSen` with the cyclotomic law for `t` (`tGalois_all`) and `B_dR^{G_K} = K`
(`bdRInvK_all`) discharged by `Discharge.lean`.
-/

namespace ZInQ.Contrib.PAdicHodge

/-- **Kato's formula input for every de Rham representation, from `TateSenH1`** (PROVED). -/
theorem katoFormulaLeaf_of_tateSen' (hTS : TateSenH1) : KatoFormulaLeaf :=
  katoFormulaLeaf_of_tateSen hTS tGalois_all bdRInvK_all

end ZInQ.Contrib.PAdicHodge
