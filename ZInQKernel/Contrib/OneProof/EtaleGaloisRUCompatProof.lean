import ZInQKernel.Contrib.OneProof.EtaleGaloisLocalCq
import ZInQKernel.Contrib.OneProof.EtaleRUExtConst

/-! # `R_U` on `Sheaf.H` is the Ext map of `g_U^*`

`etaleGaloisRUCompat`: `EtaleGaloisRUCompat M q F` holds for every `q` and every sheaf `F` on `U`,
i.e. `katoRUSheafH M q F = katoRUExt M q F`. This is `etaleLocalSquare_sheafH_constZ` at `g_U = katoRUg M`.
-/

open AlgebraicGeometry CategoryTheory

namespace ZInQ.Contrib.EtaleGaloisComparison

open ZInQ.Manuscript.RC.KatoSupport

variable (M : ℕ) [NeZero M]

theorem etaleGaloisRUCompat (q : ℕ) (F : Sheaf (katoTowU M).smallEtaleTopology AddCommGrpCat.{0}) :
    EtaleGaloisRUCompat M q F :=
  AddMonoidHom.ext fun x => etaleLocalSquare_sheafH_constZ (katoRUg M) q F x

end ZInQ.Contrib.EtaleGaloisComparison
