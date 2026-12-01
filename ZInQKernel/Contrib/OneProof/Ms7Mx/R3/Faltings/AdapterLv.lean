import ZInQKernel.Contrib.OneProof.Ms7Mx.R3.Faltings.LocalFactor
import ZInQKernel.Contrib.OneProof.Ms7Mx.R3.Faltings.Adapter

/-!
# The consumed Faltings row from the print-quantifier form

`faltingsIsogeny_of_kor2TateLv : Faltings1983Kor2TateQLv → TateThm2 → Faltings1983Kor2EllipticQ`:
the print-quantifier form of Faltings 1983, Korollar 2, iii) ⇒ i) (one Frobenius `F_v` at some
place above each prime) implies the "every place, every Frobenius" form
(`faltings1983Kor2TateQ_of_lv`), and `faltingsIsogeny_of_kor2Tate` finishes.
-/

namespace ZInQ.Contrib.OneProof.Ms7Mx.R3

open ZInQ.Manuscript.PoleS12.HRankTwist.Local

/-- **The consumed Faltings row** from the print-quantifier form of Faltings 1983, Korollar 2,
iii) ⇒ i), and Tate's Theorem 2. -/
theorem faltingsIsogeny_of_kor2TateLv (hF : Faltings1983Kor2TateQLv) (hT : TateThm2) :
    ZInQ.Contrib.RC53Assist.NewformPeriods.Faltings1983Kor2EllipticQ :=
  faltingsIsogeny_of_kor2Tate (faltings1983Kor2TateQ_of_lv hF) hT

end ZInQ.Contrib.OneProof.Ms7Mx.R3
