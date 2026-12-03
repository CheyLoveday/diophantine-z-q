import ZInQKernel.Contrib.OneProof.AbelianProjective.ZReduction
import ZInQKernel.Contrib.OneProof.AbelianProjective.C1
import ZInQKernel.Contrib.OneProof.AbelianProjective.D1
import ZInQKernel.Contrib.OneProof.AbelianProjective.D2
import ZInQKernel.Contrib.OneProof.AbelianProjective.D3
import ZInQKernel.Contrib.OneProof.AbelianProjective.G
import ZInQKernel.Contrib.OneProof.AbelianProjective.C2
import ZInQKernel.Contrib.OneProof.AbelianProjective.C3

/-!
# Assembly: the model of `Y₃` over `ℤ[1/30]` from the seven printed rows, without EGA IV (17.5.7)
and Raynaud's LNM 119

`y3FullThreeRepZ30_of_printed_abproj_final` derives `Y3RouteA.Y3FullThreeRepZ30` from the seven
printed rows of the moduli chain and nothing else:
* Buzzard, Duke Math. J. 87 (1997), Thm 2.1 and Cor. 2.3 (`XDV15.BuzzardXDV15Lit`);
* Milne, Abelian varieties (1986), Prop. 20.7 at `n = 3` and `n = 5` (`MilneProp207`);
* Milne, Rem. 8.4 (`MilneRem84`);
* Buzzard, Lemma 2.2 (`BuzzardLemma22Full5`);
* Milne, Thm 12.5 (`MilneThm125Pts`);
* Milne, Cor. 20.2(a) over locally noetherian bases (`ZeroPreservingIsHomLN`).

It does not take EGA IV₄ (17.5.7) (`SmoothNormal.EGAIV17_5_7`) or Raynaud, LNM 119, Ch. XI
(`SmoothNormal.RaynaudLNM119Normal`), which `SmoothNormal.y3FullThreeRepZ30_of_printed_raynaud`
takes. Finiteness of the sets in affines for the universal family comes instead from the
abelian-projective route, whose eight interface statements are proved: `ZProp` (`ZReduction`),
`D1Prop` (`D1`), `D2Prop` (`D2`), `D3Prop` (`D3`), `C1Prop` (`C1`), `C2Prop` (`C2`), `C3Prop`
(`C3`) and `GProp` (`G`).
-/

set_option autoImplicit false

namespace Y3Buzzard.AbProj

/-- The model of `Y₃` over `ℤ[1/30]` from the seven printed rows: Buzzard's Theorem 2.1 with
Corollary 2.3 and Lemma 2.2, and Milne's Proposition 20.7 (at `3` and `5`), Remark 8.4,
Theorem 12.5 and Corollary 20.2(a). -/
theorem y3FullThreeRepZ30_of_printed_abproj_final (hL : XDV15.BuzzardXDV15Lit)
    (hM3 : MilneProp207 3) (hR : MilneRem84) (hBz : BuzzardLemma22Full5) (hMl : MilneThm125Pts)
    (hB4 : ZeroPreservingIsHomLN) (hM5 : MilneProp207 5) :
    Y3RouteA.Y3FullThreeRepZ30 :=
  Y3Buzzard.AbProj.y3FullThreeRepZ30_of_printed_abproj hL hM3 hR hBz hMl hB4
    Y3Buzzard.AbProj.zProp Y3Buzzard.AbProj.d1Prop_holds Y3Buzzard.AbProj.d2Prop_holds
    Y3Buzzard.AbProj.d3Prop_holds Y3Buzzard.AbProj.C1.c1Prop_holds Y3Buzzard.AbProj.c2Prop_holds
    Y3Buzzard.AbProj.c3Prop_holds Y3Buzzard.AbProj.gProp_holds hM5

end Y3Buzzard.AbProj
