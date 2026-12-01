import ZInQKernel.Contrib.OneProof.K16KatoLocDescent
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoR1Compat

/-!
# The native localization is Kato's literal geometric localization (no `τ'_n`)

Notation as in `K16KatoLocDescent` and `KatoEtaleKatoR1Compat`. After the compatible-roots refactor
(`katoKOC n = 1`, `katoGTEmb n = katoCREmb n`), the translation `τ'_n = katoR1GTau n` is trivial
(`katoR1C_gtau_eq_one`), the level maps of C2's localisation are Kato's geometric restrictions
(`katoR1C_level_eq`) and `katoR1LocGen = katoR1GLocGen … katoR1GCompat_holds` (`katoR1C_locGen_eq`).

* **`katoLocOfTower_geometric`**: for every element `x` of the natural global module and every layer `m`,
  the native localization `katoLocOfTower` is the descent of **Kato's geometric level-`0` restriction**
  `katoR1GLevel` of `x`, with no `χ_ζ(τ'_n)` factor.
* **`katoZlocLevel_geometric`**: in particular the layers of the native local zeta class
  `katoZlocNat Z D` (`katoZlocLevel Z D m`) are the descents of Kato's geometric restriction of `Z.z D`.

Together with `katoLocOfTower_apply` (`= katoLocRes2 ∘ katoGlobDesc`, hypothesis-free), the composite used
by the twist link equals Kato's literal localization map; the earlier "up to the root of unity
`χ_ζ(τ'_n)`" reading is no longer needed.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

attribute [local instance] katoLCAlgebraQbar katoLCScalarTowerQbar katoLCOmega2Separable

section Lim

variable (q : ℕ) {A : ℕ → DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)} {t : ∀ m, A (m + 1) ⟶ A m}
  (hA : ∀ m (x : (A m).obj.V), (2 ^ m : ℕ) • x = 0) (M : ℕ) [NeZero M]

/-- **The native localization is Kato's geometric restriction, exactly.** -/
theorem katoLocOfTower_geometric (x : katoNAHMod M q t hA) (m : ℕ) :
    ((katoLocOfTower q hA M x : katoLocLim q A t hA) : katoLocPi q A hA) m =
      katoLocDesc q A m (katoR1GLevel M q A 0 m ((x : katoKOH M q A t).1 0 m)) := by
  change katoLocDesc q A m (((katoR1LocGen M q t hA x : katoKLHMod q (katoR1u A t)
    (katoR1B_tors hA)) : katoKLH q (katoR1B A) (katoR1u A t)).1 0 m) = _
  rw [katoR1LocGen_apply, katoR1C_level_eq]

end Lim

section Data

open ZInQ.Contrib.K16KatoModular

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M]
  (Z : KatoZetaData W M)

/-- **The layers of the native local zeta class are Kato's geometric restriction of `Z.z D`.** -/
theorem katoZlocLevel_geometric (D : ℕ+) (m : ℕ) :
    katoZlocLevel Z D m = katoLocDesc 1 (katoZA Z D) m (katoR1GLevel M 1 (katoZA Z D) 0 m
      ((Z.z D : katoKOH M 1 (katoZA Z D) (katoZt Z D)).1 0 m)) :=
  (katoZlocNat_layer Z D m).symm.trans (katoLocOfTower_geometric 1 (katoZA_tors Z D) M (Z.z D) m)

end Data

end ZInQ.Manuscript.RC.KatoSupport
