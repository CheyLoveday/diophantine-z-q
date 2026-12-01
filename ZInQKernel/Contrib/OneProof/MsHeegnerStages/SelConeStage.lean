import ZInQKernel.Contrib.OneProof.MsHeegnerStages.PackageStages
import ZInQKernel.Contrib.OneProof.RC.Wiring.CommonCoordinate18RetainedChain

/-!
# A retained stage of (4.5) from a Selmer cone and its retained finite free model

Manuscript `diophantine_zq.tex`: the retained boundary (4.5) at one finite stage, in the fibre
`t = 0` (tex 3912–3919), and the finite free models with actual inclusion, projection and
contraction homotopy (Lemma `ex:limits-inner-limit`, tex 4391–4437: `p = p₀(1 + εh₀)⁻¹`).

`RetainedStage45` (lane RC25's cone form of (4.5)) lists the pieces of the stage Selmer cone and
the model projections `p1`, `p0` as separate data. For a Selmer complex given as a cone
`selCx D = Cone(G ⊕ U → L)[−1]` (`SelData`, differential `d(a, u, x) = (da, du, res a − ι u − dx)`)
with a retained four-term free model (`GRetract`, `FourFree`), all of these are determined:

* `G0, G1, G2`, `U0, U1, U2`, `L0, L1` are the terms of `D.G`, `D.U`, `D.L`, with their
  differentials and the maps `res`, `ι` of `D` (chain maps by `GHom.comm`);
* `p1` is the degree-one projection `p` of the retract followed by the basis `e1`, and `p0` is the
  degree-zero projection on `G0 × U0` (the cone's degree-zero term is `G0 × U0 × L₋₁`, and
  `L₋₁ = 0`) followed by `e0`;
* `hdC` is the chain-map property of `p` in degree zero, given the matrix `dC` of the model
  differential.

`RetainedStage45.ofSelRetract` (PROVED, a constructor) builds the stage from these data. The
remaining inputs are the arithmetic ones: the stage `SplitNormStage`, the class map with
`hexact`, the Kummer map, the two cone cycles with their classes (`hzcls`: Proposition
`ex:arith-finite-heegner` for `I = ∅`; `hjcls`), the two local facts `honto`, `hinj`
(tex 3917–3918), and lifts of the model coordinates of the two cycles (`hzeta`, `hjay`).

Kinds: definition and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.MsHeegnerStages

open Matrix
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Manuscript.RC.BaseZeroLimit ZInQ.Manuscript.RC.BaseZeroAssembly
  ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.Limits (GRetract)

/-- The stage coefficient ring `ℤ₂/2^i` of the fibre `t = 0`. -/
abbrev Rz (i : ℕ) : Type := ℤ_[2] ⧸ twoAdicStage i

/-- **One retained stage of (4.5) from a Selmer cone with a retained four-term free model**
(tex 3912–3919, 4391–4437). The cone pieces, the maps `loc`, `ι` and the model projections are
those of `D` and of the retract `Rt`; `hdC` is the chain-map property of the projection.
PROVED (a constructor). -/
def RetainedStage45.ofSelRetract {G : Type} [AddCommGroup G] {P : G} {L : ℤ} {i N M0 : ℕ}
    {ι2 ι3 : Type} (S : SplitNormStage P) (D : SelData (Rz i)) (Y : GCx (Rz i))
    (Rt : GRetract (selCx D) Y) (b : FourFree Y (Fin M0) (Fin N) ι2 ι3)
    (dC : Matrix (Fin N) (Fin M0) ℤ_[2])
    (hd : ∀ y : Y.X 0, b.e1 (Y.d 0 1 rfl y) =
      dC.map (Ideal.Quotient.mk (twoAdicStage i)) *ᵥ b.e0 y)
    (honto : ∀ c : D.L.X 0, D.L.d 0 1 rfl c = 0 →
      ∃ w : D.U.X 0, D.U.d 0 1 rfl w = 0 ∧ D.ι.f 0 0 rfl w = c)
    (hinj : ∀ u : D.U.X 1, D.U.d 1 2 rfl u = 0 →
      (∃ c : D.L.X 0, D.ι.f 1 1 rfl u = D.L.d 0 1 rfl c) → ∃ w : D.U.X 0, D.U.d 0 1 rfl w = u)
    (H1 : Type) [AddCommGroup H1] (cls : D.G.X 1 →+ H1)
    (hexact : ∀ c : D.G.X 1, D.G.d 1 2 rfl c = 0 → cls c = 0 →
      ∃ g : D.G.X 0, D.G.d 0 1 rfl g = c)
    (δ : G →+ H1)
    (zG jG : D.G.X 1) (zU jU : D.U.X 1) (zL jL : D.L.X 0)
    (hzG : D.G.d 1 2 rfl zG = 0) (hjG : D.G.d 1 2 rfl jG = 0)
    (hzU : D.U.d 1 2 rfl zU = 0) (hjU : D.U.d 1 2 rfl jU = 0)
    (hz : D.res.f 1 1 rfl zG - D.ι.f 1 1 rfl zU = D.L.d 0 1 rfl zL)
    (hj : D.res.f 1 1 rfl jG - D.ι.f 1 1 rfl jU = D.L.d 0 1 rfl jL)
    (hzcls : cls zG = δ (L • S.W)) (hjcls : cls jG = δ P)
    (zeta jay : Fin N → ℤ_[2])
    (hzeta : b.e1 (Rt.p.f 1 1 rfl (zG, zU, zL)) =
      fun a => Ideal.Quotient.mk (twoAdicStage i) (zeta a))
    (hjay : b.e1 (Rt.p.f 1 1 rfl (jG, jU, jL)) =
      fun a => Ideal.Quotient.mk (twoAdicStage i) (jay a)) :
    RetainedStage45 P L i N M0 where
  S := S
  G0 := D.G.X 0
  G1 := D.G.X 1
  G2 := D.G.X 2
  U0 := D.U.X 0
  U1 := D.U.X 1
  U2 := D.U.X 2
  L0 := D.L.X 0
  L1 := D.L.X 1
  H1 := H1
  dG0 := (D.G.d 0 1 rfl).toAddMonoidHom
  dG1 := (D.G.d 1 2 rfl).toAddMonoidHom
  dU0 := (D.U.d 0 1 rfl).toAddMonoidHom
  dU1 := (D.U.d 1 2 rfl).toAddMonoidHom
  dL0 := (D.L.d 0 1 rfl).toAddMonoidHom
  loc0 := (D.res.f 0 0 rfl).toAddMonoidHom
  loc1 := (D.res.f 1 1 rfl).toAddMonoidHom
  ι0 := (D.ι.f 0 0 rfl).toAddMonoidHom
  ι1 := (D.ι.f 1 1 rfl).toAddMonoidHom
  hloc g := D.res.comm 0 1 0 1 rfl rfl rfl rfl g
  hι u := D.ι.comm 0 1 0 1 rfl rfl rfl rfl u
  honto := honto
  hinj := hinj
  cls := cls
  hexact := hexact
  δ := δ
  zG := zG
  jG := jG
  zU := zU
  jU := jU
  zL := zL
  jL := jL
  hzG := hzG
  hjG := hjG
  hzU := hzU
  hjU := hjU
  hz := hz
  hj := hj
  hzcls := hzcls
  hjcls := hjcls
  p1 := (b.e1.toLinearMap.comp (Rt.p.f 1 1 rfl)).toAddMonoidHom
  p0 := ((b.e0.toLinearMap.comp (Rt.p.f 0 0 rfl)).toAddMonoidHom).comp
    (AddMonoidHom.mk' (fun vw : D.G.X 0 × D.U.X 0 => ((vw.1, vw.2, 0) : selT D 0))
      fun x y => by
        refine Prod.ext rfl (Prod.ext rfl ?_)
        exact (add_zero (0 : D.L.X (0 - 1))).symm)
  dC := dC
  hdC v w := by
    have hc := Rt.p.comm 0 1 0 1 rfl rfl rfl rfl ((v, w, 0) : selT D 0)
    have hsel : (selCx D).d 0 1 rfl ((v, w, 0) : selT D 0) =
        ((D.G.d 0 1 rfl v, D.U.d 0 1 rfl w, D.res.f 0 0 rfl v - D.ι.f 0 0 rfl w) : selT D 1) := by
      refine Prod.ext rfl (Prod.ext rfl ?_)
      change D.res.f 0 (1 - 1) _ v - D.ι.f 0 (1 - 1) _ w - D.L.d (0 - 1) (1 - 1) _ 0 = _
      rw [map_zero, sub_zero]
      rfl
    rw [hsel] at hc
    exact (congrArg b.e1 hc).trans (hd _)
  zeta := zeta
  jay := jay
  hzeta := hzeta
  hjay := hjay

end ZInQ.Contrib.OneProof.MsHeegnerStages
