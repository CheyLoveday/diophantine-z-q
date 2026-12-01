import ZInQKernel.Contrib.OneProof.GaloisPTLeaves
import ZInQKernel.Contrib.OneProof.GaloisPTTower
import ZInQKernel.Contrib.OneProof.TopDegreeDescentTower

/-! # A tower of finite coefficient modules over `G_S`, and its cohomology systems

`GSTower D` is a tower `u n : A (n+1) ⟶ A n` of finite discrete `G`-modules of `2`-power order
(in the application `A n = E[2ⁿ]` with `u n` multiplication by `2`). For each degree `q` the
groups `H^q(G, A n)`, `∏_v H^q(G_v, A n)` and `H^q(G_ℝ, A n)` form inverse systems of finite
groups of `2`-power exponent (`FinSys`), and the localizations are morphisms of systems.
-/

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.TopDegreeDescent

noncomputable section

namespace ZInQ.Contrib.GaloisPT

namespace GSData

variable (D : GSData)

/-- Finiteness of the cohomology of the real decomposition group (a finite group) with finite
coefficients; proved natively for a finite discrete group. -/
def FiniteCohReal : Prop := ∀ A : DiscMod D.G, IsFinTwo A → ∀ q, Finite (D.HR q A)

end GSData

/-- A tower of finite `2`-primary coefficient modules. -/
structure GSTower (D : GSData) where
  A : ℕ → DiscMod D.G
  hA : ∀ n, IsFinTwo (A n)
  u : ∀ n, A (n + 1) ⟶ A n

namespace GSTower

variable {D : GSData} (T : GSTower D)

/-- An exponent of `2` killing `A n`. -/
def k (n : ℕ) : ℕ := Classical.choose (T.hA n).2

lemma hk (n : ℕ) (x : (T.A n).obj.V) : (2 ^ T.k n : ℕ) • x = 0 :=
  Classical.choose_spec (T.hA n).2 x

lemma ext_kill {C : Type} [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
    [HasExt.{0} (DiscMod C)] (φ : C →ₜ* D.G) (n q : ℕ)
    (y : Ext.{0} (trivialZDisc C) ((pullbackDisc φ).obj (T.A n)) q) :
    (2 ^ T.k n : ℕ) • y = 0 :=
  ext_nsmul_eq_zero _ q _ (sum_id_eq_zero (A := (pullbackDisc φ).obj (T.A n)) _ (T.hk n)) y

lemma ext_kill_G (n q : ℕ) (y : D.H q (T.A n)) : (2 ^ T.k n : ℕ) • y = 0 :=
  ext_nsmul_eq_zero _ q _ (sum_id_eq_zero _ (T.hk n)) y

/-- The system `n ↦ H^q(G, A n)`. -/
def sysH (q : ℕ) (hfin : D.FiniteCohGS) : FinSys where
  X n := D.H q (T.A n)
  t n := extMap (trivialZDisc D.G) q (T.u n)
  k := T.k
  hk n := T.ext_kill_G n q
  fin n := hfin _ (T.hA n) q

/-- The system `n ↦ ∏_v H^q(G_v, A n)`. -/
def sysHv (q : ℕ) (hfin : D.FiniteCohLocal) : FinSys where
  X n := ∀ v, D.Hv v q (T.A n)
  t n := AddMonoidHom.pi fun v =>
    (extMap (trivialZDisc (D.Gv v)) q ((pullbackDisc (D.φv v)).map (T.u n))).comp
      (Pi.evalAddMonoidHom (fun v => D.Hv v q (T.A (n + 1))) v)
  k := T.k
  hk n x := funext fun v => T.ext_kill (D.φv v) n q (x v)
  fin n := by
    have := fun v => hfin v _ (T.hA n) q
    infer_instance

/-- The system `n ↦ H^q(G_ℝ, A n)`. -/
def sysHR (q : ℕ) (hfin : D.FiniteCohReal) : FinSys where
  X n := D.HR q (T.A n)
  t n := extMap (trivialZDisc D.GR) q ((pullbackDisc D.φR).map (T.u n))
  k := T.k
  hk n := T.ext_kill D.φR n q
  fin n := hfin _ (T.hA n) q

/-- Localization at the finite places as a morphism of systems. -/
def resL (q : ℕ) (h1 : D.FiniteCohGS) (h2 : D.FiniteCohLocal) :
    FinSys.Hom (T.sysH q h1) (T.sysHv q h2) where
  f n := AddMonoidHom.pi fun v => resExt (D.φv v) (T.A n) q
  comm n x := by
    funext v
    exact (resExt_extMap (D.φv v) (T.u n) q (x : D.H q (T.A (n + 1)))).symm

/-- Localization at the real place as a morphism of systems. -/
def resR (q : ℕ) (h1 : D.FiniteCohGS) (h3 : D.FiniteCohReal) :
    FinSys.Hom (T.sysH q h1) (T.sysHR q h3) where
  f n := resExt D.φR (T.A n) q
  comm n x := (resExt_extMap D.φR (T.u n) q (x : D.H q (T.A (n + 1)))).symm

end GSTower

end ZInQ.Contrib.GaloisPT
