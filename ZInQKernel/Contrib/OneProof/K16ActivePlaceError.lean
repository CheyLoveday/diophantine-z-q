import ZInQKernel.Contrib.OneProof.KatoOddPlaceTwistedActive
import ZInQKernel.Contrib.OneProof.K16ActivePlaceErrorSystem
import ZInQKernel.Contrib.OneProof.IwasawaLimitCycRing

/-! # The 2-torsion error terms at an active odd place

Notation of `KatoOddPlaceTwistedActive`: `v` an odd place, `D = D_v`, `I = I_v`, `α` the
square root of the uniformizer of the strict henselization. An active place is one where `I_v`
acts on the coefficient twist through the ramified quadratic character (by `+1` on the elements
fixing `α`, by `-1` on the others).

Level-`n` coefficient: `M_n = N n ⊗ P n` with `N n` killed by `2 ^ k n` and trivial
`I_v`-action (e.g. `T/2ⁿ`), and `P n` with `I_v` acting through the ramified quadratic
character. The error term is `E_n^{(i)} = levelErr I_v N P i n = H^i(cone(M_n))` (`i = 1, 2`),
the cohomology of the package's local cone (`localInflationTriangle (hsInflationChainMap I_v
M_n)`), whose transition maps come from the functoriality `activeConeH`.

* `activePlaceError_two_nsmul`: `2 • x = 0` on `E_n^{(i)}` for every `i` (from
  `katoOddPlaceTwistActive`);
* `activePlaceErrorLim_two_nsmul`, `activePlaceErrorLim_tensor_subsingleton`: for any
  coefficient reductions `red n : M_{n+1} ⟶ M_n` the inverse limit (`seqLim`) is killed by `2`,
  and `S ⊗_ℤ lim = 0` when `2` is a unit in `S`;
* `activePlaceErrorLimΛ_tensor_subsingleton`: with the reduction `rN n ⊗ rP n` and a
  commutative ring `Λ` acting on the `P n` compatibly with `rP`, the `Λ`-module limit satisfies
  `S ⊗_Λ lim = 0` for every `Λ`-algebra `S` with `2` a unit; `..._cyc` is the case
  `Λ = cycIwasawaRing`.
-/

open CategoryTheory Limits NumberField IsLocalRing TensorProduct DerivedCategory
  ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre ZInQ.Contrib.ProcyclicCohomology
  ZInQ.Contrib.DiscreteTensor ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.IwasawaLimit

noncomputable section

universe w u v t

namespace ZInQ.Contrib.K16LocalCone

variable (K : Type u) [Field K] [NumberField K] {M : ℕ} [NeZero M]
variable (v : oddClosedSupport K M)

variable (Ω : Type u) [Field Ω] [Algebra (katoOddPlaceLocalRing K v) Ω]
  [Algebra (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) Ω]

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra

variable (Ω' : Type u) [Field Ω'] [Algebra (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (FractionRing (katoOddPlaceLocalRing K v)) Ω']
  [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (katoOddPlaceStrict K v Ω) Ω']
  [IsScalarTower (katoOddPlaceStrict K v Ω) (FractionRing (katoOddPlaceStrict K v Ω)) Ω']

variable [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsSepClosure (FractionRing (katoOddPlaceStrict K v Ω)) Ω']

variable [HasDerivedCategory.{w} AddCommGrpCat.{u}]

/-- **A1, one coefficient.** For `N` killed by `2 ^ k` with trivial `I_v`-action and `P` with
`I_v` acting through the ramified quadratic character, every cohomology group of the local cone
of `N ⊗ P` is killed by `2`. -/
theorem activeConeH_two_nsmul (N P : DiscMod (katoOddPlaceD K v Ω Ω')) (k : ℕ)
    (hN : ∀ x : N.obj.V, 2 ^ k • x = 0)
    (hNI : ∀ σ ∈ katoOddPlaceI K v Ω Ω', ∀ n : N.obj.V, (N.obj.ρ σ).asHom.hom n = n)
    (hPfix : KatoOddPlaceQuadFix K v Ω Ω' P) (hPneg : KatoOddPlaceQuadNeg K v Ω Ω' P) (i : ℤ)
    (x : (activeConeH (katoOddPlaceI K v Ω Ω') i).obj (tensObj N P)) : 2 • x = 0 :=
  two_nsmul_of_two_nsmul_id ((katoOddPlaceTwistActive K v Ω Ω' N P k hN hNI hPfix hPneg).2.2.1 i) x

section Levels

variable (N P : ℕ → DiscMod (katoOddPlaceD K v Ω Ω')) (k : ℕ → ℕ)
  (hN : ∀ n (x : (N n).obj.V), 2 ^ k n • x = 0)
  (hNI : ∀ n, ∀ σ ∈ katoOddPlaceI K v Ω Ω', ∀ y : (N n).obj.V, ((N n).obj.ρ σ).asHom.hom y = y)
  (hPfix : ∀ n, KatoOddPlaceQuadFix K v Ω Ω' (P n))
  (hPneg : ∀ n, KatoOddPlaceQuadNeg K v Ω Ω' (P n))

include hN hNI hPfix hPneg

/-- **A1.** The level-`n` error term `E_n^{(i)} = H^i(cone(N n ⊗ P n))`
(`= levelErr I_v N P i n`) is killed by `2`. -/
theorem activePlaceError_two_nsmul (i : ℤ) (n : ℕ)
    (x : (activeConeH (katoOddPlaceI K v Ω Ω') i).obj (tensObj (N n) (P n))) : 2 • x = 0 :=
  activeConeH_two_nsmul K v Ω Ω' (N n) (P n) (k n) (hN n) (hNI n) (hPfix n) (hPneg n) i x

/-- The same statement with the error term written as `levelErr`. -/
theorem levelErr_two_nsmul (i : ℤ) (n : ℕ) (x : levelErr (katoOddPlaceI K v Ω Ω') N P i n) :
    2 • x = 0 := by
  change (activeConeH (katoOddPlaceI K v Ω Ω') i).obj (tensObj (N n) (P n)) at x
  exact activePlaceError_two_nsmul K v Ω Ω' N P k hN hNI hPfix hPneg i n x

/-- **A2, limit.** For any coefficient reductions `red n : N (n+1) ⊗ P (n+1) ⟶ N n ⊗ P n`, the
inverse limit `lim_n E_n^{(i)}` is killed by `2`. -/
theorem activePlaceErrorLim_two_nsmul
    (red : ∀ n, tensObj (N (n + 1)) (P (n + 1)) ⟶ tensObj (N n) (P n)) (i : ℤ)
    (y : errLim (katoOddPlaceI K v Ω Ω') (fun n => tensObj (N n) (P n)) red i) : 2 • y = 0 :=
  errLim_two_nsmul (katoOddPlaceI K v Ω Ω') (fun n => tensObj (N n) (P n)) red i
    (fun n x => activePlaceError_two_nsmul K v Ω Ω' N P k hN hNI hPfix hPneg i n x) y

/-- **A2, tensor.** `S ⊗_ℤ lim_n E_n^{(i)} = 0` for every commutative ring `S` in which `2` is a
unit (e.g. `S = R = A_𝔭`). -/
theorem activePlaceErrorLim_tensor_subsingleton
    (red : ∀ n, tensObj (N (n + 1)) (P (n + 1)) ⟶ tensObj (N n) (P n)) (i : ℤ)
    {S : Type t} [CommRing S] (h2 : IsUnit (2 : S)) :
    Subsingleton (TensorProduct ℤ S
      (errLim (katoOddPlaceI K v Ω Ω') (fun n => tensObj (N n) (P n)) red i)) :=
  errLim_tensor_subsingleton (katoOddPlaceI K v Ω Ω') (fun n => tensObj (N n) (P n)) red i
    (fun n x => activePlaceError_two_nsmul K v Ω Ω' N P k hN hNI hPfix hPneg i n x) h2

variable {Λ : Type v} [CommRing Λ]

/-- **A3.** With the reduction `rN n ⊗ rP n` and `Λ` acting on each `P n` by
`D_v`-endomorphisms compatibly with `rP`, the error terms are `Λ`-modules with `Λ`-linear
transitions (`errModule`, `errTransΛ`), and the `Λ`-module limit satisfies `S ⊗_Λ lim = 0`
for every `Λ`-algebra `S` in which `2` is a unit. -/
theorem activePlaceErrorLimΛ_tensor_subsingleton (rN : ∀ n, N (n + 1) ⟶ N n)
    (rP : ∀ n, P (n + 1) ⟶ P n) (actP : ∀ n, Λ →+* End (P n))
    (hrP : ∀ n a, (actP (n + 1) a).asHom ≫ rP n = rP n ≫ (actP n a).asHom) (i : ℤ)
    {S : Type t} [CommRing S] [Algebra Λ S] (h2 : IsUnit (2 : S)) :
    Subsingleton (TensorProduct Λ S
      (errLimΛ (katoOddPlaceI K v Ω Ω') (fun n => tensObj (N n) (P n)) (tensRed N P rN rP)
        (tensAct N P actP) (tensAct_comm N P rN rP actP hrP) i)) :=
  errLimΛ_tensor_subsingleton (katoOddPlaceI K v Ω Ω') (fun n => tensObj (N n) (P n))
    (tensRed N P rN rP) (tensAct N P actP) (tensAct_comm N P rN rP actP hrP) i
    (fun n x => activePlaceError_two_nsmul K v Ω Ω' N P k hN hNI hPfix hPneg i n x) h2

/-- The `Λ`-module limit is killed by `2`. -/
theorem activePlaceErrorLimΛ_two_nsmul (rN : ∀ n, N (n + 1) ⟶ N n)
    (rP : ∀ n, P (n + 1) ⟶ P n) (actP : ∀ n, Λ →+* End (P n))
    (hrP : ∀ n a, (actP (n + 1) a).asHom ≫ rP n = rP n ≫ (actP n a).asHom) (i : ℤ)
    (y : errLimΛ (katoOddPlaceI K v Ω Ω') (fun n => tensObj (N n) (P n)) (tensRed N P rN rP)
        (tensAct N P actP) (tensAct_comm N P rN rP actP hrP) i) : 2 • y = 0 :=
  errLimΛ_two_nsmul (katoOddPlaceI K v Ω Ω') (fun n => tensObj (N n) (P n))
    (tensRed N P rN rP) (tensAct N P actP) (tensAct_comm N P rN rP actP hrP) i
    (fun n x => activePlaceError_two_nsmul K v Ω Ω' N P k hN hNI hPfix hPneg i n x) y

/-- **A3 for `Λ = cycIwasawaRing`.** -/
theorem activePlaceErrorLimΛ_tensor_subsingleton_cyc (rN : ∀ n, N (n + 1) ⟶ N n)
    (rP : ∀ n, P (n + 1) ⟶ P n) (actP : ∀ n, cycIwasawaRing →+* End (P n))
    (hrP : ∀ n a, (actP (n + 1) a).asHom ≫ rP n = rP n ≫ (actP n a).asHom) (i : ℤ)
    {S : Type t} [CommRing S] [Algebra cycIwasawaRing S] (h2 : IsUnit (2 : S)) :
    Subsingleton (TensorProduct cycIwasawaRing S
      (errLimΛ (katoOddPlaceI K v Ω Ω') (fun n => tensObj (N n) (P n)) (tensRed N P rN rP)
        (tensAct N P actP) (tensAct_comm N P rN rP actP hrP) i)) :=
  activePlaceErrorLimΛ_tensor_subsingleton K v Ω Ω' N P k hN hNI hPfix hPneg rN rP actP hrP i h2

end Levels

end ZInQ.Contrib.K16LocalCone
