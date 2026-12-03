import ZInQKernel.Contrib.OneProof.RC.Wiring.GenusOdd34
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Wiring_Even

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.Wiring.GenusOdd34` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

noncomputable section
namespace ZInQ.Manuscript.RC.Wiring

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
  ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
/-- **An instance of GenusOdd's genuine objects of (3.4) for the interface data `W`** (tex
2343–2353, 2403–2440, 2595–2603). Kinds and owners:
* `N`, `hN`: lane RC11's normalization of the interface's `L_*` (GLUE Birch–Manin, tex 1825–1830,
  7175–7177); owner RC11;
* `hE`: `E_ℓ` is elliptic (PROVED-able: `Δ = 2304ℓ⁶ ≠ 0`);
* `f`, `hf`: the newform of `E` at `newformLevel E` (a consequence of PRINT `Prints.bcdt`:
  `newformLevel` is an attained `sInf`, `Nat.sInf_mem`; derivable);
* `Lat`, `hLat`, `hNC`, `κ`, `hκ`: the period lattice of `E` (GLUE: uniformization), non-CM (GLUE:
  `j(E_ℓ) = 35152/9 ∉ ℤ`), a scale with `κΛ_f ⊆ Lat` (GLUE: Eichler–Shimura; every such `φ_κ` is a
  `ℚ`-isogeny after the optimal parametrization);
* `hElkikMD`: `√|h_*| L(E^{(h_*)},1)/Ω⁻`, for the lattice's least positive imaginary period `Ω⁻`,
  is a nonzero rational (GLUE: Birch–Manin rationality of twisted central values via modular
  symbols, with the Manin–Drinfeld theorem; tex 1826–1827, 2404, 7175–7179); owner batch 3
  GenusOdd;
* `hgp`: `h_*` is a genus partner in GenusOdd's sense (GLUE: a consequence of lane RC13's
  `IsGenusPartner`, whose base support contains the primes of the level, by Hensel; tex 2404–2406);
* `selG`, `selR` (definition); `hselG`, `hselR` (GLUE: Heegner data exist — Heegner forms from the
  square classes at `2N`, the ring class character `χ_{d₁} ∘ N` and its primitivity, and
  `φ_κ(τ) ∈ E(H_c)` by Shimura reciprocity; tex 2411–2416);
* `hprep`, `hjg`, `hjr`, `hcomp`: the interface data are GenusOdd's objects (definition). The text
  gives `j_gen`, `j_rc` and the companion relation only at prepared simple zeros and their
  companions, while `hjg`, `hjr` are equalities of total functions: a discharge chooses compatible
  values elsewhere (the selections `none`). `hcomp` is asked only at prepared `h`, the scope of the
  text's companions (tex 2404–2410), so it says nothing at `h = 0`;
* `hk0`, `hksq`, `hk4`, `hk2N`, `hkcop`: the final `k` (definition: a choice of the data in both
  branches; the text's `k` of tex 2596–2598 has these properties in Branch 2). -/
structure GenusOddInstanceNC {ℓ : ℕ} (W : WData ℓ) : Type 1 where
  hE : (Ecurve ℓ).IsElliptic
  f : CuspForm (CongruenceSubgroup.Gamma0 (newformLevel (Ecurve ℓ)) : Subgroup (GL (Fin 2) ℝ)) 2
  hf : ∀ n : ℕ, 0 < n → (UpperHalfPlane.qExpansion 1 f).coeff n = ((Ecurve ℓ).LFunction n : ℂ)
  Lat : PeriodPair
  hLat : IsLatticeOf (Ecurve ℓ) Lat
  hNC : IsNonCMLattice Lat
  κ : ℂ
  hκ : IsParamScale (newformLevel (Ecurve ℓ)) f Lat κ
  /-- lane RC11's normalization of `L_*` -/
  N : Even.CentralNormalizationNC (Ecurve ℓ)
  /-- it is the interface's `L_*` -/
  hN : N.Lstar = W.Lstar
  /-- `L_*(h_*)` over the lattice's `Ω⁻` is a nonzero rational (Birch–Manin rationality, with
  Manin–Drinfeld) -/
  hElkikMD : ∃ q : ℚ, q ≠ 0 ∧ (q : ℂ) = Lstar (Ecurve ℓ) Lat W.hstar
  /-- `h_*` is a genus partner in GenusOdd's sense -/
  hgp : GenusPartner (Ecurve ℓ) W.hstar
  selG : (h : ℤ) → Option (HeegnerDatum (Ecurve ℓ) f Lat κ (h * W.hstar) 1 W.hstar)
  selR : (h k : ℤ) → Option (HeegnerDatum (Ecurve ℓ) f Lat κ k h.natAbs h)
  hselG : ∀ h, Prepared (Ecurve ℓ) W.hstar h → AnalyticRank (qtwist (Ecurve ℓ) h) 1 →
    (selG h).isSome
  hselR : ∀ h k', Prepared (Ecurve ℓ) W.hstar h → AnalyticRank (qtwist (Ecurve ℓ) h) 1 →
    Companion (Ecurve ℓ) Lat W.hstar h k' → (selR h k').isSome
  /-- the prepared filter is GenusOdd's -/
  hprep : ∀ h, W.prepared h → Prepared (Ecurve ℓ) W.hstar h
  /-- `j_gen` is read off the genus selections, for the parametrization `φ_κ` of the instance (the
  text's `π` up to a `ℚ`-isogeny; (3.4) is unaffected since both indices use the same `κ`) -/
  hjg : W.jgen = jgenOf (Ecurve ℓ) f Lat κ W.hstar selG
  /-- `j_rc` is read off the ring-class selections, for the same parametrization `φ_κ` -/
  hjr : W.jrc = jrcOf (Ecurve ℓ) f Lat κ selR
  /-- a rough companion of a prepared `h` is a companion in GenusOdd's sense -/
  hcomp : ∀ h k', W.prepared h → W.IsRoughCompanion h k' → Companion (Ecurve ℓ) Lat W.hstar h k'
  /-- the final `k`: negative, squarefree, `≡ 1 (mod 4)`, a unit square at `2N`, prime to `h_*` -/
  hk0 : W.kfin < 0
  hksq : Squarefree W.kfin
  hk4 : W.kfin % 4 = 1
  hk2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → UnitSquareAt p W.kfin
  hkcop : IsCoprime W.kfin W.hstar

/-- The instance carries lane RC11's normalization of `L_*` (PROVED). -/
theorem lstarNormalized_of_instanceNC {ℓ : ℕ} {W : WData ℓ} (I : GenusOddInstanceNC W) :
    LstarNormalizedNC W.toRCData :=
  ⟨I.N, I.hN⟩

end ZInQ.Manuscript.RC.Wiring
