# EichlerBound: the bound `#(Emb(R, 𝒪)/𝒪^×) ≤ 2^{b(k)} · #Pic(R)` for optimal embeddings

For the maximal order `𝒪 = ℤ⟨1, i, (1+j)/2, (i+k)/2⟩` (`LeafQM.O`) of `B = (2, −3 | ℚ)`
(`LeafQM.B`) and an order `R` of conductor prime to `6` in a quadratic field `k` with `#Pic(R)`
nonzero, this directory proves that the `𝒪^×`-conjugacy classes of optimal embeddings `R ↪ 𝒪` are
finitely many and at most `2^{b(k)} · #Pic(R)`, where `b(k) = LeafQM.AV.inertCount6 k` is the
number of `p ∈ {2, 3}` with `p𝒪_k` prime. This is the upper half of Eichler's count. The proof is
an explicit injection `Emb(R, 𝒪)/𝒪^× ↪ Pic(R) × T` with `#T = 2^{b(k)}`; it uses neither Eichler's
trace formula nor the Prop `GRCountX6.EichlerOptEmbCount6` (Eichler's equality).
`ZInQKernel/Contrib/OneProof/R5fpCountLe.lean` combines the bound with `GR56.card_cmSet_le` into
`GR56.R5fpCountLe` (`#CM(R) ≤ 2^{b(k)} h(R)`). The module docstring of
`ZInQKernel/OneProof/H/TailZ63.lean` records `GR56.R5fpCountLe` as the only form in which the chain
read the research field `gonzalezRotgerProp56X6` (González–Rotger 2006, Prop. 5.6 at
`(D, N) = (6, 1)`); that generation drops the field and adds none.

All declarations under "Main results" are in the namespace `EichlerBound`. `OptEmb k R` and
`ConjRel R` are `GRCountX6.OptEmb` and `GRCountX6.ConjRel`
(`ZInQKernel/Contrib/OneProof/GRCountX6.lean`): `ℚ`-algebra maps `Φ : k → B` with `Φ⁻¹(𝒪) = R`,
and conjugacy by a unit of `𝒪`. Most results of `Embed.lean` through `Bound.lean` also take
`hk : Module.finrank ℚ k = 2` and a `QBasis R` (`Bs`, supplied by `exists_qbasis`).

## Main results

* **The count**, `conjRel_card_le` (`Bound.lean`): for a number field `k` with
  `Module.finrank ℚ k = 2` (`hk`) and a subring `R ≤ 𝒪_k` (`hR`) with
  `Nat.Coprime (conductor R) 6` (`hc`) and `Nat.card (CommRing.Pic R) ≠ 0` (`hh`),
  `Finite (Quot (ConjRel R))` and
  `Nat.card (Quot (ConjRel R)) ≤ 2 ^ inertCount6 k * Nat.card (CommRing.Pic R)`.
  `k` is not assumed totally complex.
* `card_types` (`Bound.lean`): the set `T` of pairs `(τ₂, τ₃)` of Booleans with `τ_ℓ = true`
  whenever `ℓ𝒪_k` is not prime has `2 ^ inertCount6 k` elements.
* `conj_of_pcp` (`Bound.lean`): if no prime is bad for `(Ψ, Φ)` nor for `(Ψ, Φ')`, and the
  classes `pcp Bs hk Ψ Φ` and `pcp Bs hk Ψ Φ'` in `CommRing.Pic R` agree, then
  `ConjRel R Φ Φ'`. `pcp` is the class of the lattice of a chosen nonzero intertwiner (`cfp`)
  when that lattice is invertible, and `1` otherwise.
* Types at `ℓ ∈ {2, 3}`, with `P_ℓ = {x ∈ 𝒪 : ℓ ∣ nrd x}` (`PP ℓ`). `type_dichotomy`
  (`Key6.lean`, no `hk`): `Φ(ω)` is congruent modulo `P_ℓ` to `Ψ(ω)` or to its conjugate.
  `inert_of_noint` (`Bound.lean`, under `hR` and `hc`, no `hk`): if `Ψ(ω)` is congruent to no
  integer modulo `P_ℓ`, then `ℓ𝒪_k` is prime. Hence `same_type_of_not_inert` (under `hR` and
  `hc`, no `hk`): if `ℓ𝒪_k` is not prime, every optimal embedding has the type of `Ψ₀` at `ℓ`.
* No bad prime, where `Bad Ψ Φ ℓ` (`Unit.lean`) means `c̄d ∈ ℓ𝒪` for all `c, d ∈ J(Ψ, Φ) ∩ 𝒪`.
  `not_bad_coprime` (`Key.lean`): no prime `ℓ ∤ 6` is bad. `not_bad6` (`Key6.lean`, under `hc`):
  `ℓ ∈ {2, 3}` is not bad for two embeddings of the same type at `ℓ`. `bad'_of_bad`
  (`Unit.lean`, for `ℓ ≠ 0`) gives `cd̄ ∈ ℓ𝒪` for all `c, d` from `c̄d ∈ ℓ𝒪` for all `c, d`.
* Unit criteria, `unitCrit_of` and `unitCrit'_of` (`Crit.lean`): with no bad prime and
  `J = J(Ψ, Φ) ∩ 𝒪`, `u J ⊆ 𝒪` implies `u ∈ 𝒪`, and `J u ⊆ 𝒪` implies `u ∈ 𝒪`.
* The class in `Pic R`. `latA_isUnit` (`Count.lean`): with no bad prime, the lattice
  `latA Ψ c = {a ∈ k : c Ψ(a) ∈ 𝒪}` of a nonzero `c ∈ J(Ψ, Φ) ∩ 𝒪` is an invertible
  `R`-submodule of `k`. `conj_of_lat`: under `UnitCrit Ψ Φ` and `UnitCrit Ψ Φ'`, intertwiners with
  proportional lattices give `𝒪^×`-conjugate embeddings. `eq_smul_of_pic`: equal images under
  Mathlib's `Submodule.unitsToPic` give `J = x I` with `x ∈ kˣ`. `lemmaD` (`Inv.lean`): an
  `R`-submodule `N ⊆ R` stable under the conjugation `sk Ψ` of `k` with `1 ∉ N` has a prime `ℓ`
  with `N · N ⊆ ℓR`.
* Intertwiners (`Embed.lean`). `exists_Jo`: `J(Ψ, Φ) ∩ 𝒪` has a nonzero element. `J_param`
  (no `hk`): for any nonzero `c₀ ∈ J(Ψ, Φ)`, every `c ∈ J(Ψ, Φ)` is `c₀ Ψ(a)` for some `a ∈ k`.
* `exists_basis` (`Quadratic.lean`): under `hk`, `hR` and `hc`, `R = ℤ + ℤω` with `ω ∉ ℚ`
  (a `QBasis R` by `exists_qbasis`, `Embed.lean`). `exists_l`: for such `ω` with
  `ω² − tω + n = 0`, under `hc`, if `ℓ ∈ {2, 3}` divides `t² − 4n`, some `a ∈ ℤ` has
  `a² − ta + n` divisible by `ℓ` and not by `ℓ²`.
* Arithmetic of `𝒪` (`Order.lean`). `euclid`: every `x ∈ B` has `q ∈ 𝒪` with
  `|nrd (x − q)| < 1`. `principal_of_lattice` (class number one): an additive subgroup `I ⊆ B`
  stable under left multiplication by `𝒪`, with `d I ⊆ 𝒪` for some `d > 0`, is `𝒪α` with `α ∈ I`.
  `PP_eq_pi_mul`: for `ℓ ∈ {2, 3}`, every `x ∈ P_ℓ` is `π_ℓ y` with `y ∈ 𝒪`, where `π₂ = i` and
  `π₃ = j` (`piL`). `frob`: for `ℓ ∈ {2, 3}` and `z ∈ 𝒪`, `π̄ z π = nrd(π) z̄ + ℓ w` with
  `w ∈ P_ℓ`. `minor_dvd`: for a prime `ℓ ∤ 6`, `c̄d, cd̄ ∈ ℓ𝒪` force every `2 × 2` minor of the
  coordinates of `c` and `d` to be divisible by `ℓ` (a polynomial certificate checked by `ring`).

## Files

| File | Imports inside the tree | Content |
|---|---|---|
| `Order.lean` | `HDecomp.QM.Leaves`, `HDecomp.Repo.A1Quaternion` | `nrd`, `trd`, integer coordinates, `LO` (`ℓ𝒪`), `PP` (`P_ℓ`), `piL`, `frob`, `minor_dvd`, `euclid`, `principal_of_lattice` |
| `Quadratic.lean` | `Order` | `exists_basis` (`R = ℤ + ℤω`), `conductor_smul_mem`, `mem_of_ell_mul`, `exists_l`, `two_mul_cond` (Lemma D at `2`) |
| `Defs.lean` | `Quadratic`, `Contrib.OneProof.GRCountX6` | no declarations; brings in `GRCountX6.OptEmb` and `GRCountX6.ConjRel` |
| `Embed.lean` | `Defs` | `QBasis`, `exists_qbasis`, the conjugation `sk`, `centralizer`, `J`, `Jo`, `J_param`, `exists_Jo` |
| `Unit.lean` | `Embed` | `Bad`, `Bad'`, `bad'_of_bad` |
| `Crit.lean` | `Unit` | `UnitCrit`, `unitCrit_of`, `unitCrit'_of` |
| `Key.lean` | `Crit` | `minorSum`, `not_bad_coprime` (primes `ℓ ∤ 6`) |
| `Key6.lean` | `Key` | `ram_contra`, `unram_dvd`, `not_bad6`, `type_dichotomy` (primes `2`, `3`) |
| `Inv.lean` | `Key6` | `latA`, `latB`, `latA_mul_latB_le`, `lemmaD` |
| `Count.lean` | `Inv` | `latA_isUnit`, `conj_of_lat`, `eq_smul_of_pic` |
| `Bound.lean` | `Count` | `inert_of_noint`, `same_type_of_not_inert`, `cfp`, `pcp`, `conj_of_pcp`, `card_types`, `conjRel_card_le` |

The directory has no umbrella module and no `#print axioms` file. Its sources contain no `sorry`
and declare no `axiom`.

## How the chain uses it

At 583a46e94, two modules of the `ZInQKernel` library outside the directory import it:
`ZInQKernel/Contrib/OneProof/R5fpCountLe.lean` (imports `Bound`) and
`ZInQKernel/Contrib/OneProof/GR512Bridge.lean` (imports `Order`).

* `R5fpCountLe.lean`: its `EichlerBound.eichlerOptEmbBound6` restates `conjRel_card_le`, and
  `EichlerBound.r5fpCountLe_proof` proves `GR56.R5fpCountLe` from it and `GR56.card_cmSet_le`
  (`#CM(R) ≤ #(Emb(R, 𝒪)/𝒪^×)` when the right side is finite, in
  `ZInQKernel/Contrib/OneProof/GR56Lattice.lean`), taking
  `BPAnalytic.Uniformization.UniformizationLeafAll`, `ZInQ.HomLattice.GAGAMorphism` and
  `AvSplit.MumfordTorsionAlgClosed` as hypotheses (the fields `uniformizationLeafAll`,
  `gagaMorphism` and `mumfordTorsionAlgClosed` of older textbook bundles, for example
  `HDec.HSyn.OpenTextbookLeaves10` in `ZInQKernel/OneProof/H/TailZ11.lean`).
  `ZInQKernel/Contrib/OneProof/R5fpCountLeHF.lean` imports it, supplies
  `uniformizationLeafAll_proof` in `EichlerBound.r5fpCountLe_of_two`, and
  gives readers of the count that take `GR56.R5fpCountLe`
  (`HDec.FS5NoCM.fibreComTrivialFull_of_leaves_hf'_le` and
  `HDec.FS5NoCM.fibreComTrivialFull_of_leaves_hf''_le`).
* `TailZ63` (which imports `ZInQKernel/OneProof/H/EichlerBoundCopy.lean`, itself importing
  `R5fpCountLeHF.lean`) reroutes the readers of the old count field through that copy, whose
  bundle `HDec.HSyn.OpenResearchLeaves38EB` types the field `gonzalezRotgerProp56X6` as
  `GR56.R5fpCountLe`. `HDec.HSyn.openResearchLeaves38EB_of_OpenResearchLeaves39` fills that field
  with `EichlerBound.r5fpCountLe_of_two` applied to the textbook fields `gagaMorphism` and
  `mumfordTorsionAlgClosed`. The generation `ZInQKernel/OneProof/H/TailZ64.lean` drops those two
  textbook fields: `HDec.HSyn.openTextbookLeaves16_of_OpenTextbookLeaves17` fills them with
  `ZInQ.Contrib.CloudB3W16Torsion.mumfordTorsionAlgClosed_proof` and
  `ZInQ.Contrib.OneProof.GAGAMorphism.gagaMorphism_proof`.
* At 583a46e94, the proof of `ZInQ.OneProof.frozenTarget` (`ZInQKernel/OneProof/Main.lean`)
  applies `HDec.HSyn.sixContactMin_of_open112` (`TailZ119`) for `ZInQ.SixContactMin`, and
  `ZInQ.Manuscript.PoleS12.HRankV1.poleCompleteness_of_rows_casselsIV_cplus` of the binders
  `es24`, `gzThm73NonTorsionAtLevel`, `atkinLiTwistNewform`, `hRC` and `hCT` for pole
  completeness. The proof term of `sixContactMin_of_open112` passes through the copy chain
  `ZInQKernel/OneProof/H/AbProjChain.lean` (`HDec.HSyn.sixContactMin_of_open110_vk_h_ab` down to
  `HDec.HSyn.sixContactMin_of_open104_cmj_vk_ab`), which hands over to
  `HDec.HSyn.sixContactMin_of_open101_cmj_vk`
  (`ZInQKernel/Contrib/OneProof/VonKanelReroute/Chain7.lean`) and from there down to
  `HDec.HSyn.sixContactMin_of_open82_nos_ds_vp_cmj_vk` (same file), which applies
  `HDec.HSyn.GR9.openResearchLeaves36EBCFSFU_y3x6_of_54SFU_y3x6_nos_ds_vk`
  (`ZInQKernel/Contrib/OneProof/VonKanelReroute/Chain4.lean`). That theorem sets the field
  `gonzalezRotgerProp56X6` to `EichlerBound.r5fpCountLe_of_two` applied to the `gagaMorphism` and
  `mumfordTorsionAlgClosed` fields of `openTextbookLeaves16_of_OpenTextbookLeaves17`, that is, to
  the two proofs above. The docstring of `sixContactMin_of_open82_nos_ds_vp_cmj_vk` says its
  CM-branch route reads no González–Rotger statement. At 583a46e94 none of the hypotheses of
  `r5fpCountLe_proof` is a hypothesis of `frozenTarget`: they are not fields of
  `HDec.HSyn.OpenResearchLeaves90`, `HDec.HSyn.OpenTextbookLeaves18` (which has no fields) or
  `HDec.HSyn.OpenAddedLeaves31`, nor among the binders `hRC`, `hCT`, `es24`,
  `gzThm73NonTorsionAtLevel` and `atkinLiTwistNewform`, and `docs/one-proof/OPEN.md` does not list
  them.
* `GR512Bridge.lean` imports `Order` and no other module of this directory: its
  `GR512Bridge.N1.O_maximal` (`LeafQM.O` is a maximal order of `B`) uses `nrd` and `trd`.

## Assumptions and readings

* `conjRel_card_le` takes only the hypotheses of its statement (`hk`, `hR`, `hc`, `hh`); the
  intermediate results also take a `QBasis R`, which `exists_qbasis` supplies. No leaf or named
  Prop enters.
* Only the inequality is proved. Eichler's equality
  `#(Emb(R, 𝒪)/𝒪^×) = h(R) · ∏_{p ∣ 6} (1 − (k/p))`, the Prop `GRCountX6.EichlerOptEmbCount6`
  (stated for totally complex `k`), is neither proved nor used here.
* Readings of the definitions: `conductor R` (`LeafQM.AV.conductor`) is the additive index
  `[𝒪_k : R]`, `0` if infinite; `b(k)` is `inertCount6 k`, defined by `p𝒪_k` prime for `p = 2, 3`.
  The docstring of `inertCount6` (`ZInQKernel/HDecomp/QM/Leaves.lean`) identifies it with
  `b(R) = #{p ∣ D(R)}` for an order of conductor prime to `6`;
  `GR512Bridge.isPrime_span_iff` proves that, for `R ≤ 𝒪_k` and `p` prime to the conductor of `R`,
  `pR` is prime in `R` iff `p𝒪_k` is prime in `𝒪_k`.
* Research notes: `docs/research/eichler-bound.md` (the mathematics in section 2, the files in
  section 3) and `docs/research/gr56-prove.md` for the injection `GR56.cmMap` behind
  `GR56.card_cmSet_le`.
