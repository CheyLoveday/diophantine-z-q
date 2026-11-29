# rcleaves-typecheck-1128

Report: docs/research/rcleaves-typecheck-1128.md. Log: scratch/rcleaves-typecheck-1128/log.md. Base main
b8f901a1d. All 13 build targets built at the base, with no source edits. 10 scratch check files were run (11 runs);
every claim's final check passed except the forward-only G-3 attempt, which was expected to fail, and two
documented failed attempts were corrected (a wrong namespace; a `push_cast` step). No manuscript error was found.

Main result. Neither faithful-pin rewire is shown equivalent to its field. Relative to the unformalized collapse
condition E (a genuine one-stage residue fibre at every odd height-one prime): HPK ⇔ PrimRegularityInputs and
ILP ⇒ HPK (CHECKED). HPK ⇒ ILP is OPEN (needs R10, realizations of ILP's pinned finite fibres). So, relative to E,
R1 and R2 are at least as strong as the current fields; without E no implication between ILP and HPK (RP and R) is
proved in either direction. Neither is shown equivalent or weaker, so as it stands neither is admissible as a
same-count swap; the ruling is the owner's.

- 1 R1/R2: consumers CHECKED; ILP, HPK ⇒ PRI and RP, R ⇒ RL CHECKED; under E: HPK ⇔ PRI, R ⇔ RL, ILP ⇒ HPK,
  RP ⇒ R CHECKED; reverse directions OPEN.
- 2 S15: the trap also reaches HPK once tied to 2-power-torsion data (`regularityInputsHPKActual_iff`, CHECKED).
  ILP with u ≠ 0 gives, at every odd height-one prime, some retained limit whose finite fibre has H¹ ≠ 0, but the
  existential is untied to ILP's own witness (CHECKED); for ILP's pinned finite fibre this is OPEN. Whether ILP
  forces u = 0 is OPEN (missing: the Λ-adic module at 𝔭 and its cohomology). S16/R6: R6 is weaker (CHECKED).
  The base_zero consumers close under R6. height_one and clearing close with the premise
  `SelmerCorankOneOverK ℓ D.kfin` (the premise is sufficient (CHECKED); its necessity is read, not checked), which
  the skeleton has where it uses them (Skeleton.lean:152), so R6 needs that premise added to RCSteps.height_one and
  RCSteps.clearing.
- 3 G-2: composition and seed placement (exactly the HasReference types) CHECKED; the converse is OPEN
  (BudgetRealization). E-9: pinned ⇒ current CHECKED. Every BinaryFamily 0 is constant (new, CHECKED). The cube
  clause at N₀ = 0 is "every partitionable corank-zero d is odd, squarefree and a unit" (CHECKED). The fixed
  Kato route gives bullet 2 (CHECKED); the ecurve route's check does not state bullet 2. current ⇒ pinned is OPEN.
- 4 G-3: the equality conjunct, or the reverse inclusion alone, gives EvenUpperRC11Inputs W (CHECKED). The
  forward-only sketch fails to elaborate (error kept).
- 5 Departure 28: the brief's coord_regular term elaborates. hprimId's regularity is redundant: the scan's premise
  that the other fields cannot derive it (D-BZ5) is REFUTED (c05b). Departure 28 shrinks to the interface
  identification; reword it as a definition.
- 6 G-1 bridge and companion route: both compositions CHECKED.

Remains: `E`; R10; the RCSteps premise for R6 (the owner's call); the converses of G-2 and E-9.
Known issue: the first c03 run started while build 10 was still running, so two Lean processes overlapped for
about a second (logged).
Known issue: the run kept neither the item order nor one commit per item (items 1-2 share one commit, items 3-5
another; item 5's check ran before items 3-4). No result depends on it.

The run's report and log were final at its item 6 commit, with this note committed on top; the review fixup
revises all three.
