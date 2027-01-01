# Verification checklist

Use Lean 4.34.1 core/Std only, with no mathlib, sorry or project axioms.
Choose the mathematical increment using [PROOF_STRATEGY.md](PROOF_STRATEGY.md).
This checklist verifies that increment; passing it alone does not establish
that the selected theorem advances the historical target.
Run from the repository root:

```sh
lake build
lake build BarrowLib
lake build ClassicsLib
lake build ModernLib
lake build NewtonLimitDynamics
lake build Reverse
lake env lean research/CheckReferences.lean
lake env lean scripts/inspect_graphs.lean
sha256sum -c docs/SHA256SUMS
git diff HEAD --check
```

The default build also compiles the `Verification` target (frozen statements
and the rational-time certificate). The kernel replay, toolchain hashes and
checker controls are described in
[Kernel replay, frozen statements and checker controls](#kernel-replay-frozen-statements-and-checker-controls).

The default build alone is insufficient. `CheckReferences.lean` inspects
compiled project constants: it permits only propext, Classical.choice and
Quot.sound in safe declarations, propagates anachronical use through types,
bodies and private helpers, classifies historical sections by source position
relative to the five-line `ANACHRONICAL PROOFS` header, and verifies the
opening `Modern dependency score` comments against compiled transitive
dependencies. Passing does not discharge geometric or mechanical premises.
Compiler-generated auxiliaries, including the equation lemmas that `simp`,
`rw` and `unfold` realize on demand, are classified at their parent
declaration's source position; they depend only on that declaration.

After changing a proof, build, refresh the score comments, rebuild (inserted
comments shift source positions) and check:

```sh
lake build
lake build BarrowLib
lake build ClassicsLib
lake build ModernLib
lake build NewtonLimitDynamics
NEWTON_WRITE_PROOF_SCORES=1 lake env lean research/CheckReferences.lean
lake build
lake build BarrowLib
lake build ClassicsLib
lake build ModernLib
lake build NewtonLimitDynamics
lake build Reverse
lake env lean research/CheckReferences.lean
```

The refresh edits proof comments in place. Types and private helpers are
traversed; Lean infrastructure, generated auxiliaries and the proof itself are
excluded. A score describes repository classification; it cannot establish
the original attribution of a result.

## Encoding migrations

For the authorized 4.34.1/Rat migration, compare the scratch baseline of all
project theorem names/types and historical `#print axioms` reports before
changing representation. The toolchain-only stage must retain statements and
named theorem counts; later Rat stages must preserve mathematical meanings
and historical names. Distinguish printing changes from statement changes.
Keep baseline outputs in scratch, and report representative-sensitive stop
conditions. Core arithmetic is outside project M/H scores; exact historical
attestations remain a separate source obligation. No migration or relocation
earns completion credit. Time the same six warm builds before and after.
The temporary bridge must prove the Rat roundtrip, equiv/order/positive
correspondences and operation laws, with durationDifference sigma tau mapping
to tau - sigma. Relocated negation/time-difference definitions retain their
bodies and fully qualified names; existing historical statements and axiom
sets must remain unchanged at this additive stage.

Replace deprecated names with the names in Lean's messages using the patch
tool. Require zero deprecation warnings across all six builds. Compare the
cleanup's theorem names/types and counts with its immediate predecessor and
the frozen Stage 0 baseline, identifying previously authorized Rat changes
separately. Do not suppress warnings. Remove unused simp arguments as each
module migrates, requiring no warnings in migrated modules; restore any
argument whose removal breaks a proof and report its location. After Stage 3,
sweep the remaining files in one commit and report warning counts by kind.
The deprecation-only increment leaves the current README theorem/dependency
counts unchanged. Its six-build warning census changes deprecations from
70 to zero, while retaining 543 unused-simp and five proposition-as-definition
warnings for their authorized migration/sweep stages. The initial 4.34.1
census was 545 unused-simp warnings in 107 files; RationalExhaustion's Rat
rewrite removed two before the deprecation cleanup.
FiniteGrowth's migration removes one more unused-simp warning. Its uniform
bound and numeric counterexample remain checked, with the controls stated as
anonymous examples. No removed simp argument has needed restoration so far.
RationalTolerance retains one shared weak bound over Rat; positivity and
strict control close inline. Verify equality of the old and new tolerance
values in scratch as well as the theorem/axiom dumps and all six builds.
RatUltimateScaling is proved directly over Rat. Retain the legacy higher-order
API until its callers can change domains together; normalized sampling is not
a reverse bridge for arbitrary representative-sensitive Fraction functions.
Scratch checks distinguish equivalent representatives and verify that the
example vanishes on every normalized representative. They do not by themselves
formalize a full limit countertheorem. No equivariance premise may be silently
added to a historical statement.
FiniteSequenceGap's carrier parameter removes unused coordinate imports; its
four callers convert only scalar distance values. Verify their public types
and all historical axiom reports unchanged, together with the existing
harmonic-time scope harness. Actual state representatives must not change as
a side effect of migrating this estimate.
RationalIntervals removes six redundant helpers and defines the midpoint over
Rat. Legacy state inputs keep their original midpoint expressions until those
domains migrate. The monotone-rectangle and magnitude-content harnesses pass,
and historical theorem types and axiom reports are unchanged. The finite-gap
rewrite removed two unused-simp warnings; interval bisection removes seven
more. The current six-build census is 533 unused-simp, zero deprecation and
five proposition-as-definition warnings. No simp argument has been restored.
The subsequent active scalar-power cutover removes two more unused-simp
warnings, leaving 531. FiniteAccumulation and FiniteRecurrence retain legacy
sections and are not yet fully migrated modules. Check that factorPower is
core Rat, that only scalar bounds cross the bridge, and that both final
uniform-error statements and all historical theorem types/axiom reports are
unchanged. The regional-accumulation harness passes. Two named helpers are
deleted (one core duplicate, one redundant transport wrapper); the shared
lower-bound induction and necessary temporary fpower correspondence remain.
FiniteRecurrence is subsequently fully migrated to Rat: require zero warnings
in it and Common/FinitePowers. Six old helpers are removed; the shared power
induction and fpower correspondence move, and one temporary legacy bound
adapter is added. Check the old/new recurrence values by a scratch induction
for arbitrary signed coefficients. Every ofRat output at these call sites
must remain a numerical bound, never a state/callback/duration/count input.
All six builds and the regional accumulation, regional construction and
given-trajectory controls pass. Historical theorem types/axiom reports and
final uniform-error types remain unchanged. The warning census is now 524
unused-simp, zero deprecation and five proposition-as-definition warnings.
No removed simp argument required restoration.
The subsequent Lemma II/III nonmonotone ratio increment removes six flagged
simp arguments from MagnitudeContent/UniformRectangles, plus three from the
touched uniform-rectangle harness. Require all four touched library/historical
modules and that harness to be warning-free. Declaring the existing
rationalMultiples proof as a theorem removes one proposition-as-definition
warning and increases the measured theorem count by one without new mathematics.
The six-build census is 518 unused-simp, zero deprecation and four
proposition-as-definition warnings. No removed argument needed restoration.
The subsequent nonmonotone free-staircase increment removes two flagged
arguments from RationalBoundary. Its own build, UniformRectangles,
CorollaryI and the expanded scope harness have zero warnings. The six-build
census is now 516 unused-simp, zero deprecation and four proposition-as-
definition warnings; none was suppressed or required argument restoration.
Existing theorem names/types and all 232 preceding historical axiom reports
are unchanged; six new proof declarations include two historical clients,
whose reports use only propext, Classical.choice and Quot.sound.
The matched-family increment adds no warnings: both touched proof modules
and the expanded scope harness remain warning-free. The global census remains
516 unused-simp, zero deprecation and four proposition-as-definition warnings.
Three new named proofs are P; all previous theorem names/types and 234 preceding
historical axiom reports remain unchanged, with only the standard Lean axioms
in the two new reports. No warning options were added or simp arguments restored.
For provenance rows, require S + R + P + U to equal the same compiled proof
tree shown in the measurements; wrapped scratch output must not skip rows.
The matched-family ratio increment preserves all 2,430 existing theorem
names/types and 236 historical axiom reports. Seven named proofs are added,
six historical, using only the standard Lean axioms. All four touched proof
modules and the uniform-rectangle harness have zero warnings. Removing five
flagged simp arguments makes the reused magnitude-content harness warning-free
too, with no restoration or warning suppression. The six-build library census
remains 516 unused-simp, zero deprecation and four proposition-as-definition
warnings. All 1,181 dependency score comments remain unchanged.

The subsequent whole-figure increment preserves all 2,437 existing named
statements and 242 historical axiom reports, adding twenty P proofs and four
historical reports with only standard Lean axioms. All six builds pass;
1,181 score comments remain unchanged. The touched shared and historical
modules and new harness have zero warnings. The global census remains 516
unused-simp, zero deprecation and four proposition-as-definition warnings;
no warning suppression or simp-argument restoration is used.

The affine/contact increment preserves all 2,457 preceding named statements
and 246 historical axiom reports. Fifteen shared P proofs and two own-edition
clients are added; the new historical reports use only standard Lean axioms.
All six builds and the expanded whole-figure harness pass. All 1,181 scores
are unchanged. New/touched modules have zero warnings; the global census
stays at 516 unused-simp, zero deprecation and four proposition-as-definition
warnings. No simp argument is restored or warning suppressed.

The graph-free increment adds eleven shared P proofs and four edition-local
P clients. Require the new module, both historical modules and
`corollary1-solid-figure-2026-10-10.lean` to compile without warnings. The
control constructs actual non-graph inner/outer unions, finite dissection and
content assignments from the explicit convention, positive local rectangles,
outside separation and shrinking reciprocal widths. Isolated-point,
outer-spike and shrinking-hole controls qualify the conclusions. Compiled
traversal requires each own Lemma III, finite addition, maximum-width bound,
exhaustion and missed-rectangle comparison, rejecting foreign/modern use.
Historical construction of those certificates remains open; the bounded
Astra code inspection was interrupted by its usage limit after reporting that
obligation, so do not describe it as a completed final audit or certify 100%.
All six builds and both whole-figure harnesses pass. The 2,474 preceding
named theorem statements and 248 historical axiom reports are unchanged;
fifteen named proofs and eight historical reports (four generated helpers)
are added, with only standard Lean axioms. CheckReferences checks 6,723
project constants and the refreshed README rows. All 1,181 scores are
unchanged. The warning census remains 516 unused-simp, zero deprecation and
four proposition-as-definition warnings; touched modules/controls have none.

The uniform radial-chart increment (issue 3, 26 November) adds
`BarrowLib/Polygon/UniformMotionChart.lean` (seven P proofs), two P sequence
corollaries in `UniformRadialSector` and three P edition clients
`sampled_uniform_sector_area` in `AreaLaw`. All existing theorem statements are
unchanged (the frozen-statement module still builds); the new clients' axiom
reports contain only propext, Classical.choice and Quot.sound. A compiled
traversal of each client finds no `MonotoneRectangles.MonotoneOn`, no ModernLib
module, its own canonical fan law, `UniformRadialSector.caps_exhaust`, and for
1687 and 1713 its own `LemmaI.ultimate_difference_zero`. The touched modules
compile without warnings; the global census is unchanged. Controls:
`historical-motion-area-2026-10-07.lean` instantiates all three clients on the
satisfiable central motion through `UniformMotionChart.of_radialChart` and a
proved uniform modulus of its constant chart, including the 1687 client with the
actual difference-rule swept area; `historical-radial-sector-2026-10-07.lean`
applies the two sequence corollaries to the nonmonotone quadratic chart on
uniform partitions with a proved vanishing mesh, and proves that no
`MotionSampling.RadialChart` can describe that chart. No nonmonotone motion
with a constructed uniform chart is exercised, and the mechanical between-region
B for nonmonotone charts is not addressed by these clients.

The Lipschitz-chart increment (issue 3, 26 November) adds
`BarrowLib/Polygon/LipschitzCurveCover.lean` (27 P proofs, 5 private), five P
positivity/orientation/sector-difference proofs in `UniformMotionChart` and three
P edition clients `lipschitz_between_area_approximation`. Existing statements are
unchanged and the frozen module, now with 168 statements, builds. The clients'
axiom reports contain only the standard axioms; compiled traversal finds no
`MonotoneOn`, no ModernLib module, each client's own `polygon_triangle_equal` and
`LipschitzCurveCover.collar_cell_square`. `lipschitz-curve-cover-2026-11-26.lean`
proves the quadratic chart Lipschitz with `K = 1`, recovers its uniform modulus
from the Lipschitz bound, applies `cell_bounds` to the rising, repeated-node and
falling cells of the partition `0, 1/2, 1/2, 1`, and shows that the one-cell
partition with tolerance `1/10` violates the tolerance premise and the upper cell
bound at `θ = 1/2`. `historical-motion-area-2026-10-07.lean` instantiates the three
clients on the satisfiable central motion with its constant chart (`K = 0`). The
between-region area stays supplied, and no nonmonotone motion with a constructed
Lipschitz chart is exercised. Touched modules are warning-free.

## Kernel replay, frozen statements and checker controls

Added 26 November 2026 (issue 6). These checks verify existing proofs and the
checker itself; they earn no completion credit and change no historical
statement.

**Frozen statements.** [FrozenStatements.lean](FrozenStatements.lean) writes
out, with fully qualified names, the complete type of 160 named theorems as
they stood at `623afe6` and closes each with `@` and the theorem name; a
changed statement, hypothesis or binder type fails `lake build`. Coverage:
`sampled_radial_sector_area` and `mechanical_between_area_approximation` for
NATP00090 (`SectorFan.AreaRules`), 1687 and 1713
(`RadialSector.DifferenceAreaRules`), each with its separate between-area
hypothesis; NATP00089's finite equal-area and block statements; every public theorem of the 1687 and 1713 Lemma I–III sections
(including `given_time_exhaustion` and `finite_time_before_end_exhaustion`);
every public theorem of `CoupledPolygons`, `UniformRadialSector`,
`QuadraticSector`, `ReciprocalPhase` and `ArealBounds`; the two lower-bound
mesh lemmas of `MotionSampling`; and `RationalTimeSlope.common_seven`. The
three uniform-chart `sampled_uniform_sector_area` clients of issue 3 were
added on 26 November, so 163 statements are now frozen (168 with the later
Lipschitz additions). Seven
`rfl`/`Iff.rfl` checks fix `Vec3.cross`, `pairTerm`, `gauss`, `CapsEnclose`,
`Reproduces`, `EnergyRelation` and `ArealBounds.start`. The types were printed
from the compiled environment (`pp.fullNames`, `pp.numericTypes`) and compiled
back; `QuadraticSector.exists_fine` and `CoupledPolygons.example_nonzero_cancel`
are written by hand because their printed structure literals lose the type.
Unused instance and lambda binder names were replaced by anonymous binders, so
the module builds without warnings and without warning options. The
certificate formerly at `research/verification/rational-time-slope.lean` is
now the module [RationalTimeSlope.lean](RationalTimeSlope.lean). Both modules
form the `Verification` default target; they import the libraries and no
library imports them. CheckReferences and the README rows inspect only the
NewtonLimitDynamics import closure, so their counts are unchanged.

**Kernel replay.** In a clean copy of the checkout (no prior `.lake`), after
the six builds:

```sh
/usr/bin/time -p lake env leanchecker -v ClassicsLib BarrowLib ModernLib NewtonLimitDynamics Reverse research
```

`leanchecker` replays every compiled module under each prefix with Lean
4.34.1's own kernel; it is a second pass through the same kernel, not an
independent kernel. Result on the tree committed with this section
(sources of `623afe6` plus this verification layer): exit status 0, 236
modules replayed, wall 37.27 s (user 299.25 s, sys 88.34 s). Replayed and
compiled `.olean` counts agree under every prefix: ClassicsLib 8/8,
BarrowLib 75/75, ModernLib 109/109, NewtonLimitDynamics 23/23, Reverse 19/19,
research 2/2. The clean default build took 41.85 s (240 jobs). A long-lived
checkout can hold stale `.olean` files of removed modules (here
`.lake/build/lib/lean/NewtonLimitDynamics/Diagnostic/*`, from the 6 October
layout); `leanchecker` then stops with `incompatible header` on the first one,
so run the replay in a clean checkout.

No independent external kernel is available locally: no Nanoda, lean4lean or
lean4export binary is installed and there is no Rust toolchain to build one.
Installing one is outside this task, so no second-kernel replay is recorded.

**Hashes.** [LEAN-4.34.1-linux-x86_64.sha256](../docs/LEAN-4.34.1-linux-x86_64.sha256)
records SHA-256 hashes of `bin/lean`, `bin/lake`, `bin/leanchecker` and the
shared libraries they load (`libleanshared*.so`, `libInit_shared.so`,
`libLake_shared.so`), relative to the toolchain directory:

```sh
(cd "$(dirname "$(dirname "$(readlink -f "$(elan which lean)")")")" &&
  sha256sum -c "$OLDPWD/docs/LEAN-4.34.1-linux-x86_64.sha256")"
```

Recorded on Linux 7.0.0-44-generic x86_64 with elan 4.2.4 and Lean 4.34.1
(commit 5045d0056413266e57c625dcd7c365b10e377c52):

| Object | SHA-256 |
|---|---|
| `lean-toolchain` | `d5edba4e4b8faad9c1baeadb265716d20d03be4d1a2647dc5e35b0c0325bea7b` |
| elan proxy `~/.elan/bin/lean` | `e0f4b30b29c565625189744847dfef5f132b6322c5e452dbebfeae780c9749e5` |
| toolchain tree, 17,738 files: `find . -type f -print0 \| LC_ALL=C sort -z \| xargs -0 sha256sum \| sha256sum` | `a73f9239936ce77d625c3e9170c36029664ee431dcc8987ab1c0db1cc6d8c34a` |
| replayed `.olean` files, 236 files, 72,256,896 bytes: the same path-sorted listing inside `.lake/build/lib/lean` | `3262de7d0d8211d0d9cf9f82e312028615c1ef6f64f5d54d4334d444cb72deac` |

The build writes no `.olean.private` or `.olean.server` parts, and no external
export is produced, so there are no export byte counts to record.

The `.olean` digest depends on the checkout path. A clean build of the pushed
commit `3183562` in a directory of the same name reproduces the digest above
exactly; a clean build in a sibling directory whose name has the same length
gives `4464b33f72fb1323ed2fbfa7c186dfd930a6a988fa3a64f52beb4c7ace6cdcf0`. The
two trees differ in 99 of the 236 files, each by 6 bytes at equal file size:
`cmp` and `xxd` show the embedded absolute source path. Equal byte counts with
different hashes therefore have a mundane cause here. Compare `.olean` digests
only between builds at the same absolute path. The replay of that second tree
(the pushed `3183562`) also exits 0 with 236 modules (wall 38.03 s).

**Checker controls.** `scripts/check_verification_controls.sh` copies the
checkout (tracked and untracked non-ignored files plus `.lake`) into a fresh
temporary directory for each control, applies one mutation, requires the
mutated module to compile and requires the designated check to fail with the
expected diagnostic. It removes the copies on exit and compares the caller's
`git status --porcelain --untracked-files=all` before and after. Observed
results (38.8 s in total):

| Control | Mutation | Check and observed rejection |
|---|---|---|
| positive | none | `lake build`, `lake build NewtonLimitDynamics` and CheckReferences pass |
| changed statement | `ArealBounds.different_polygons : True := True.intro` | module compiles; `lake build research.FrozenStatements` fails with a type mismatch at `@...different_polygons` |
| changed definition | `ArealBounds.start` initial position `(1, 0)` → `(2, 0)` | `different_polygons` still compiles; the frozen `start = ((Fraction.ofInt 1, Fraction.ofInt 0), …)` check fails |
| added `sorry` | proof of `different_polygons` replaced by `sorry` | build passes with a `sorry` warning; CheckReferences: `uses forbidden axiom sorryAx` |
| fresh axiom | `axiom controlAxiom` used by a separate theorem | CheckReferences: `forbidden axiom NewtonLimitDynamics.Diagnostic.ArealBounds.controlAxiom` |
| anachronical import | `import ModernLib.Diagnostic.ArealBounds` in `Historical/LawI.lean` | the import alone passes CheckReferences |
| anachronical use | primary `Principia1687.Laws.controlPrimaryUse := ArealBounds.freeField_central` | CheckReferences: `anachronical dependency in primary declaration Principia1687.Laws.controlPrimaryUse`, path ending in the ModernLib definition `ArealBounds.freeField` used by the statement |
| caller checkout | — | `git status` identical before and after |

The anachronical path reaches `freeField` (a ModernLib definition in the
statement's type) before `freeField_central`; both are ModernLib seeds, so
either path rejects the primary declaration. These controls share the Lean
kernel and the checker under test; they show that the checks react to these
mutations, not that they catch every possible defect.

## Review the conclusion before accepting progress

Read the changed theorem's full statement alongside the previous result and
the exact historical passage. Identify the obligation it now proves and every
premise it still supplies. A new hypothesis containing the missing conclusion
does not discharge that obligation. A deliberately conditional theorem must
be reported with its conditions, including whether their joint realization
has been established in the intended domain.

Check that the historical client actually uses the new mathematical result
through the compiled dependency graph. Distinguish a new conclusion, a removed
premise and an enlarged domain from an edition wrapper or structural cleanup.
Counts describe all of those changes; completion estimates must reflect the
remaining mathematical work. Compare proof sizes only at the same scope:
one theorem versus one theorem, or a complete shared development versus another.
Neither a short proof body nor a smaller import graph establishes sufficiency.

## README measurements

The existing checker also reports source lines, source-declared theorems and
distinct theorem counts in compiled proof and import graphs, including each
ClassicsLib source file as well as the historical files. After rebuilding:

```sh
NEWTON_PRINT_THEOREM_COUNTS=1 lake env lean research/CheckReferences.lean
NEWTON_CHECK_README_COUNTS=1 lake env lean research/CheckReferences.lean
```

The print mode supplies Markdown rows for the README; the check mode rejects
missing, stale or duplicated measurement rows. Neither mode writes files.
Added 8 October 2026: the default axiom, taint and score checks retain their
previous behavior; these optional reports reuse their compiled graph.

Lines include comments, Latin and blanks. Named source theorems, including
private theorems, count once; definitions, anonymous examples, generated
auxiliaries and Lean/Std declarations are excluded from the theorem counts.
Proof trees include the file's own theorems and all project theorems reached
from its declarations, traversing types, definitions and private helpers.
Import trees include its own theorems and all project theorems available
through its compiled imports. Both primary and anachronical sections count.
The three library rows aggregate their own modules and entry point, with
dependencies counted once across the whole library.

Synthetic known-answer controls cover duplicate/shared dependencies, an
unreachable theorem, scope exclusion, definition traversal, empty inputs,
line endings, and rejection of a corrupted or duplicated README row. Live
controls check that both printed Lemma I before-end theorems are classified
in their owning source file. Compare direct counts and line totals with the
source; the proof/import distinction requires compiled dependencies. These
measurements describe existing work. The completion percentages separately
estimate work done / (work done + estimated remaining work).

`inspect_graphs.lean` regenerates `research/figures.md`, distinguishing
witness-specific source evidence, editorial comparisons, library imports and
direct formal uses. A missing source-comment edge does not establish
historical absence. Compare historical Latin with its named archived TEI,
including additions/deletions, omitted forme-work, source hashes and
witness-specific wording.

## Proof scope controls

`lake env lean research/verification/kepler-reflection-2027-01-01.lean`
checks the two area readings on a common partition, rational time
brackets, the lifted collision value, reflection versus passage
through the centre, both signs of nonzero energy in the regularized
transfer and the outward-sign requirement in the return comparison.

`lake env lean research/verification/chord-action-2027-01-01.lean`
checks equality in the pair-growth bound with unequal masses and grids,
a reversal with zero net displacement, the signed and unsigned readings
of a coarsened turn, the inscribed budget and a coarse cover of a finer
binary-time region with zero action and nonzero start gap.

`uniform-rectangles-2026-10-10.lean` checks the nonmonotone area-exhaustion
extension of both editions' Lemmas II/III and Corollary I. The graph
`|t-1/2|` is proved uniformly continuous and nonnegative, and is proved not
increasing on the unit interval. Actual dyadic partitions realize arbitrarily
small mesh; a returned delta gives a usable tail with both assigned-area
errors. Finite controls exercise the clipped lower height at zero and above
the tolerance, and refute the old endpoint lower enclosure on this graph.
Compiled traversal requires the edition's own new clients, actual finite
rectangle areas, the sum gap bound, X.1 halving and the finite magnitude-error
comparison. Foreign witnesses and ModernLib are rejected. No Lemma I use is
asserted for this alternative construction. The area convention and arbitrary
curved-area magnitude remain supplied; there is no nonrational model.

The same harness now checks four nonmonotone multiple-ratio clients, using
the valley's positive interior ordinate at c=1/4. The construction gives
a fixed contained rectangle, not an assumed area lower bound. An independent
containment calculation checks [1/4,9/32]×[0,1/8], area 1/256 and half-bound
1/512; the n=2 construction constants are q=1/1536 and cutoff=1/4608.
For every smaller positive height tolerance, the returned mesh threshold
has an actual dyadic tail; extracting it yields all six directed comparisons
for lower/upper, lower/assigned and upper/assigned areas. Zero and constant
1:2 brackets fail; the existing magnitude harness retains the shrinking-gap
constant-ratio rejection. Compiled traversal requires the constructed
positive rectangle, fine enclosing areas, the finite comparison, multiple
compatibility laws and each edition's own II-to-III chain, rejecting foreign
witnesses and ModernLib. A bounded sequential Astra review independently
compiled the rectangle/constants, zero/1:2 rejections and tiny-bracket control.
The review shares the rational arithmetic and kernel; curved-area existence
is not established. Do not report exact finite ratio equality or mesh-only
convergence with an arbitrary fixed height tolerance.

The same harness checks both editions' nonmonotone free-staircase clients
on that valley with actual shrinking dyadic meshes and height errors. Falling
joins belong to the higher left rectangle (and can lie outside the lower
right one); rising joins belong to the higher right rectangle. A height-one
staircase cannot approach the zero graph even with shrinking mesh. Compiled
traversal requires perturbed-node approximation, derived lower/upper height
distance bounds, rectangle distance control and actual-union membership;
foreign editions and ModernLib are rejected. A sequential Astra review
independently compiled rising/falling/equal-height joins, unreduced join
coordinates, negative-strip rejection, omitted terminal height and the
fixed-error rejection for arbitrary partition families. These checks share
the rational definitions and Lean kernel. The boundary result uses no area
assignment. Require explicit nonnegative errors, vanishing errors and mesh;
do not infer area enclosure from independent shrinkage. It also needs the
mesh–height relation of `fine_rectangles`. Fixed baseline/endpoint sides and
full topological perimeter remain outside the statement.

The matched-family controls instantiate both edition clients on the valley,
extract strictly increasing original indices and combine area/boundary bounds
at the same selected step after a common cutoff. Positive vanishing errors
and vanishing mesh are inputs; coupling, enclosure and error/boundary limits
are outputs. A negative control proves that dyadic partitions paired with
height tolerances one quarter of their widths fail upper enclosure on the
identity graph at every level, although both sequences vanish. Constant
positive tolerances fail the vanishing premise. Compiled traversal of both
matched clients additionally requires fine_rectangles, actual finite strip
areas, errors_vanish, rational_exhaustion and finite multiplication control;
foreign witnesses and ModernLib remain excluded. Astra independently compiled
a shrinking mismatched pair, an explicitly refined point inclusion, failure
of constant errors and the index inequalities for oscillating cutoffs. The
review shares core arithmetic and the kernel. State the selected pairing
as parts (indices m) with eps m, not eps (indices m). Classical choice gives
existence, not an executable selector. Do not infer nested refinement, fixed
sides or area existence.

The matched-family ratio controls instantiate both final edition clients on
the same valley and retain their exact returned indices. An anonymous proof
shows that the first lower sum is zero for any partition because eps(0)=8;
another combines all six directed 2:3 comparisons beyond one common cutoff.
Traverse all six new historical clients through types and proof bodies:
require the contained positive rectangle, rectangle-area monotonicity,
derived finite multiple comparisons, each edition's own II → III →
Corollary I chain, and the original matched enclosure/error/boundary proof.
Reject foreign witnesses and ModernLib. Astra's fresh compiled controls
allow an initially zero lower sum and reject unit ratios for positive
shrinking 1:2 sequences whose gap vanishes. The review shares core arithmetic
and the Lean kernel. The fixed positive lower bracket must be derived from
the geometric enclosure; a vanishing gap alone is insufficient. The shared
sequence theorem does not require curved HasArea, but the final clients do.
Do not infer exact finite ratio equality, full ratio calculus, abstract
positive A, fixed sides or area existence. All six builds pass; measured
times in order default/Barrow/Classics/Modern/Newton/Reverse are
1.412/0.307/0.305/0.306/0.306/0.306 seconds, versus
3.323/0.336/0.312/0.322/0.322/0.334 for the preceding increment; default
includes the changed-module rebuild, so this is not a clean-build benchmark.

`corollary1-whole-figure-2026-10-10.lean` checks the area-independent
whole-figure clients over an arbitrary supplied ordered coordinate field.
Controls include collapsed intervals, zero heights, repeated nodes, actual
baseline/endpoint sides, falling joins and an interior contact that fails
endpoint-only height bounds. Fixed-width meshes fail the shrinking premise.
A nonclosed line segment approaches itself but acquires an extra ultimate
point, checking the need for the derived separation theorem. Compiled traversal
requires each client's own Lemma III ordinate control, finite partition
coverage, rectangle and complete-edge approximation, separation and exact
ultimate equality, excluding foreign editions, De Motu and ModernLib.

Astra's fresh review found no defect and compiled independent repeated-node,
zero-height, nonmonotone-contact and outside-separation controls. It found a
finite edge trace can contain interior edges when nodes repeat: for nodes
[0,1,1,2] and heights [2,1,2], the join at (1,1) is interior to the union.
This does not affect the proved limiting conclusions. Do not claim finite
topological-boundary equality, arclength, an area construction or coordinate
completion. The review shares the Lean kernel and core arithmetic. The affine
and finite contact correspondence is checked below; source admissibility of
the whole-figure/regularity/contact description still prevents 100% completion.
The Latin geometric corollary does not itself demand a separate area
construction; those obligations remain in Lemmas II/III and area applications.
All six build times, in default/Barrow/Classics/Modern/Newton/Reverse order,
are 1.405/0.323/0.319/0.325/0.314/0.326 seconds, versus
1.412/0.307/0.305/0.306/0.306/0.306 previously. The default includes changed
module compilation; these are warm verification timings, not clean benchmarks.

The same whole-figure harness now checks affine transport with oblique and
reflected frames, rejects parallel frame directions and tests actual union
membership and outside points. Both source-shaped edition clients compile;
traversal requires their own whole-figure/Lemma III chain, proved inverse and
moduli, actual parallelogram identification, contact heights and two-side
boundary specialization. A curve ending on the baseline has no extra
positive terminal side; the constant-height alternative fails that endpoint
premise. Inscribed/circumscribed inequalities give both finite inclusions.

Astra's fresh controls additionally reject an actual parallelogram bounding-box
false positive and check exact transformed-singleton ultimate membership and
an independently constructed full-square coincidence under both orientations.
No defect was found. The checked affine/contact mathematics does not infer
whole-graph representation, uniform continuity or attained extrema for every
source figure. Historical admissibility remains open; Corollary I stays 85%.
The finite-edge versus finite-topological-boundary caveat still applies.
All six build times are 1.205/0.323/0.308/0.313/0.324/0.327 seconds in the
usual order, versus 1.405/0.323/0.319/0.325/0.314/0.326 previously; these are
warm verification timings, including changed-module compilation.

`magnitude-content-2026-10-09.lean` checks the enlarged assigned-area domain
of both editions' Lemmas II/III and Corollary I. Actual dyadic identity-graph
partitions realize the geometric/mesh premises for arbitrary supplied `A : Q`,
without an image-of-rationals assumption. The legacy adapter preserves the
partial area relation, accepts unreduced rational displays, and proves
zero-height approximation from the rectangle rule alone. A fixed-gap
enclosure is rejected as nonconvergent; a lexicographic infinitesimal control
rejects unit-halving exhaustion without the classical condition. The latter
is a comparison counterexample, not a model of every area rule.
Compiled traversal requires the edition's own enclosure, exhaustion and
Lemma I, the reused finite area proof and `Rules.unit_halves_exhaust`; foreign
witnesses and ModernLib owners are rejected. Only the rational magnitude
model is realized. The arbitrary magnitude domain and geometric area
convention remain supplied, with no constructed nonrational area model or
general magnitude-ratio theorem. A bounded sequential Sol review found no
blocking issue in the pullback and comparison proof. These checks share the
kernel and rational arithmetic and do not establish general area existence.
The Greek X.1 and V.4–5 archive companions record the selected reading and
the exact classical-premise/source boundary.

The same harness also checks the integer-multiple unit-ratio extension of
both editions' Lemmas II/III. Its dyadic identity patch has zero first lower
sum and a positive interior rectangle; all four general assigned-magnitude
clients compile and a returned tail yields an actual 2:3 comparison.
Equal positive constants pass. Zero/zero, constant ratio 1:2 and shrinking
areas with ratio 1:2 are rejected; the last case has a proved vanishing gap.
Compiled traversal requires the shared bracket derivation, multiple-order
proofs and explicit compatibility laws, rejecting foreign witnesses and
ModernLib. The supplied order laws have a rational realization and contain
no ratio convergence premise. A bounded sequential Sol review found no
invalid implication. The result concerns eventual comparisons for each fixed
unequal positive integer pair, not exact finite Euclid V.5 equality, a full
ratio calculus, a separate abstract `positive A` conclusion or area existence.

```sh
for check in research/verification/*.lean; do
  lake env lean "$check" || exit 1
done
lake env lean research/verification/harmonic-cover-2026-10-04/reference.lean
lake env lean research/verification/harmonic-cover-2026-10-04/comparator.lean
```

The deliberate corruption must fail:

```sh
lake env lean research/verification/harmonic-cover-2026-10-04/corrupted-comparator.lean
```

The expected rejection is `decide` refuting the radius equality whose
numerator was increased by one; treat an import error or timeout as a broken
control. The reference/comparator share the model and Lean kernel, so they
check the proposed formula's implementation rather than independent geometry.

Each harness's opening docstring states what it controls. An `AreaRules` or
`DifferenceAreaRules` argument is an explicit geometric premise; a control
with that argument does not prove that such a convention exists. Complete
hypotheses live in the owning declarations. Results, the latest verification
record and open obligations live in [STATE.md](STATE.md).

`lemma3-staircase-boundaries-2026-10-09.lean` distinguishes explicit step
edges from filled endpoint boxes. It rejects both an interior box point and
the false final rise above the last lower rectangle, includes internal joins
in adjacent/repeated cells, and transports equivalent rational coordinates.
Flat graphs and a collapsed interval are allowed. A nonzero identity graph
with actual dyadic partitions realizes continuity and mesh exhaustion; the
reverse approach estimate reaches the omitted final graph endpoint on a
usable tail. Compiled traversal requires each edition's own rectangle-cover
theorem, the node/sandwich proofs, all four node/box inclusions and both actual
rectangle-union inclusions. It excludes foreign witnesses and ModernLib by
compiled module ownership. The new argument uses no area assignment and
claims no fixed-side, full topological perimeter or arclength conclusion.

`classical-comparisons-2026-10-08.lean` checks the two arithmetic comparisons:
empty/repeated collections and a composite common-multiple-plus-one for
Euclid, and unreduced/signed ratios and the necessary denominator restriction
for √2. Compiled traversal requires the prime-divisor/product and parity/halving
helpers and excludes BarrowLib, ModernLib, Newton and mathlib. These checks
share Lean core arithmetic and the kernel; the source-level mathlib review
does not claim to enumerate that library's compiled transitive dependencies.

`lemma2-3-monotone-rectangles-2026-10-06.lean` checks the positive-base and
interior-positive mutual-ratio increments. For `g(x)=1+x²`, exact aliased-node areas `9/8` and
`13/8` give ratios `9/13` and `13/9`; the perturbed ratio `10/13` is rejected.
Repeated nodes, unequal cells, constant graphs and zero-area degeneracies
exercise the finite base bound. All four printed-edition clients are applied
without a curved-area assignment. Compiled traversal through types, bodies
and private helpers requires their own edition's reduction and exhaustion,
excluding foreign witnesses and ModernLib. The pair `2^-m`, `2*2^-m` has a
vanishing gap and positive terms, but its ratio remains `1/2`; a Lean proof
rejects the unit-ratio conclusion without a uniform denominator bound.
The same harness now proves all four interior-positive edition clients apply
to the zero-base square patch, with no assigned curved area. Its fixed interior
rectangle at `c=1/2` has area `1/8`, with half-area `1/16`. Compiled traversal
requires each new client to use the derived denominator bound and the existing
ratio proof, as well as its own edition's reduction/exhaustion. The repaired
tail interface returns an actual offset; a delayed sequence has five initial
zeros yet supplies a positive term from the returned tail, and is rejected by
the all-index predicate. The shrinking-sequence control now rejects the
eventual-ratio conclusion for every offset, catching vacuous tail statements.
Earlier positive-cell and lower/upper-tail positivity controls are retained.
These controls share the kernel and rational definitions with the theorem;
they do not construct an area convention or the area of an arbitrary curved
figure. The zero-base mutual finite-area ratios are proved in the stated
interior-positive monotone rational domain.

`sector-difference-2026-10-07.lean` checks actual fan, connector and filled-strip
membership/exclusion, equivalent point displays, the strict half-plane bound
and unsigned areas for reversed/collapsed triangles. Its written rational-root
argument is not a Lean-certified exclusion of every matched parameter.
`motion-sampling-2026-10-07.lean` checks a displaced terminal connector and its
nonzero area, zero-time/inertial controls and the filled cover. Its compiled
dependency checks require each new historical client to use its own canonical
polygon, and each eventual sector-area client its own finite geometric proof;
foreign witnesses and ModernLib dependencies are rejected. Each new eventual
sector-difference client must also use its own triangle chain to derive
orientation and the proved FanDifference inclusion. The separate
full-turn union/multiplicity falsifier remains in `sector-unions-2026-10-07.lean`.
Each new assigned-full-cover-area client must additionally use its own
preceding sector-inclusion client, the proved terminal triangle square cover
and the finite square-union area construction. Concrete motion controls
check `K=19/16`, radius `19/32` at level 1, and full budgets `361/32` and
`361/64`, while retaining the explicitly noncentral control curve.
Each new mechanical/given-curve cover client must use its own preceding
mechanical/sample cover client, the derived radial collar bound and the
full-chart sector identification. Each conditional B-area client must use
its own preceding curve-cover client. Traversal includes types and helpers.

`triangle-exchange-2026-10-08.lean` checks finite simplex exit with signed
inserted coordinates, rejects an excessive scale and an invalid total, and
exercises independent, collinear, reversed radial order and coincident rays.
Its displaced one-cell difference point belongs to neither the mechanical
sector nor terminal connector; the derived cover therefore supplies actual
square membership. The general many-cell inclusion is checked separately.

`fan-difference-2026-10-08.lean` exercises the general geometric inclusion
with both strict orders of boundary-crossing cells, a collapsed first cell,
and a terminal-only point proved to lie outside every filled cell. The
symmetric form, nonmonotone intermediate radii and zero-group-weight
convexity are included. These shared-kernel controls do not assign an area
to the sector-union difference or the square-cover union.

`box-cover-area-2026-10-08.lean` checks the separate square-union area
construction under the explicit existing `TriangleContent.AreaRules`
translation-and-cut convention. Two overlapping unit-radius squares have
area `6` by a different vertical dissection, while their summed budget is
`8`; an assignment of area `8` is rejected. Duplicate squares have area `4`,
and zero-radius, negative-centre, closed-lower-edge, reversed-box and empty
cover controls are included. The general construction supplies the overlap
assignment and bound, and the motion client supplies vanishing cover areas
without motion or curved-area hypotheses. These controls share the kernel
and coordinate definitions; they do not prove a model of the convention,
subtraction-only sufficiency, or the actual mechanical/curve difference B.

`radial-triangle-cover-2026-10-08.lean` checks thin triangles with
`p=(2,1)`, `q=p+(0,2^-j)` and derived covering radius `4*2^-j`, including
all rational barycentric points, the upper vertex, origin, reversed vertex
order, a negative determinant, final cells and a collapsed origin triangle.
A displaced point rejects zero radius. Distinct joined-square groups force
both branches with points excluded from the other group. These are shared
kernel geometry controls, with no area-existence or curve-B conclusion.

`motion-curve-cover-2026-10-08.lean` checks the sharp collar-cell bound
`9/16`, equivalent representatives and a collapsed slope interval. For
`g(theta)=1+theta`, the nonlinear point `(9/8,9/64)` lies in the actual curve
sector outside its chord. Exact controls check the mechanical coefficient
`43/16`, collar coefficient `195/16`, combined coefficient `367/64`, and
budgets `134689/512` and `134689/1024`. Under acceleration `(0,2)`, the
given quadratic curve `(1+t,t+t²)` has terminal point `(5/4,5/16)` outside
its level-zero mechanical sector; the point belongs to the new cover and
rejects zero radius. The force is explicitly noncentral. This finite
quadratic control does not construct its full Conditions/RadialChart witness
or assert a Newton area law. The constructed square-cover areas are exercised
under the existing explicit translation-and-cut premise.
`historical-motion-area-2026-10-07.lean` exercises all three new historical
cover and conditional B-area clients on its already proved satisfiable
central inertial motion and full chart. B-area existence remains supplied.
These controls and the sequential Sol review share the rational definitions
and Lean kernel with the proof; neither establishes a model of AreaRules.

`area-domain-2026-10-08.lean` exercises the relative countermodel for the
unchanged `TriangleContent.AreaRules`. Both nested triangles retain their
areas `1/2` and `1`; points `(1/2,1)` and `(1/4,1/2)` belong to their
actual difference, which excludes the origin and has no minimum first
coordinate. The restricted convention therefore assigns that difference no
area. The existing separate `DifferenceAreaRules` does assign it `1/2`,
and assignment `1` is rejected. Assigned nonlinear radial sectors and actual
square-union areas are retained. A bounded line-segment predicate using only
the exact fraction display `0/1` at its left endpoint falsifies raw minimum
preservation under translation; representative invariance repairs the
restriction. Fresh sequential Sol controls exercise negative and collapsed
triangles, noncanonical translation, each minimum-union branch and an
incorrect empty-set area. These controls share the kernel and rational
definitions; the countermodel is relative to a supplied initial convention,
not a construction of one or a theorem that every historical B fails.

## Isolated source attestations

For Nine Chapters/FractionRules, verify each theorem's positive-input or
signed-whole domain against the separate 術 and commentary witnesses. Check
archive SHA-256, its ten S/R classifications and compiled dependency isolation.
The file uses core only; its presence at the ClassicsLib entry point must not
route existing historical proofs through its theorems. Source availability
and proof completion are separate, and no percentages increase for this work.
