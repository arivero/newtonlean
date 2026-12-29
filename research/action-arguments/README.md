# Action-constant arguments

This folder collects candidate arguments for, or against, a nonzero universal
action constant drawn from analysis of the *Principia* and its antecedents.
It belongs to the separate diagnostic layer of GOALS.md ("Action hypothesis
and its possible rejection"). No file here supplies a premise to a historical
proof, and no argument is promoted to a result without a checked theorem.

## File naming

`YYMMDD<model>v<version>Arg<NNN>.md`

- `YYMMDD`: date written (e.g. `260922` = 22 September 2026).
- `<model>`: the model that proposes the argument (e.g. `opus5.5` for Claude
  Opus 5.5; `gpt6sol` for GPT-6 Sol).
- `v<version>`: revision of that argument by that model.
- `Arg<NNN>`: argument number, shared across models so that critiques and
  revisions of one argument keep its number.

Each file states its verdict (`supports` with its scope — the kind, the
location, or the scale of a constant — `against`, or `inconclusive`), the sources and checked Lean results it uses, the status of
every step (`explicit_dependency`, `implicit_dependency`,
`modern_reconstruction`, `editorial_interpretation`), and which GOALS.md tests
it passes: positivity, finiteness, partition stability, system independence,
and action-rescaling freedom.

## Index

| File | Proposer | Verdict | Summary |
| --- | --- | --- | --- |
| [260922opus5.5v1Arg001.md](260922opus5.5v1Arg001.md) | Claude Opus 5.5 | against (for the routes checked) | Every checked finite refinement residual vanishes linearly with the mesh; the constructions select no action floor |
| [260922opus5.5v1Arg002.md](260922opus5.5v1Arg002.md) | Claude Opus 5.5 | inconclusive; fails system independence | Proposition IV Cor. 1 (with 1713 Cor. 7): inverse-cube circles are the one power law with a common areal velocity, `√(m*k)`, which also bounds the Prop. IX spirals; the action is system-fixed |
| [260922opus5.5v1Arg003.md](260922opus5.5v1Arg003.md) | Claude Opus 5.5 | inconclusive; locates, derives none | Prop. XLI Cor. 3 and XLV Cor. 1: the inverse cube bounds centre-avoiding motion, where the finite-force premise holds; for that law the boundary is the action `√(m*k)`, for gravity it is zero |
| [260922opus5.5v1Arg004.md](260922opus5.5v1Arg004.md) | Claude Opus 5.5 | supports the kind; value undetermined | De Motu *momenta* → 1687/1713 *particulæ* and ultimate ratios; new 1713 Prop. I Cor. 1 (velocity × perpendicular). The construction's exact invariants that survive every mesh and every force (phase area, areal product) are actions |
| [260922opus5.5v1Arg005.md](260922opus5.5v1Arg005.md) | Claude Opus 5.5 | supports the location | Hyp. 4 → Lemma 2 → Lemma X *vi regulari* → 1713 *Vi finita … continuo augetur vel continuo diminuatur* with new Cor. 3–5; finite enclosure holds under the clause and fails without it; a nonzero action limits the law to `t ≳ (mħ/F²)^{1/3}` |
| [260922opus5.5v1Arg006.md](260922opus5.5v1Arg006.md) | Claude Opus 5.5 | supports that the scale is an action | 1713 *Vi finita* (Lemma X) and *curvaturam finitam* (Lemma XI) bound one local action `p·ρ_F`; Newton compares with circles, without a unit; the quasi-classical condition is `p·ρ_F ≫ ħ` |
| [261004gpt6.1solv1Arg007.md](261004gpt6.1solv1Arg007.md) | Sol 6.1 | supports action dimension; system-dependent scale | Exact finite Galilean area/potential proportionality and harmonic correction terms; polygon–curve identification remains separate |
| [261005opus5.5v1Arg008.md](261005opus5.5v1Arg008.md) | Claude Opus 5.5 | supports the location and kind; value external | In Newton's cell `Δt·ΔV` (actual point against inertial continuation) is impulse × sagitta, `F²Δt³/m`; `ħ` meets it at Arg005's `t_* = (mħ/F²)^{1/3}`, matching the neutron gravitational quantum scale; classical scales stay free |
| [261125gptcodexv1Arg009.md](261125gptcodexv1Arg009.md) | GPT (Codex), written up by Claude Opus 5.5 | supports a common unit across an interacting pair; value undetermined | Two calibrated bodies with diagonal kinetic terms, a non-constant reciprocal force and one stationary phase functional must share one action constant; the constant force is the exact boundary case; one Lean counterexample per dropped premise |
| [261125gptcodexv1Arg010.md](261125gptcodexv1Arg010.md) | GPT (Codex), written up by Claude Opus 5.5 | inconclusive; a bound only under orbit restrictions, value system-dependent or imported | Equal swept areas compare no polygons without a common force; the inverse-cube `√(mk)` bounds `\|L\|` only for collision-free or apsis-released orbits; the Planck matching imports `ħ` through `ℓ_P` and bounds an areal velocity |
| [261201gptcodexv1Arg011.md](261201gptcodexv1Arg011.md) | GPT (Codex), from a Gemini proposal | supports the quadratic kinetic form modulo affine terms, scale free | Positive rational straight subdivision and a two-cell Galilean boost test characterize all homogeneous one-dimensional cell weights. |
| [261201gptcodexv1Arg012.md](261201gptcodexv1Arg012.md) | GPT (Codex) | supports a common mass coefficient in the boost response | A calibrated spring allows a free relative kinetic term. Two positive matrices give the same spring motion. A specified one-body load distinguishes them even with uncalibrated amplitude, and a fixed spring gain then determines the matrix. |
| [261212gptcodexv1Arg013.md](261212gptcodexv1Arg013.md) | GPT (Codex) | supports a conditional action window | A finite range bounds angular action above. A specified short clock, length and area bound it below. Linear stability and binding give different cutoffs. |
| [261212gptcodexv1Arg014.md](261212gptcodexv1Arg014.md) | GPT (Codex) | supports stable subdivision at a supplied action | Half the free kinetic term suffices for energy control on every real-time grid. A single free mode attains the weak error bound. |
| [261223opus5.6v1Arg015.md](261223opus5.6v1Arg015.md) | Claude Opus 5.6 | supports a positive unit common to all bodies in contact with a medium of finite heat; value undetermined | Conservation of the means in a lasting equilibrium holds in single cases, and the recoil of single quanta bounds the laws of place and momentum together. The algebra is checked, the physical premises are hypotheses. |
| [261224opus5.6v1Arg016.md](261224opus5.6v1Arg016.md) | Claude Opus 5.6 | supports amplitudes, if a finite step of Newton's polygon consists of equal parts; accepts every positive unit; value undetermined | One step of the polygon exchanges the two sides of a rectangle, so it has no half among central motions, and possibilities add nothing. With amplitudes the exchange has a half. The algebra is checked, the premises are hypotheses. |
| [261229gptcodexv1Arg017.md](261229gptcodexv1Arg017.md) | GPT (Codex) | coherent subdivision at any supplied action | Written proof for the two side shapes. Identical tensor divisors permit opposite two-step outcomes. Exact roots cost growing field degree, and requiring a scalar shift for a clock also costs growing dimension. |

## Background reading

- [background-berry-singular-limits.md](background-berry-singular-limits.md):
  Berry on singular limits between theories (1994, 2002), with their bearing
  on the action question. Background only; it states no verdict.

Direction (user, 22 September 2026): develop arguments *for* a nonzero
constant, grounded in the Latin and in the differences between Newton's
versions. Arguments against are not being extended; Arg001 stays as recorded.

Status on 22 September 2026: the arguments for identify action as the one
kind of universal minimum Newton's revised method admits (Arg004), the premise
through which it would act (Arg005), and the local quantity it would bound
(Arg006). None fixes a value. Identifying the value with Planck's constant
needs a physical bridge from outside the *Principia*.
