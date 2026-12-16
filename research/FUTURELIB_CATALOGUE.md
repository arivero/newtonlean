# FutureLib catalogue: ODE well-posedness, classical limits and path integrals

This file holds the catalogue requested in issue
[#8](https://github.com/arivero/newtonlean/issues/8). FutureLib is a
**proposed** comparison library for the post-Newtonian inputs that construct,
identify and control the continuum motion behind Newton's polygons. No such
library exists, and nothing here changes the build: newtonlean stays on Lean
4.34.1 with core and Std only ([AGENTS.md](../AGENTS.md)). Modern comparison
results earn no historical completion credit.

The catalogue was compiled in the issue on 11 December 2026 and is moved here
with its pins. On 16 December 2026 Claude Opus 5.5 fetched every cited file at
its pinned revision, confirmed each named declaration with its line, corrected
two file attributions (marked *corrected*) and added the in-tree results of
12 December. Status: a source catalogue, **unreviewed**. No upstream
declaration was compiled or axiom-checked here.

## 1. The targets, kept separate

For mass $m>0$ the Newton equation $m\ddot q=F(t,q)$ becomes the first-order
system $\dot z=G(t,z)$ with $z=(q,v)$ and $G(t,z)=(v,F(t,q)/m)$. With the max
product norm, a spatial Lipschitz bound $L_F$ for $F$ gives
$L_G=\max(1,L_F/m)$ in dimensionless coordinates. The catalogue keeps five
targets apart:

1. existence of a trajectory for supplied force and initial data;
2. uniqueness and dependence on initial data;
3. convergence of a specified polygon scheme to that trajectory, with mesh,
   time interval and norm stated;
4. passage from finite polygon identities to swept-area statements;
5. quantum evolution, localization and convergence of specified observables
   to classical dynamics.

The [historical programme](GOALS.md) takes the trajectory as an explicit
premise. FutureLib asks what discharges or replaces that premise in modern
models. A convergent polygon construction yields existence only after
consistency and passage to the integral equation are proved; uniqueness
needs more. A claim that the historical base *cannot* prove a target needs a
specified base and an independence argument.

## 2. Pinned sources

| Source | Revision | Lean toolchain |
|---|---|---|
| Mathlib | [c61cf71fac68](https://github.com/leanprover-community/mathlib4/tree/c61cf71fac680970b165e18363185f4153f8ee0b) | v4.37.0-rc2 |
| Tau Ceti | [8ccd5efd1cfb](https://github.com/TauCetiProject/TauCeti/tree/8ccd5efd1cfb8da3511586b0b804731df499e7c0) | v4.37.0-rc1 |
| PaperLib | [7308d778fb01](https://github.com/google-deepmind/formal-papers/tree/7308d778fb017668cbed66cd6ebb2cd693f6d181) | v4.36.0 |
| Physlib / PhyslibAlpha | [75b21373e418](https://github.com/leanprover-community/physlib/tree/75b21373e4186e9ba004fcd09d7dc6b23001565c) | v4.36.0 |
| csd-lean4, mathematical modules | [1cd5cbe8aa66](https://github.com/zblore/csd-lean4/tree/1cd5cbe8aa660f1611cf5705a19b37bd3596df2c) | v4.34.0 |
| reflection-positivity | [1cf718319c8f](https://github.com/mrdouglasny/reflection-positivity/tree/1cf718319c8f3b6ff3724a1a5781110aa9fc0630) | v4.30.0 |

These are individual source snapshots. They do not form a compatible
dependency set: the toolchains range from v4.30.0 to v4.37.0-rc2, and
PaperLib 7308d778 itself pins Mathlib `fc4f59e577fe` (tag v4.36.0) and Tau
Ceti `d91980bdc255`, different from the Mathlib and Tau Ceti rows above.

**Check of 16 December.** Each file named below was fetched at its pin. Every
named declaration was found at the line given. None of the fetched files
contains `sorry` or an `axiom` declaration. PhyslibAlpha's `Determinism.lean`
contains two `informal_lemma` entries (`hasLocalSolutions`,
`exists_hasLocalSolutions_not_isDeterministic`), as the issue warned.

## 3. Catalogue

### A. ODE existence, uniqueness, constants and polygon limits

| Source and declaration (file:line at pin) | What it gives | What is missing for newtonlean |
|---|---|---|
| Mathlib `IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt` ([ExistUnique.lean:57](https://github.com/leanprover-community/mathlib4/blob/c61cf71fac680970b165e18363185f4153f8ee0b/Mathlib/Analysis/ODE/ExistUnique.lean#L57); *corrected*: the issue lists it with PicardLindelof.lean, whose integral form is `IsPicardLindelof.exists_eq_forall_mem_Icc_eq_picard`, [line 723](https://github.com/leanprover-community/mathlib4/blob/c61cf71fac680970b165e18363185f4153f8ee0b/Mathlib/Analysis/ODE/PicardLindelof.lean#L723)); `ODE_solution_unique` (ExistUnique.lean:327) and interval variants (lines 194–341) | Cauchy–Lipschitz local existence and uniqueness | The Newton phase-space field $G$ built explicitly, with completeness, time continuity, a uniform Lipschitz constant, a velocity bound and the time–radius condition supplied. Local existence only |
| Mathlib Gronwall ([Gronwall.lean](https://github.com/leanprover-community/mathlib4/blob/c61cf71fac680970b165e18363185f4153f8ee0b/Mathlib/Analysis/ODE/Gronwall.lean): `norm_le_gronwallBound_of_norm_deriv_right_le` :133, `dist_le_of_approx_trajectories_ODE` :191) and [DiscreteGronwall.lean](https://github.com/leanprover-community/mathlib4/blob/c61cf71fac680970b165e18363185f4153f8ee0b/Mathlib/Analysis/ODE/DiscreteGronwall.lean) (`discrete_gronwall_prod_general` :51, `discrete_gronwall` :80) | Bounds between approximate and exact solutions; discrete product recurrences | Keep $L$, $T$, mesh and force-domain constants visible. The discrete product recurrence already has a core-only analogue in-tree: `cell_amplification_at` and `cell_amplification` ([FiniteEstimates.lean](../BarrowLib/Polygon/FiniteEstimates.lean), lines 322–336) |
| Tau Ceti `exists_eulerPolygon_uniform_limit` ([EulerPolygon.lean:298](https://github.com/TauCetiProject/TauCeti/blob/8ccd5efd1cfb8da3511586b0b804731df499e7c0/TauCeti/Analysis/ODE/OneStep/EulerPolygon.lean#L298)) | On a Lipschitz rectangle, Euler polygons on arbitrary nonnegative meshes with step at most $\delta$ converge uniformly to an integral curve (statement read: hypotheses `hA`, `hAa`, `hf`, `hbd`, `hL`; conclusion with `meshNode t₀ h N = t₀ + a`) | The proof obtains the solution first; it gives no existence from polygon geometry. Its explicit Euler update differs from newtonlean's drift-then-kick `CentralSchedule.cell` |
| Tau Ceti `norm_sub_oneStepSeq_le` ([OneStep/Convergence.lean:99](https://github.com/TauCetiProject/TauCeti/blob/8ccd5efd1cfb8da3511586b0b804731df499e7c0/TauCeti/Analysis/ODE/OneStep/Convergence.lean#L99)), uniform variants :116, :155 | One-step convergence from Lipschitz stability and a local defect bound; variable meshes | Consistency and stability of the actual `CentralSchedule.cell`. The comparison curve is supplied, so this is no existence proof |
| PaperLib `ODE.exists_eq_forall_mem_Icc_hasDerivWithinAt_of_continuousOn` ([PeanoDissipative.lean:220](https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/Analysis/ODE/PeanoDissipative.lean#L220)); [CauchyPeano.lean](https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/Analysis/ODE/CauchyPeano.lean) | Proper-space Cauchy–Peano existence; scalar Euler-polygon existence | Existence under continuity only; uniqueness separately. The scalar file alone does not cover phase space |
| PaperLib [PeanoLinearGrowth.lean](https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/Analysis/ODE/PeanoLinearGrowth.lean) | Existence on a prescribed finite interval under linear growth; uniqueness with a one-sided Lipschitz hypothesis | Growth assumptions that permit continuation for the forces of interest |
| Tau Ceti `odeMaximalInterval`, `odeMaximalSolution` ([Maximal.lean:105, :221](https://github.com/TauCetiProject/TauCeti/blob/8ccd5efd1cfb8da3511586b0b804731df499e7c0/TauCeti/Analysis/ODE/Maximal.lean)) | Maximal solutions and escape/continuation results | Domain restrictions for singular central forces; nothing continues through a collision |
| PaperLib [BihariOsgood.lean](https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/Analysis/ODE/BihariOsgood.lean); Tau Ceti `IsIntegralCurveOn.eqOn_Icc_of_logLipschitz` ([LogLipschitz.lean:323](https://github.com/TauCetiProject/TauCeti/blob/8ccd5efd1cfb8da3511586b0b804731df499e7c0/TauCeti/Analysis/ODE/Gronwall/LogLipschitz.lean#L323)) | Osgood and log-Lipschitz uniqueness | Tests with weaker force moduli, $\int_{0^+}dr/\omega(r)=\infty$ |
| PhyslibAlpha `NortonDome.exists_continuous_force_not_isDeterministic` ([Determinism.lean:175](https://github.com/leanprover-community/physlib/blob/75b21373e4186e9ba004fcd09d7dc6b23001565c/PhyslibAlpha/ClassicalMechanics/NortonDome/Determinism.lean#L175), a `lemma`); [Solution.lean](https://github.com/leanprover-community/physlib/blob/75b21373e4186e9ba004fcd09d7dc6b23001565c/PhyslibAlpha/ClassicalMechanics/NortonDome/Solution.lean) | Explicit delayed solutions and failure of uniqueness for a continuous force | Negative control. Its local-existence companions are `informal_lemma` and count as unproved |
| PaperLib [SeparableSplitting.lean](https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/NumericalAnalysis/TimeIntegration/SeparableSplitting.lean) (`driftStep_driftStep` :94, `kickStep_kickStep` :115 and others) | Drift and kick shears, composition, reversibility, symplecticity | Matching the update order of [CentralSchedule](../BarrowLib/Polygon/CentralSchedule.lean); geometric preservation and convergence are separate obligations |

**Negative benchmark.** For $\ddot r=\sqrt{\max(r,0)}$ with $r(0)=\dot r(0)=0$,
the stationary solution and $r_T(t)=\max(t-T,0)^4/144$ for every $T\ge0$
are solutions: $\dot r_T=(t-T)^3/36$, $\ddot r_T=(t-T)^2/12=\sqrt{r_T}$ for
$t\ge T$. Every explicit Euler or drift-then-kick polygon started exactly at
rest stays at rest for every mesh, so a mesh-independent polygon limit can
select one solution without proving uniqueness. The force is outward, so the
tree's inward central oracles do not cover it; a formal version needs a
general-field hypothesis.

### B. Quantum dynamics and the classical limit

| Source and declaration | What it gives | What is missing |
|---|---|---|
| PaperLib HeisenbergAlgebra, Metaplectic.Operator, MoyalPolynomial | Self-adjoint $Q$, $P$; $SL(2,\mathbb R)$ covariance; metaplectic intertwining; polynomial Weyl composition at parameter one | Detailed declaration by declaration in [QUADRATIC_BENCHMARK_PAPERLIB.md](QUADRATIC_BENCHMARK_PAPERLIB.md): glue lemmas G1–G5 (drift operator, kick covariance, Moyal constants, dimension, rational embedding) and the Gaussian observable bound |
| Tau Ceti [Schrodinger/Gaussian.lean](https://github.com/TauCetiProject/TauCeti/blob/8ccd5efd1cfb8da3511586b0b804731df499e7c0/TauCeti/Analysis/PDE/Schrodinger/Gaussian.lean); csd-lean4 [GaussianPacket.lean](https://github.com/zblore/csd-lean4/blob/1cd5cbe8aa660f1611cf5705a19b37bd3596df2c/CsdLean4/Mathlib/Analysis/Semigroup/GaussianPacket.lean) | Explicit free propagation of Gaussians | Means, variances and finite-time localization derived from them; no interacting semiclassical theorem |
| PaperLib [QuadraticStationaryPhase.lean](https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/Analysis/Microlocal/QuadraticStationaryPhase.lean), [MorseStationaryPhase.lean](https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/Analysis/Asymptotics/MorseStationaryPhase.lean) | Fixed finite-dimensional stationary phase | Uniform estimates as the number of slices grows and the action shrinks |

**First bridge beyond #7.** For $V(q)=\kappa\lvert q\rvert^2/2$, with
$D_h=e^{-ihP^2/(2ma)}$, $K_h=e^{-ihV(Q)/a}$ and $U_h=K_hD_h$,

$$
U_h^\ast QU_h=Q+hP/m,\qquad U_h^\ast PU_h=P-h\kappa(Q+hP/m).
$$

The kick here is a chirp, so its covariance is PaperLib's
`chirpMulCLE_symm_momentumSchwartzCLM` (HeisenbergAlgebra.lean:274,
$C_r^{-1}pC_r=p+rq$) with $r=-h\kappa/a$ in PaperLib units. The means then
follow the drift-then-kick polygon with acceleration $-\kappa q/m$. For a
nonquadratic $V$ the kick involves $\langle F(Q)\rangle$, and a target is
$\lVert\langle F(Q)\rangle-F(\langle Q\rangle)\rVert\le\tfrac12\lVert D^2F\rVert_\infty\operatorname{tr}\operatorname{Cov}(Q)$
under a global bound on $D^2F$. Keep the microscopic $a>0$ distinct from
$\varepsilon=a/S_{\rm CM}\to0$.

### C. Path integrals

| Source and declaration | What it gives | What is missing |
|---|---|---|
| Tau Ceti `wienerMeasure` ([WienerMeasure.lean:262](https://github.com/TauCetiProject/TauCeti/blob/8ccd5efd1cfb8da3511586b0b804731df499e7c0/TauCeti/Probability/BrownianMotion/WienerMeasure.lean#L262)) | A Borel probability measure on continuous paths | Finite-horizon restriction and products for configuration space |
| PaperLib `ProbabilityTheory.IsAbstractWienerSpace.map_add_cameronMartin_eq_withDensity`, `map_add_absolutelyContinuous_iff`, `mutuallySingular_map_add_of_notMem_range` ([AbstractWiener.lean:651, :989, :847](https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/Probability/Gaussian/AbstractWiener.lean); *corrected*: the issue places the first two in CameronMartinSpace.lean, which builds the space and embedding) | Cameron–Martin shifts with density; singularity outside the range | Admissible shifts are paths from zero with square-integrable derivative; no flat translation-invariant measure |
| csd-lean4 `pow_stepOp_apply_ae_eq_slicedWiener` ([TimeSlicedWiener.lean:225](https://github.com/zblore/csd-lean4/blob/1cd5cbe8aa660f1611cf5705a19b37bd3596df2c/CsdLean4/Mathlib/Probability/TimeSlicedWiener.lean#L225)), `feynmanKac` ([FeynmanKac.lean:459](https://github.com/zblore/csd-lean4/blob/1cd5cbe8aa660f1611cf5705a19b37bd3596df2c/CsdLean4/Mathlib/Probability/FeynmanKac.lean#L459)), `feynmanKac_Lp` ([FeynmanKacL2.lean:303](https://github.com/zblore/csd-lean4/blob/1cd5cbe8aa660f1611cf5705a19b37bd3596df2c/CsdLean4/Mathlib/Probability/FeynmanKacL2.lean#L303)) | Finite heat–potential products and the Euclidean Feynman–Kac formula for bounded continuous potentials | Brownian existence is a hypothesis of this chain; connect it to an actual construction |
| PaperLib `freidlin_feynman_kac_cauchy` ([FeynmanKacCauchy.lean:710](https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/Probability/StochasticDifferentialEquation/FeynmanKacCauchy.lean#L710)) | Parabolic representation formula | Assumes both a classical PDE solution and an Itô SDE solution |
| csd-lean4 `nelson` (:498), `nelson_freeSchrodinger` (:544), `exists_linearIsometryEquiv_schrodinger` (:693) in [SchrodingerGroup.lean](https://github.com/zblore/csd-lean4/blob/1cd5cbe8aa660f1611cf5705a19b37bd3596df2c/CsdLean4/Mathlib/Analysis/Semigroup/SchrodingerGroup.lean) | Strong $L^2$ convergence of alternating free and potential factors for bounded real potentials | The harmonic potential on all of $\mathbb R^d$, Coulomb singularities, the literal Fresnel-kernel formula |
| PaperLib `ContractionSemigroup.tendstoUniformlyOn_lieTrotter_of_hasCore` ([CoreChernoff.lean:877](https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/Analysis/OperatorSemigroup/CoreChernoff.lean#L877)) | Lie–Trotter convergence given all three semigroups and a core | Construction of the sum generator; a real-to-complex Banach adapter |
| reflection-positivity `partition_eq_trace` (:461), `twoPoint_dictionary` (:756) in [TransferSystem.lean](https://github.com/mrdouglasny/reflection-positivity/blob/1cf718319c8f3b6ff3724a1a5781110aa9fc0630/ReflectionPositivity/TransferSystem.lean) | Finite periodic path measures from transfer kernels | Integrability and normalization; no continuum construction |

Four invariance questions stay distinct: (1) on $C_0([0,T],\mathbb R^d)$ no
nonzero locally finite Borel measure is invariant under all translations
(a proposed FutureLib obstruction; no upstream declaration was located);
(2) Wiener measure changes under Cameron–Martin shifts by an explicit
density; (3) $e^{iS/a}\mathcal Dq$ is no positive measure, and the rigorous
candidate is an operator-product limit; (4) Liouville volume preservation is
a finite-dimensional flow question
([LiouvilleFlow.lean](https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/Analysis/ODE/LiouvilleFlow.lean)).

### D. Further branches

* Hamilton–Jacobi: PaperLib [HamiltonJacobi.lean](https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/Analysis/Viscosity/HamiltonJacobi.lean),
  [HamiltonJacobiComparison.lean](https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/Analysis/Viscosity/HamiltonJacobiComparison.lean).
  Missing: the link from the mechanical Hamiltonian and action minimization
  to these statements; a viscosity solution is no particle trajectory.
* Small-noise limits: PaperLib [LaplacePrinciple.lean](https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/Probability/LargeDeviations/LaplacePrinciple.lean),
  [Varadhan.lean](https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/Probability/LargeDeviations/Varadhan.lean).
  Missing: a proved large-deviation principle for the chosen path laws.
* Galilean mass: PhyslibAlpha `cocycle_not_coboundary`
  ([GalileanMass.lean:266](https://github.com/leanprover-community/physlib/blob/75b21373e4186e9ba004fcd09d7dc6b23001565c/PhyslibAlpha/ClassicalMechanics/MomentMap/GalileanMass.lean#L266))
  and [GalileanMassCocycle.lean](https://github.com/leanprover-community/physlib/blob/75b21373e4186e9ba004fcd09d7dc6b23001565c/PhyslibAlpha/ClassicalMechanics/MomentMap/GalileanMassCocycle.lean).
  Useful for the action diagnostics; the overall normalization stays open.
* Physlib [PlanckConstant.lean](https://github.com/leanprover-community/physlib/blob/75b21373e4186e9ba004fcd09d7dc6b23001565c/Physlib/QuantumMechanics/PlanckConstant.lean)
  fixes $\hbar$ to its SI value. FutureLib should keep a free parameter $a>0$.

### In-tree results of 12 December that bear on the catalogue

* [QuadraticCOM](../Reverse/Classical/QuadraticCOM.lean) (commit 3101e7f):
  the four Reverse records for the free model, velocity from the fibre
  energy, rational Gaussian covariance transport (`covariance`,
  `localization`).
* [LipschitzResponse](../ModernLib/Diagnostic/LipschitzResponse.lean):
  nonlinear impulse secant, mesh-uniform growth control, harmonic
  localization, the drift/kick ordering comparison.
* [WaveSlice](../ModernLib/Diagnostic/WaveSlice.lean) (commit dc8832e):
  finite real-time energy and weak-residual bounds on arbitrary grids.

All three are core-only rational statements. They replace none of the
upstream entries above, which concern real analysis.

## 4. What a FutureLib package would need

FutureLib was not created. A first package would need:

1. **One compatible dependency set.** Choose a single Lean toolchain and a
   single Mathlib. The pins above cannot all hold at once. PaperLib 7308d778
   with its own manifest (Lean v4.36.0, Mathlib fc4f59e, Tau Ceti d91980b,
   cslib) is the natural base for the quantum rows; Mathlib c61cf71 and Tau
   Ceti 8ccd5ef (v4.37.0-rc) would have to be dropped or the declarations
   re-located at the chosen Mathlib. csd-lean4 (v4.34.0) and
   reflection-positivity (v4.30.0) would need porting or vendoring of the
   modules used.
2. **Its own lakefile and lockfile**, separate from newtonlean's, so that
   `lake build` of newtonlean never sees Mathlib. Its location (a sibling
   repository or a subdirectory with its own Lake project) is the owner's
   decision under AGENTS.md.
3. **A build budget.** A Mathlib-dependent package is practical only with a
   cached Mathlib build for the chosen revision; a cold source build takes
   hours.
4. **An import boundary.** FutureLib may read newtonlean statements (for
   example through a copy of the rational records, or by depending on
   newtonlean as a Lake package); newtonlean must never import FutureLib.
5. **Acceptance tests per bridge.** Inputs, force class, domains, time
   interval, topology and conclusion listed; compiled declarations; `#print
   axioms` at declaration level; consistency and stability proved for
   `CentralSchedule.cell` itself.
6. **First modules**, in the order proposed in the issue: `FutureLib.ODE`
   (phase-space bridge and drift-then-kick convergence), `FutureLib.Obstructions`
   (Norton and stationary polygon selection, flat path measure),
   `FutureLib.Quantum` (the glue G1–G5 of the quadratic benchmark),
   `FutureLib.PathIntegral`, `FutureLib.ClassicalLimit`, `FutureLib.Action`.
