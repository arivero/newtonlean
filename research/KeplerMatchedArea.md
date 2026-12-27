# The area between two near-collision Kepler paths

**Can the swept areas tend to zero while the region between the paths keeps positive area?**
Yes. For two reflected passages with limiting return directions separated by
$\delta$, matching equal fractions of flight time gives
$$
\lim D=\tfrac12 R^2|\sin\delta|.
$$
For a vertex-centered velocity-Verlet passage against a finer one,
or against the exact parabola, the comparison below gives
$5\pi R^2\lambda^2/16+O(R^2\lambda^4)$ at small fixed positive limiting
step ratio $\lambda$. Both swept fans tend to zero. This is a written
real-variable argument about the [two areas](PROP_I_PATH_DEFECT.md).
The geometric argument below has no Lean verification.

## Paths and clocks

Take specific angular momentum $\ell>0$ tending to zero, fixed $k,R>0$,
acceleration $-kq/|q|^3$, and common incoming data
$$
q_0=(R,0),\qquad v_0=(-\sqrt{2k/R-\ell^2/R^2},\ell/R).
$$
Compare the exact parabolic flight to its return at radius $R$ with a
piecewise linear interpolant of a reflected Verlet flight, or compare
two such interpolants. The initial data coincide for each pair and vary
with $\ell$. Write $A=kR/\ell^2$ and $d=hk^2/\ell^3$.
The [shooting and scattering argument](https://github.com/arivero/navstokgap/blob/main/papers/kepler-verlet-scattering.tex)
(Theorem 1 and §§2–3, 6–7) chooses a step $d=s+O(s^2 A^{-3/2})$
for exact reflection at a vertex. Compare $s=\lambda$ with $s=A^{-1}$.

* Flight times are bounded. The two halves meet at radius $O(\ell^2/k)$.
  Nodal radii decrease to the central vertex, then increase
  to $R$. The longest chord tends to zero since $h=O(\ell^3/k^2)$
  and chord speeds are $O(k/\ell)$.
* For $s=\lambda$ the limiting angle relative to the exact return is
  $-5\pi\lambda^2/8+O(\lambda^4)$. For $s=A^{-1}$ the angle defect
  tends to zero. Each polygon returns with zero nodal energy.

The exact parabola has monotone radius on each half, periapsis
$\ell^2/(2k)$ and limiting total turn $2\pi$. For either flight let
$u\in[0,1]$ be elapsed physical time divided by its own flight time $T$.
Symmetry matches the centers at $u=1/2$. This clock comparison need
not match identical physical times for finite meshes.

For the resulting paths $P,Q$ define $D$ as the infimum of total areas
of finite axis-parallel square covers of
$$
\mathcal C=\{(1-s)P(u)+sQ(u):0\le u,s\le1\}.
$$
Overlaps in the region count once. This includes the return connector.
It is the real-plane counterpart of [MatchedRegion.Region](../ModernLib/Foundation/Polygon/MatchedRegion.lean),
which closes simultaneous rational connectors cell by cell. We assume
no identification theorem for the binary-time implementation.

## Why the triangle is filled

Write $a,b$ for the limiting return vectors, both of length $R$.
On each chord the initial half-kick changes velocity by a radial vector,
so $q\wedge\dot q=\ell$ throughout the chord in physical time. The
same identity holds on the parabola. Consequently every arc staying
at radius at least $\rho$ turns by at most $\ell T/\rho^2$.

Fix $0<\rho<R/2$. An outgoing point at radius at least $2\rho$ stays
above $\rho$ from there to the return, for sufficiently small $\ell$.
Indeed its next node has radius at least $2\rho$ by convexity of the
norm and nodal monotonicity on a full outward chord. Subsequent chords
have length below $\rho$. For the exact orbit use radial monotonicity.
The incoming argument runs backwards. Thus all outgoing points lie
within $2\rho+o(1)$ of their respective limiting radial segments.
All incoming points lie within the same distance of the common launch
segment. Convexity puts every connector near the triangle $[0,a,b]$
or the launch segment. Grid squares meeting these sets give an upper
bound tending to the triangle area as $\ell\to0$ and then $\rho\to0$.
Indeed the excess lies in strips along finitely many edges and disks
at their ends, with widths tending to zero.

For the lower bound assume $a,b$ are independent. In the degenerate
case the upper bound suffices. Take any compact triangle strictly inside
$[0,a,b]$. Its rays from zero stay a positive angle from both extreme rays.
On each path take the **last** crossing of radius $\rho$, and start
at the later of those two times. Both endpoints of the connector now
lie on opposite sides of every such ray's line, with directions uniformly
close to $a,b$ respectively by the turn estimate. Their segment meets
the positive ray at a unique point, continuously in time. At the start
one endpoint has norm $\rho$. The intersection has norm $O(\rho)$
uniformly on these rays. Indeed for endpoints of lengths $r,s$ at angles
$\alpha,\beta>0$ on either side, with $\alpha+\beta<\pi$, its radius is
$$
\frac{rs\sin(\alpha+\beta)}{r\sin\alpha+s\sin\beta}.
$$
At the return it tends uniformly to the intersection with $[a,b]$.
Choose $\rho$ small, then $\ell$ small. The intermediate value theorem
puts the entire interior triangle in $\mathcal C$. Taking triangles
exhausting the interior proves the lower bound. This part works for
**any increasing homeomorphism** matching the clocks and endpoints.
The stated equality uses the matched halves for the upper bound.

## How much uniformity is needed?

For ordinary area the finite fan has size $\ell T/2$, even with a
partial last chord. [CentralSchedule.swept_eq](../BarrowLib/Polygon/CentralSchedule.lean)
proves the doubled identity for rational central schedules. To see the
cell convention, write $w_j=v_j+h a(q_j)/2$. For equal steps,
$q_{j+1}=q_j+hw_j$ and $w_{j+1}=w_j+h a(q_{j+1})$, precisely
[FiniteEstimates.cell](../BarrowLib/Polygon/FiniteEstimates.lean).
The initial chord velocity depends on $h$ even when $v_0$ is shared.
The real Kepler statement follows by determinants. The exact parabola
has swept area $\ell T/2$ by integration.

For the geometric cover one may weaken a uniform speed bound. Suppose
$P,Q$ are absolutely continuous on the normalized clock with
$\int_0^1(|P'|^2+|Q'|^2)\,du\le C$. On a partition of mesh $\Delta$
let $e_i$ be the separation at the left endpoint of cell $I_i$ and
$C_i$ its contribution to the integral. Cauchy–Schwarz puts both paths
and the entire connector in a square about that initial $P$ point of
radius $e_i+\sqrt{|I_i| C_i}$. Hence
$$
D\le 8\sum_i e_i^2+8C\Delta .
$$
Convergence of the separations to zero at each fixed dyadic time suffices.
First fix a dyadic partition and pass to the limit, then refine.
For a curve compared with its own inscribed chords the same argument
uses only the curve's integral and costs at most $4C\Delta$.
This complements the [variation estimate in issue 12](https://github.com/arivero/newtonlean/issues/12#issuecomment-8100445641).

The kinetic integral here is uniformly bounded. In physical time it
is at most twice the specific action since the Kepler Lagrangian adds
a positive potential term, also for the trapezoidal rule with chord
velocities. Normalizing time multiplies that integral by bounded $T$.
The scattering argument bounds both actions. Thus the missing ingredient
is mechanical agreement at matched times. Equal endpoint energies,
common force, conserved areal velocity and even a vanishing action
difference permit the positive triangle above.

## Scope of the existing convergence results

[GeneralForceEndpoint.Conditions](../ModernLib/Polygon/GeneralForceEndpoint.lean)
requires a regional force cap $B$, a comparison constant $L$ and a
window $T(1/\tau+\tau L)\le1/2$ with calibration $\tau>0$.
[RegionConfinement.Frame](../ModernLib/Polygon/RegionConfinement.lean)
requires $r_{\rm in}(\|w_0\|_1+TB)\le|\ell|$ and inclusion of the
coordinate band. On a Kepler band reaching radii of order $\ell^2/k$,
force size grows as $k^3/\ell^4$ and the radial derivative as
$k^4/\ell^6$. Along a coordinate axis these are lower bounds up to
constants for the required caps, also on taking vanishing oracle errors.
The rate is at least $2\sqrt L$, so the certified window shrinks to
order at most $\ell^3/k^2$. A uniform speed cap is a consequence of
these contracts via [count_velocity](../ModernLib/Polygon/GeneralForcePrefix.lean).
Energy conservation is absent from the contracts.

[GivenTrajectoryArea.Consistency](../ModernLib/Polygon/GivenTrajectoryArea.lean)
additionally requires independent representing samples from a common
initial state, admissible candidate arrivals, local residual control
and decay of the [full-grid error bound](../ModernLib/Polygon/GivenMotionComparison.lean).
Under those premises `equals_constructed`,
`proportional_swept_area` and `between_path_content_tends_zero` give
identification, fan proportionality and vanishing matched content.
These dyadic, fixed-data hypotheses do not hold uniformly in this
experiment. The triangle identifies what an extension must control.
It establishes no necessity of a particular force norm or speed bound.

Within the reflected family, Theorem 1 gives
$\max_j |\mathcal E_j|=(k^2/\ell^2)(2d^2+O(d^4+d^2 A^{-4}))$.
Uniformly bounded absolute nodal energy therefore forces $kd/\ell$
bounded, so $d\to0$. The angle defect vanishes, and the degenerate
triangle upper bound gives $D\to0$ against the exact parabola.
Sufficiency of this energy condition for general refinements remains open.

The [radial escape result](KeplerEscape.md) uses one fixed signed-line
drift-kick state and escaping endpoints. The present paths stay bounded
and have positive angular momentum at every finite stage. Neither
experiment resolves a historical witness of Proposition I.

OpenAI Codex, 27 December 2026. Modern diagnostic, unverified in Lean.
