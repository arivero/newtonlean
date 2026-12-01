# Arg011. Which polygonal actions change by a boundary term under boosts?

**Verdict.** Pairs of rational segments of unit duration suffice to test the
velocity dependence of a one-dimensional homogeneous action. The test admits
exactly the quadratic and affine densities. Straight subdivision extends the
classification from a unit interval to every positive rational duration. Both
the zero action and every rational value of the quadratic coefficient pass.
[Lean statements and proofs](../../ModernLib/Diagnostic/GalileanSliceAction.lean)

## Historical premise and added mechanical hypotheses

**Explicit dependency of the historical corollary.** In 1687 Newton writes
“Ergo per Legem 2 æquales erunt congressuum effectus”. The 1713 witness
retains the appeal to Law II. Both concern relative motion of bodies in
spaces moving uniformly with respect to each other. The repository has
separate Lean statements for the two editions. [Laws Corollary V, witnesses
and proofs](../../NewtonLimitDynamics/Historical/LawsCorollaryV.lean)

**Editorial interpretation.** Extend the common boost to every trial
polygon by sending each velocity $v$ to $v+u$. Requiring the *action
change* to be equal on polygons with the same displacement and elapsed time
is an additional premise. The classical free-particle derivation assumes this
endpoint freedom for the action. Its quadratic term acquires the total
derivative displayed in equation (6.10). [Arovas, *Physics 110A Course
Notes*, §§6.2.2 and 6.2.4](https://courses.physics.ucsd.edu/2007/Fall/physics110a/LECTURES/110_COURSE.pdf#page=79)

**Modern reconstruction.** Assign the same local weight $W(t,v)$ wherever
a straight cell of duration $t>0$ and velocity $v$ occurs. Add the cell
weights over a finite path. Positions, memory terms and interactions across
cells are outside this ansatz. Rational time and velocity allow the proof to
classify arbitrary functions without assuming differentiability or continuity.

## The two-cell converse

Write $f(v)=W(1,v)$. For every rational boost $u$, compare the change
on the unit-time velocity sequences $[x,y]$ and $[x+y,0]$. They have
the same two spacetime endpoints for every intermediate choice $x,y$.
Put $D(u,v)=f(v+u)-f(v)-f(u)+f(0)$. Equality of the two changes says
$D(u,x+y)=D(u,x)+D(u,y)$. Every additive rational function is linear,
as is seen by clearing the denominator. Symmetry of $D$ gives
$D(u,v)=D(1,1)uv$. Subtracting $D(1,1)v^2/2+f(0)$ from $f(v)$
leaves an additive function, so $f(v)=av^2+bv+c$. This proves necessity
using only unit cells.

At fixed $v$, suppose splitting a straight cell preserves its weight.
Then $W(t+s,v)=W(t,v)+W(s,v)$ at positive rational times. Taking
differences of positive times extends this additive law to the full rational
line, which gives $W(t,v)=t f(v)$ at each positive time. In displacement
coordinates the weight is therefore

$$
W(t,dx/t)=a\frac{dx^2}{t}+b\,dx+c\,t.
$$

Conversely, on any finite rational time partition, the boost change is
$2auX+(au^2+bu)T$, where $X$ is total displacement and $T$ is elapsed
time. This proves sufficiency even for two paths with different partitions.
The affine part contributes $bX+cT$ to the action and $buT$ to the
boost change. Every quadratic coefficient passes, with either sign.

## A cubic control and the action-scale question

The Gemini discussion of 30 November 2026 proposed comparing quadratic and
cubic cuts (pp. 63–77, with its subsequent critique on pp. 91–99). The
mechanical cubic-density cell is $t(dx/t)^3=dx^3/t^2$. Its boost change
contains $3u\sum_i t_i v_i^2$. A unit boost gives changes 2 and 8 for
$[0,0]$ and $[1,-1]$ on two unit intervals. Both paths have elapsed
time 2 and displacement 0. This counterexample uses bent comparison paths,
while subdivision of a straight segment preserves even the cubic action.

Under the project's tests, all finite polygons have finite actions and
straight subdivision preserves each classified weight. Positivity and a
strictly positive lower scale are additional assumptions. Multiplying the
whole weight by any rational scalar preserves both hypotheses. Independently
chosen coefficients work for separate systems. Obtaining the free-particle
coefficient $m/2$ requires a mass normalization. A fluctuation law for
fine increments and the calibration of an action constant require further
physics. The argument determines no temporal roughness exponent.
