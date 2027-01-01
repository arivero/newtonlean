# Does Newton's limiting orbit come back on the same ray?

**Yes for the limit of both halves of a single Kepler conic.** In
Proposition XXXII Newton asks how far the body has fallen by a given
time. His calculation ends at the centre. Retaining the outgoing arc
of each regular conic before taking the limit adds a definite rule.
The body then leaves on its incoming ray, with velocity reversed at equal
distances. Here “reflection” means this collision followed by ejection.
The velocity at the instant of collision has no finite value.

## What the sources establish

The links give the exact passages in Book I. The edition-specific
references in the second column are `explicit_dependency` with high
confidence for the **nonradial starting orbit** in Case 1. The
comparison of XXX and XXXII is `editorial_interpretation`. There is
high confidence in the distinction between the regular vertex and the
singular endpoint. Intention to stipulate a collision law is unverified.

| Witness | XXXII, Case 1 | XXX, regular parabola | XXXII, end of Case 3 |
|---|---|---|---|
| 1687 | [par268](https://www.newtonproject.ox.ac.uk/view/texts/diplomatic/NATP00077#par268) invokes XI–XIII and their corollaries. [XIII, par110](https://www.newtonproject.ox.ac.uk/view/texts/diplomatic/NATP00077#par110) excepts straight descent. | [par246](https://www.newtonproject.ox.ac.uk/view/texts/diplomatic/NATP00077#par246) gives both sides of the vertex. | [par270](https://www.newtonproject.ox.ac.uk/view/texts/diplomatic/NATP00077#par270) ends with *descendet ad centrum B*. |
| 1713 | [par295](https://www.newtonproject.ox.ac.uk/view/texts/diplomatic/NATP00082#par295) invokes XIII Cor. 1. The exception follows in [par141](https://www.newtonproject.ox.ac.uk/view/texts/diplomatic/NATP00082#par141). | [par277](https://www.newtonproject.ox.ac.uk/view/texts/diplomatic/NATP00082#par277) retains both sides. | [par297](https://www.newtonproject.ox.ac.uk/view/texts/diplomatic/NATP00082#par297) ends with *descendet ad centrum S vel B*. |
| 1726, comparison | [par268](https://www.newtonproject.ox.ac.uk/view/texts/diplomatic/NATP00087#par268) invokes XIII Cor. 1. The exception follows in [par131](https://www.newtonproject.ox.ac.uk/view/texts/diplomatic/NATP00087#par131). | [par253](https://www.newtonproject.ox.ac.uk/view/texts/diplomatic/NATP00087#par253) retains both sides. | [par270](https://www.newtonproject.ox.ac.uk/view/texts/diplomatic/NATP00087#par270) retains *S vel B*. |

The relevant words in XXX are *vel post excessum corporis de vertice*
and *vel ante appulsum ejus ad verticem*. The area measures time after
leaving the vertex or before reaching it. At this stage the vertex and
focus are distinct. See the 1713 print on [p. 97](https://www.e-rara.ch/zut/content/zoom/338749).
By contrast, [p. 105](https://www.e-rara.ch/zut/content/zoom/338757)
asks for distances in straight fall. On [p. 106](https://www.e-rara.ch/zut/content/zoom/338758)
the hyperbolic arc ends at B and the parabolic construction keeps a
second parabola BED fixed while the moving parabola's latus rectum
vanishes. The [1726 figure](https://www.newtonproject.ox.ac.uk/resources/images/texts/NATP00087-82.png)
shows both parabolas on the same side of the axis. BED is a device
for measuring time. It cannot be read as an outgoing orbit.

The [1713 XXXVII, par311](https://www.newtonproject.ox.ac.uk/view/texts/diplomatic/NATP00082#par311)
computes times of ascent or descent given a launch velocity. It supplies
no rule joining the two at zero radius. For comparison, in
[LII Cor. 1, par380](https://www.newtonproject.ox.ac.uk/view/texts/diplomatic/NATP00082#par380)
Newton explicitly describes straight-line oscillation through the centre
under a force proportional to distance. That is a different force law.

**Textual check.** In [the archived 1713 transcription, par277](../docs/m1/NATP00082.xml#L463)
the intermediate formula for $2GH\cdot PO$ has $AO^2+\tfrac14 PO^2$.
The [printed line](https://www.e-rara.ch/zut/download/webcache/0/338749)
has $\tfrac34$, as do the 1687 and 1726 transcriptions.
Indeed $AG=AS/2$ and $PO^2=4AS\cdot AO$, so
$$
AO^2+PO^2-2AG\cdot AO=AO^2+\tfrac34 PO^2 .
$$
`vertex_coefficient` also proves that the quarter version requires
$PO=0$. The archived XML is unchanged.

## Why the return is reflected

The rest is a `modern_reconstruction`. Hold the gravitational parameter
$\mu>0$ fixed. Use the same focus, orient the positive horizontal axis
toward periapsis, and put the time origin at each periapsis. Take
**one orbit across the vertex** before sending its angular momentum to
zero. These choices specify the comparison of times and directions.
An unoriented line alone would allow passage to the antipodal ray.
For example, join an incoming zero-energy radial fall continuously
to an outgoing zero-energy radial motion on any ray. Their common
radius law is $(9\mu/2)^{1/3}|t|^{2/3}$. They all have zero angular
momentum and solve the ordinary equation separately on either side.
The common incoming history alone does not distinguish these joins.

### Case 3, including physical time

Choose units with $2\mu=1$. For signed specific angular momentum $h$
and parameter $u$ the ordinary parabola has
$$
q_h(u)=(h^2-u^2,2hu),\qquad r=h^2+u^2,\qquad
t_h(u)=2h^2u+\tfrac23u^3 .
$$
The latus rectum is $4h^2$. The focus is at zero and the vertex at
$(h^2,0)$. Thus in XXX, $AS=h^2$, $AO=u^2$ and the signed ordinate
$PO=2hu$. Newton's final expression $(AO+3AS)PO/6$ becomes $h t_h/2$.
For $h\ne0$ this gives the clock on both sides, with the sign supplied
by the choice of oriented branch. Compare [Barker's equation](https://orbital-mechanics.space/time-since-periapsis-and-keplers-equation/parabolic-trajectories/).
Direct differentiation gives $dt/du=2r$, $v=(-u,h)/r$ and
$dv/dt=-q/(2r^3)$ wherever $r>0$.

There is a useful finite comparison with Newton's auxiliary parabola.
Place its vertex at zero and write $Q_b(u)=(-u^2,2bu)$ for fixed $b>0$.
On a common partition of $[0,U]$ with increments $d_i$ let $F_h,G_b$
be the doubled signed triangle sums about the focus for $q_h$ and
about the vertex for $Q_b$. The closing chord of the auxiliary segment
has zero determinant about its vertex. Each chord starting at parameter
$u$ has determinant $2b d_i(a+u(u+d_i))$ for the general curve
$(a-u^2,2bu)$. Summation gives
$$
\frac{F_h}{h}=t_h(U)-\frac23\sum_i d_i^3,\qquad
\frac{G_b}{b}=t_0(U)-\frac23\sum_i d_i^3.
$$
The difference is exactly $2h^2U$ on **every** common partition.
The cubic sum is at most $U(\max d_i)^2$. The fixed segment therefore
retains the time information as the physical fan collapses. In the
limit of fine partitions its ordinary area is $bU^3/3$. The
translation from the orbit's focus to its vertex in comparing these
two figures has size $h^2$ and vanishes with $h$. This
comparison holds at a fixed axial displacement from the vertex.
A separate step is needed to compare positions at a fixed time.

For $t\ge0$, let $t_h(u)=t_0(s)=t$ with $u,s\ge0$. Both clocks are
strictly increasing, and
$$
s^3=u^3+3h^2u,\qquad
0\le s^2-u^2\le 2h^2 .
$$
For the upper bound factor $s^3-u^3$ and use
$2(s^2+su+u^2)-3u(s+u)=(s-u)(2s+u)\ge0$.
For $s\le B$ the axial error is at most $3h^2$ and the transverse
error at most $2B|h|$. The clock is odd in $u$ and the axial coordinate
even. Consequently, uniformly on bounded time intervals,
$$
q_h(t_h^{-1}(t))\longrightarrow
\left(-\left(\tfrac32 |t|\right)^{2/3},0\right).
$$
The same point occurs at $-t$ and $t$. Away from zero the limiting
velocities are opposite. In arbitrary units the radius is
$(9\mu/2)^{1/3}|t|^{2/3}$. Rotating the axes and shifting the collision
time gives the incoming solution of [the fixed-data example](KeplerEscape.md).

[KeplerParabola.lean](../ModernLib/Diagnostic/KeplerParabola.lean)
checks the sector formula, finite fan errors, clock order and exact
position, time and velocity increments. `bracket_exists` uses bisection
for any rational observation time in the window. `same_time_bound`
allows inverse brackets of width $\delta$, adding $2B\delta$ to the
axial bound for their lower endpoints. `reflected_limit` proves the
uniform two-sided tolerance statement with these brackets, including
$t=0$. This avoids assuming that an inverse cubic has rational values.
The real inverse and derivative statements above are analytical deductions.

### Cases 1 and 2

The same choice of both arcs gives the same direction test. Let $a$
be the fixed positive semimajor length or half the transverse axis,
$e$ the scalar eccentricity and $n=\sqrt{\mu/a^3}$. Standard
[elliptic](https://orbital-mechanics.space/time-since-periapsis-and-keplers-equation/elliptical-orbits/)
and [hyperbolic](https://orbital-mechanics.space/time-since-periapsis-and-keplers-equation/hyperbolic-trajectories/)
Kepler clocks give
$$
\begin{array}{c|c|c}
 & q/a & nt\\ \hline
 e\uparrow1 & (\cos u-e,\sqrt{1-e^2}\sin u)&u-e\sin u\\
 e\downarrow1 & (e-\cosh u,\sqrt{e^2-1}\sinh u)&e\sinh u-u .
\end{array}
$$
Use $[-\pi,\pi]$ in the ellipse and a bounded time window in the
hyperbola. The limiting clocks are odd and strictly increasing despite
their zero derivative at the vertex. The clocks converge uniformly on
compact parameter intervals. The inverse of the limiting clock is
uniformly continuous there, giving uniform inverse convergence on the
chosen time interval. For the hyperbola one can choose a common
parameter bound since $e\sinh u-u\ge\sinh u-u$ for $u\ge0$.
Both limiting horizontal coordinates are even and negative away from
collision. These two inverse-clock arguments are outside Lean.

## Which quantity survives collision?

At positive radius put $h=\det(q,v)$, $J(x,y)=(y,-x)$ and
$\mathbf e=hJv/\mu-q/r$, the [eccentricity vector](https://orbital-mechanics.space/classical-orbital-elements/orbital-elements-and-the-state-vector/).
At zero angular momentum it equals $-\widehat q$. All radial orbits
have scalar eccentricity one. The vector distinguishes the two rays
of a single line. At equal radius and energy, an inward and an outward
radial state have the same vector **if and only if** their positions
agree and their velocities are opposite (`radial_reflection_iff`).
In particular, passage to the antipodal ray negates the vector.
For nonzero $h$, comparing two points of one conic at radius $R$
gives $\mu(q_2-q_1)=RhJ(v_2-v_1)$ by conservation of the vector.
Thus bounded speed at the observation radius alone controls the
separation as $h\to0$ on these paired arcs (`return_bound`).
No uniform speed bound near the centre is required.

The ordinary formula is undefined at collision. Indeed on a shrinking
parabola the ray at periapsis is $(1,0)$ whereas the limiting radial
ray is $(-1,0)$. At periapsis $hJv/\mu=(2,0)$ even as $h\to0$.
Substituting zero angular momentum there would lose a finite term.

To derive conservation from a continuation rule use [Levi-Civita
coordinates, Theorem 1.12](https://assets.press.princeton.edu/chapters/s7687.pdf#page=19).
Identify the plane with the complex numbers. Use $w=2z'$ (half the
canonical momentum in that reference). For fixed specific energy $E$,
$$
q=z^2,\quad r=|z|^2,\quad dt=r\,ds,\quad
z'=w/2,\quad w'=Ez,\quad |w|^2=2\mu+2E|z|^2 .
$$
Off collision $v=zw/r$. Substitution gives the polynomial extension
$$
2\mu\mathbf e=2Ez^2-w^2 .
$$
Here vector squares are complex squares. At $z=0$ the expression
depends on $w$. The position zero by itself supplies no such value.
The linear system has transfers
$$
(z,w)\mapsto(cz+bw,2Ebz+cw),\qquad c^2-2Eb^2=1 .
$$
Indeed $b'=c/2$, $c'=Eb$, with $b(0)=0,c(0)=1$. This gives the stated
determinant and makes $b$ odd and $c$ even. Substitution preserves
the shell and the polynomial, including at the collision. Starting at
$(0,w_0)$ gives $q=b^2w_0^2$. Opposite regularized times have opposite
physical times since $dt/ds$ is even.

[KeplerEccentricity.lean](../ModernLib/Diagnostic/KeplerEccentricity.lean)
requires a positive radius to form a physical state. `physical_ecc`
identifies the polynomial, `advance_invariant` proves its preservation
under the displayed finite transfers and `reflected` proves the return
symmetry. `collision_match_iff` permits independent collision momenta
and even different energies. Equality of the physical vectors on the
two arcs is equivalent to $w_+=\pm w_-$, exactly the sign freedom of the
double cover. It imposes neither a common energy nor a time of departure.
The derivation of the real flow from the differential equation remains
outside the rational formalization.

## What the two numerical examples measure

[KeplerReturn.lean](../ModernLib/Diagnostic/KeplerReturn.lean)
gives two complementary checks.

* For [the two radial grids](KeplerEscape.md), both boxes start with
  $\mathbf e=(-1,0)$. The even run has $(1,0)$ from step 21 onwards.
  The odd run has $(1,0)$ at step 21 and $(-1,0)$ from step 22 onwards.
  Its endpoint vector recovers while its outgoing cost still satisfies
  the escape lower bound. Endpoint agreement alone misses the intermediate
  reversal and cannot enforce the energy or time law.
* At two **outward** returns with common radius $R$, signed angular
  momentum $h$ and zero energy, the same rotation maps each unit ray
  to its eccentricity vector. In complex notation the multiplier is
  $h^2/(\mu R)-1-i h(q\cdot v)/(\mu R)$. Its modulus is one and
  the outward condition fixes the sign of $q\cdot v$. Thus `return_triangle`
  proves the finite equalities
  $$
  |q_1-q_2|^2=R^2|\mathbf e_1-\mathbf e_2|^2,\qquad
  \det(q_1,q_2)=R^2\det(\mathbf e_1,\mathbf e_2).
  $$
  In [the shrinking-pericentre example](KeplerMatchedArea.md) this
  measures the terminal triangle directly. Identifying its limiting
  area with the full matched region still uses the separate geometric
  argument. The finite identity requires neither a bound on the step
  nor a claim that the numerical method preserves the vector.

[Verification examples](verification/kepler-reflection-2027-01-01.lean)
exercise both signs of nonzero energy, an antipodal continuation, the
two clocks and the failure of the rotation test with opposite radial signs.

Modern project notes and core Lean proofs, OpenAI Codex, 1 January 2027.
No unrestricted historical proposition or historical use of the vector
is claimed.
