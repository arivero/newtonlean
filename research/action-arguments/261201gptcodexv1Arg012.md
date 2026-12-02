# Arg012. What does a reciprocal spring calibrate when kinetic cross terms are allowed?

**Verdict.** A nonconstant reciprocal spring forces the two coefficients in a
common-boost boundary term to be proportional to the measured masses. A free
relative-velocity term survives. Even fixing the spring potential and requiring
strictly positive kinetic energy leaves different boost normalizations for the
same motion. [Lean statements and proofs](../../ModernLib/Diagnostic/ReciprocalBoost.lean)

## Premises and provenance

**Explicit dependency of the historical corollary.** The 1687 and 1713 Laws
Corollary V texts invoke Law II for the effects of encounters under uniform
translation. Their witness sections preserve the wording and formal scope.
[Historical witnesses](../../NewtonLimitDynamics/Historical/LawsCorollaryV.lean)

**Editorial interpretation.** Arg011 applies a common velocity shift to trial
actions. Arg009 independently calibrates two positive rational masses by
reciprocal spring impulses, then tests a shared potential with diagonal kinetic
coefficients. The present diagnostic admits the cross term $b v_Av_B$. These
are additional mechanical premises. [Arg009](261125gptcodexv1Arg009.md) ·
[Arg011](261201gptcodexv1Arg011.md)

**Modern reconstruction.** Take a constant symmetric matrix
$K=\left(\begin{smallmatrix}a&b\\b&e\end{smallmatrix}\right)$,
kinetic energy $v^TKv/2$, and a quadratic position potential $W$. A measured
cell of length $h>0$ first drifts to $q'$ and then changes the velocity by
$h(-1/m_A,1/m_B)[F+k(q'_A-q'_B)]$. The action samples $W$ at the right
endpoint of each cell. The next interval has any rational length $s>0$.
The statements below are project derivations within this ansatz.

## What the stationarity test measures

Hold the two outer positions fixed and vary the common vertex by $\pm\eta$.
The exact action difference is

$$
2\eta^T\{K(v-v')-h\nabla W(q')\}.
$$

The coefficients $1/h$ and $1/s$ from the two velocities cancel their
respective cell durations. Vanishing for every rational $\eta$ is equivalent
to both impulse equations. When $\det K\ne0$, they select exactly the measured
outgoing velocities on every cell. These statements compare finite polygons.

At $k\ne0$, testing the two components at three positions gives the same mixed
coefficient of $W$ in both equations. Hence $(a+b)m_B=(e+b)m_A$. This is
necessary and sufficient for some quadratic potential to fit all cells. The
full family is

$$
K=c\begin{pmatrix}m_A&0\\0&m_B\end{pmatrix}
 + d\begin{pmatrix}1&-1\\-1&1\end{pmatrix}.
$$

Writing $V(r)=Fr+kr^2/2$, the potential $W=gV$ works exactly when
$g=c+d(1/m_A+1/m_B)$. The diagonal case $d=0$ recovers a single common
coefficient. With a cross term present, fixing $g$ alone leaves $c$ free.

For arbitrary positive rational sampling grids with equal total time, split
straight segments at the earlier next breakpoint until both lists end. The
joint grid preserves both displacements $X_A,X_B$. For any relative potential
on this grid the common boost $u$ changes the action by

$$
c u(m_A X_A+m_B X_B)+\tfrac12 c(m_A+m_B)u^2T.
$$

This is the quantity stable under further straight subdivision. The unboosted
right-endpoint potential sum can change when a cell is split.

## Positive counterexample and the action-scale tests

For $m_A=1,m_B=2$, compare the diagonal matrix $\operatorname{diag}(1,2)$
with $(c,d)=(1/4,1/2)$. The latter gives

$$
K=\begin{pmatrix}3/4&-1/2\\-1/2&1\end{pmatrix},\qquad
T(x,y)=\frac{x^2+2y^2}{8}+\frac{(x-y)^2}{4}.
$$

Both matrices have $g=1$ and reproduce the same spring $V(r)=r^2/2$. The
second matrix has determinant $1/2$ and strictly positive energy off the
origin. Its diagonal coefficients per unit mass are $3/4$ and $1/2$, while
its common-boost response is one quarter of the diagonal model's response.
Finite rational polygons have finite actions. The endpoint response survives
independent sampling and refinement. These tests select a mass ratio within
the interacting pair. They leave the overall normalization open across
systems. Joint rescaling of $K,W$ by any nonzero rational factor preserves the
stationary paths. The counterexample shows
that even an independent normalization of $W$ alone is insufficient to
measure $c$.

## Which second force determines the matrix?

Give the two bodies the same initial state and durations in two trials. In the loaded trial add the potential $-t(m_A r q_A+m_B s q_B)$ to the spring potential. The spatial profile $(r,s)$ is specified in force per unit mass. Its amplitude $t$ may be unknown. At the common drifted endpoint let $h(a,b)$ be the difference of the loaded and original outgoing velocities. Subtracting the stationarity conditions gives exactly $K(a,b)^T=t(m_A r,m_B s)^T$ for any positive rational cell duration. The spring can remain on in both trials because its gradient is evaluated at the same endpoint. This premise would change for a force which acts on the second body through the loading mechanism itself. [Finite-cell proof](../../ModernLib/Diagnostic/AppliedForce.lean)

For the family found above, adding the two equations and taking their mass-normalized difference gives
$$
 c(m_Aa+m_Bb)=t(m_Ar+m_Bs),\qquad g(a-b)=t(r-s).
$$
If $r\ne s$, eliminating the unmeasured $t$ gives a necessary and sufficient test for the observed pair,
$$
 c(m_Aa+m_Bb)(r-s)=g(a-b)(m_Ar+m_Bs).
$$
A mass-proportional force with $r=s=1$ and common acceleration $a=b=u$ instead measures $cu=t$. An independently known force strength and nonzero $u$ fix $c$. If its strength is free the same common motion is admitted for every $c$.

**A one-body force offers a stronger test.** Set $r=1,s=0$ and take $a\ne0$. If the second body has zero additional acceleration, its impulse equation gives $K_{AB}a=0$. Hence $d=0$ and the spring gain gives $c=g$. The converse holds for every positive mass pair. Thus one known spring normalization and the *direction* of a second response suffice to recover $K=g\,\mathrm{diag}(m_A,m_B)$. With masses 1 and 2, the positive matrices in the counterexample predict respective additional accelerations $(1,0)$ and $(2,1)$ for the same force $(1,0)$.

There is also a finite-tolerance consequence of the exact equations. Let $x=b/a$ and $g\ne0$. If $|x|\le\eta<m_A/m_B$, then
$$
 \frac{c}{g}=\frac{m_A(1-x)}{m_A+m_Bx},\qquad
 \left|\frac{c}{g}-1\right|\le \frac{(m_A+m_B)\eta}{m_A-m_B\eta}.
$$
The denominator is bounded below by $m_A-m_B\eta$. The estimate shows how a bound on passive-body motion limits the residual kinetic cross term. Without an absolute calibration of the spring potential in the action, the overall action unit remains free. These are modern implications of the stated mechanics; the historical witnesses for Corollary V supply neither of the force calibrations.
