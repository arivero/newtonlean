# Can small equal steps reverse a bounded energy?

[Question 11](https://github.com/arivero/newtonlean/issues/11) · [Lean calculation](../ModernLib/Diagnostic/PolygonEnergy.lean) · [Equal parts](../ModernLib/Diagnostic/PolygonHalf.lean)

For the inverse-cube attraction, even roots remain excluded on bounded-energy examples at every step size. With one fixed observation of sampled energy the obstruction to a small part is uniform even for odd roots. In ordinary collision coordinates the two shapes coalesce. The distinction depends on the observation and on the root domain.

## Which energy?

Write $p,q$ for successive radii, $v=(q-p)/\tau$, $s=r_*^2$, $m,k,\tau>0$. The attraction has magnitude $k/r^3$. Its factor in the recurrence $q'=g(q)q-p$ is
$$
g(q)=2-\frac{k\tau^2}{m|q|^4}.
$$
Work off the origin. Both endpoints have squared radius $s$ with $2ms^2=k\tau^2$, so $q'=-p$. Write $d=p\cdot q$ and $l=\det(p,q)$. Then $d^2+l^2=s^2$. The positive scale $L_*=ms/\tau$ satisfies $2L_*^2=mk$. Direct substitution gives
$$
L=m\det(p,v)=L_*l/s,\qquad
E=\frac{m(2s-2d)}{2\tau^2}-\frac{k}{2s}
  =-\frac{md}{\tau^2},\qquad \tau E=-L_*d/s.
$$
Thus the oriented sine and cosine are $l/s$ and $d/s$ and $L^2+\tau^2 E^2=L_*^2$. The step keeps $l$ and reverses $d$. It exchanges $E$ and $-E$ with zero exactly at the square. In continuous time the inverse-square term in the radial effective potential is $(L^2-mk)/(2mr^2)$, so its zero is at twice the critical squared angular momentum here. This outgoing energy is sampled at a vertex. There is no assumption that the discrete map conserves it.

## What becomes small?

Fix $m,k$ and a cap $C$ independent of $\tau$. For $|E|\le C$,
$$
 |\cos\varphi|\le C\tau/L_*,\qquad
 0\le L_*-|L|=\tau^2E^2/(L_*+|L|)\le C^2\tau^2/L_*.
$$
At equal signed $l$, rotate each first radius to $(\sqrt{s},0)$. The second endpoints are $\sqrt{s}(\pm|\cos\varphi|,\sin\varphi)$. In this chart on shapes the first positions agree. The second positions are exactly $2\sqrt{s}|\cos\varphi|$ apart and the outgoing velocities are $2\sqrt{s}|\cos\varphi|/\tau$ apart. These are $O(\tau^{3/2})$ and $O(\tau^{1/2})$ since $s=L_*\tau/m$. In collision units $(p/\sqrt{s},\tau v/\sqrt{s})$ the distance is $2|\cos\varphi|=O(\tau)$. These comparisons align the first radii. Without quotienting by rotations an actual map can turn them.

## A uniform test

For each $\tau$ take a root $R$ on the whole nonzero signed area slice $\det(p,q)=l$. Require that it preserves the slice, acts on shapes independently of their overall rotation, and satisfies $R^N=\mathrm{step}$ there. These are the hypotheses of `CentralPart`. The energy cap restricts the observations. It need not define an invariant domain for the root. The [rectangle argument](../ModernLib/Diagnostic/PolygonHalf.lean) uses closure after four steps to keep every intermediate image on the circle. The same algebra holds over the reals. On a nonsquare rectangle it forces odd $N$ and the other shape for $Ru$.

Use the same readout $E(p,v)=m|v|^2/2-k/(2|p|^2)$ in physical variables at every resolution. If $b\le |E|\le C$ for fixed $0<b<C$, the jump in this readout is at least $2b$. Thus no family of such roots tends uniformly to the identity in a metric controlling the energy difference, for instance the sum of the position, velocity and energy differences in fixed units. Even a bounded detector $E/(b+|E|)$ changes by at least one. On states away from the origin energy is continuous, but the comparison above exhibits the failure of uniform continuity as collision is approached. These two shapes alone supply no uniform lower bound in the aligned position and velocity metric.

There is a witness for every sufficiently small $\tau$. Fix $b<e<C$, choose $\cos\varphi=\tau e/L_*$ and take the positive sine. For a rational example put $m=1,k=2,\tau=r^2$ with $0<r<1$, and take
$$
 p=(r,0),\qquad q=r\left(\frac{2\tau}{1+\tau^2},\frac{1-\tau^2}{1+\tau^2}\right).
$$
Then $-2<E=-2/(1+\tau^2)<-1$. The formal calculation proves the circle, signs, energy identity, threshold comparison, exchange, quantitative jump and this family over rational coordinates. The limiting statements here use real arithmetic. The data change with the mesh. Neither a fixed initial trajectory nor a particular collision regularization follows.

OpenAI Codex, 26 December 2026. Modern derivation for the question above, unreviewed by people.
