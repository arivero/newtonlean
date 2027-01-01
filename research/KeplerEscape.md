# Two outgoing speeds from the same radial initial data

[Issue 10](https://github.com/arivero/newtonlean/issues/10) · [Lean interval proof](../ModernLib/Diagnostic/KeplerEscape.lean) · [Integer slope enclosures](../scripts/kepler_slopes.py)

For the raw drift followed by a kick on the signed line, every sampled kick exists when $N\ge4000$. The endpoint escapes to the left on even meshes and to the right on odd meshes. Each parity selects a unique scaled outgoing speed. In signed units the enclosures are
$$
 -4.562227\le c_{\rm even}\le-4.562214,\qquad
 2.245794\le c_{\rm odd}\le2.245838.
$$
This is a fixed-data experiment. The rule allows a chord through the origin and has no prescription for a kick at zero. It makes no choice of a physical continuation through the continuum collision.

## 1. One orbit up to the last incoming box

Use $x_0=1$, $v_0=-\sqrt 2$, $t_c=\sqrt2/3$, $\tau=2t_c/N$. The step is
$$
 x_{j+1}=x_j+\tau v_j,\qquad v_{j+1}=v_j-\tau x_{j+1}/|x_{j+1}|^3.
$$
Set $M=N/2$, $s=M-j$, $X_s=\tau^{-2/3}x_j$ and $D_s=X_s-X_{s+1}$. Write $a=(9/2)^{1/3}$ and $f(s)=as^{2/3}$. Exactly,
$$
 X_M=f(M),\quad D_{M-1}=-f'(M),\qquad
 D_{s-1}=D_s-X_s/|X_s|^3,\quad X_{s-1}=X_s+D_{s-1}.
$$
The two entry times $s_0$ are $20$ and $20.5$ respectively. Use the proposed barriers
$$
 u=f+\frac a{15}(s^{-1/3}-M^{-5/3}s^{4/3}),\qquad
 U=u+\frac1{10}s^{-4/3}.
$$
For a function $z$ write $D z(s)=z(s)-z(s+1)$ and $\Delta^2 z(s)=z(s-1)-2z(s)+z(s+1)$.

**Start.** At $M$, $u=f$, $u'=f'+f''/2$ and $u''=f''$. Taylor expansion gives
$D u(M-1)=-f'(M)-u'''(\xi)/6$ for $M-1<\xi<M$.
Indeed
$$
 u'''(t)=a t^{-7/3}\left(\frac8{27}+
                  \frac{-28+8(t/M)^{5/3}}{405t}\right).
$$
Hence $0<u'''(\xi)/6<0.09M^{-7/3}$ for $M\ge2000$. The additional difference in $U$ is at least $(2/15)M^{-7/3}$. Both the position and the difference at $M-1$ are bracketed, since $U(M)>X_M=u(M)$.

**Residual signs.** For $s_0+1\le s\le M-1$ consider $R(z)=\Delta^2 z+z^{-2}$. The function $h=u-f$ satisfies $h''=2h/f^3$ and $0\le h/f\le1/(15s)$. Convexity and the second derivative of the inverse square give
$$
 0\le u''+u^{-2}\le 3 f^{-2}(h/f)^2
 \le (2a/675)s^{-10/3}.
$$
The added term in $U$ gives $U''+U^{-2}\ge (28/9-4/9)s^{-10/3}/10$ by the tangent bound at $u\ge f$.

For either barrier $z$ and $20\le t\le M$, the quantity $t^{10/3}z''''(t)/a$ is
$$
 -56/81+\frac{280-40(t/M)^{5/3}}{1215t}
 +\begin{cases}0& (u),\\3640/(810a t^2)&(U).\end{cases}
$$
It lies between $-0.71$ and $-0.67$. Taylor expansion on the two sides bounds $\Delta^2 z-z''$ by the extrema of $z''''/12$ on $[s-1,s+1]$. Since $s\ge21$ this term is between $-0.071a s^{-10/3}$ and $-0.046a s^{-10/3}$. Thus $R(u)<0<R(U)$. The update of $(X,D)$ is increasing in each coordinate on a positive interval. Comparing first the differences and then the positions propagates both bounds down to $s_0$ and keeps every incoming kick positive.

## 2. The two crossings

Write $F(s)=(s+1/15)(9/(2s))^{1/3}$, $W(s)=s^{-4/3}$, $B(s)=a s^{4/3}/(15\cdot2000^{5/3})$. Then $u=F-\lambda B$ with $\lambda=(2000/M)^{5/3}\in[0,1]$. Since $B$ increases, the lower bounds for $(X,D)$ are $(F-B,DF)$ and the upper bounds are $(F+W/10,DF+DW/10-DB)$. Cubing the rational endpoints of width $10^{-12}$ in the Lean rows verifies the three radicals at both $s_0$ and $s_0+1$. The resulting outer boxes are

| $s_0$ | Position | Difference |
|---:|---:|---:|
| 20 | [12.204930, 12.206795] | [−0.401520, −0.401402] |
| 20.5 | [12.406501, 12.408307] | [−0.398323, −0.398211] |

At each kick first exclude zero throughout the interval. Within either open half-line the kick increment is increasing. Evaluate it at the two endpoints, add to the corresponding differences, round the lower difference down and the upper up to multiples of $10^{-10}$, then drift. The two kernel computations give

| Grid | Steps | $s$ | $X_s$ | $D_s$ |
|---|---:|---:|---:|---:|
| Even | 21 | −1 | $<-4$ | $-5<D_s<-9/2$ |
| Odd | 22 | −3/2 | $>19/10$ | $12/5<D_s<29/10$ |

All sampled positions up to those endpoints avoid zero, including the negative sample before the positive odd exit.

## 3. Escape

Orient each exit outward. At radius $r>0$ denote the outward difference by $d$. Take $w=4$ on the even grid and $w=1$ on the odd grid. The exit bounds give $d>w+r^{-2}+1/(rw)$. The next difference is $d'=d-r^{-2}>w$ and the new radius is $y=r+d'$. For $y\ge r+w$,
$$
 \frac1{y^2}+\frac1{yw}\le\frac1{rw},
 \qquad y^2-ry-rw=y(y-r-w)+w(y-r)\ge0 .
$$
This propagates the strict inequality forever. In fact the initial positive surplus over $w+r^{-2}+1/(rw)$ never decreases. There are $M-O(1)$ further steps. Thus $|x_N|\ge\tau^{2/3}w(M-O(1))\to\infty$ and $x_N/\sqrt{1+x_N^2}$ tends respectively to $-1$ and $+1$.

### Cost of the outgoing chords

The incoming continuum motion $x=(1-t/t_c)^{2/3}$ has finite specific
kinetic action $\int_0^{t_c}\dot x^2/2\,dt=\sqrt2$. The numerical exits
have a different cost. Put $\sigma=\tau^{1/3}$, so a scaled difference
$D$ gives a physical displacement $\sigma^2D$ in time $\sigma^3$.
For any $k$ outgoing steps after exit let $H=k\sigma^3$ and
$K=\tfrac12\sum(\Delta x)^2/\tau$. The outward invariant gives
$$
2\sigma^2 K=\sigma^3\sum D^2\ \ge\
\begin{cases}
16H & \text{even},\\
H & \text{odd}.
\end{cases}
$$
[KeplerAction](../ModernLib/Diagnostic/KeplerAction.lean) proves both
inequalities for positive rational scales and rational starts in the
entry boxes, using the actual differences after steps 21 and 22.
Its `cost` is $2K$. In the real experiment $H\to t_c$, so the
outgoing kinetic action grows at least as $\tau^{-2/3}$. Passing to
this limit and reaching the boxes from the irrational initial data
remain written arguments.

This tests the continuation chosen by the discrete rule. In the
[ordinary two-body problem, Paper I §2.5](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Sharp-phase-volume-thresholds-for-Newtonian-explosion-and-superhyperbolic-escape-December-29-2026/build/main.tex#L1196-L1238),
an inward radial launch reaches a finite collision. The
[propagation law of Paper V](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Newtonian-explosions-and-superlinear-escape-in-the-semiclassical-limit-December-29-2026/build/main.tex#L224-L275)
leaves the contribution incident on finite collisions undetermined.
Neither manuscript selects either numerical exit.

## 4. Why each outgoing slope is unique

Fix the parity. Compare two incoming paths with $M,M'\ge K^2$, where $K$ is a large point of the same grid. At $K$ their position difference is $O(K^{-4/3})$ and the difference of their $D$ values is $O(K^{-7/3})$. Indeed the width from $W$ has these orders. The terms involving $M^{-5/3}$ are at most $O(K^{-2})$ and $O(K^{-3})$, by the mean value theorem for the difference.

On the incoming path both positions are at least $f(s)$. The derivative of the kick is bounded by $2/f^3=4/(9s^2)$. Put $g(s)=s^{-1/3}$. The triangular average of $g''$ over $[s-1,s+1]$ is $\Delta^2g(s)$, so convexity of $g''$ gives
$$
 \Delta^2g(s)\ge g''(s)=\frac4{9s^2}g(s).
$$
At $K$ the two absolute errors are bounded by $(C/K)(g(K),Dg(K))$ with one constant independent of the two meshes. The difference update multiplies the position error by at most $4/(9s^2)$ and adds the old difference error. Hence this pair of bounds propagates down to every fixed incoming $s$, with the same $C/K$. This proves the Cauchy property.

The finite boxes now carry convergence through both crossings, since every denominator is bounded away from zero. On any fixed further segment the outward inequality does the same. For the limiting orbit the outward differences decrease to a positive limit. At step $j$ after exit the total possible subsequent loss, for the limiting orbit **and every finite mesh reaching it**, is at most $r_j^{-2}+1/(r_jw)$ with $r_j\ge r_0+jw$. This tends uniformly to zero. First choose $j$, then let $M$ grow. This proves convergence of the signed final differences to a unique $c$ on each grid. The same tail bound on every subsequent difference gives convergence of their mean. The initial fixed number of terms after the crossing has vanishing weight in that mean. Therefore
$$
 \tau^{1/3}v_N=D_{-M-1}\longrightarrow c,\qquad
 \tau^{1/3}x_N=\tau X_{-M}\longrightarrow t_c c.
$$
Here $D_{-M-1}$ simply names the difference after the last kick. No additional force evaluation is needed.

For the narrow enclosures at the start of this note, take the limit at fixed $s=250000$ or $250000.5$. The incoming bounds simplify by setting $\lambda=0$. The integer script brackets the cube roots on a $10^{-32}$ grid, propagates both endpoints through the crossing and 250000 more drifts, then includes the entire remaining loss. Run `python3 scripts/kepler_slopes.py`. Its intervals enclose the limiting speeds, without a claim about the rate of convergence in $N$.

**Verification scope.** The Lean code proves the entry arithmetic by cubing, the two finite interval certificates, their enclosure of every rational start in the boxes, the outward invariant and the outgoing action bounds for any number of further kicks. The same inequalities apply to real starts. The comparison with real fractional powers, the limiting argument and the narrow numerical enclosures are outside Lean. The initial barriers and target boxes were proposed in the issue. This derivation and the formal checks are modern work, unreviewed by people. OpenAI Codex, 26 December 2026, with the action bounds added 1 January 2027.
