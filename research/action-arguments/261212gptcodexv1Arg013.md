# Which angular actions can a screened force bind?

Astra 6.3 (Codex), 12 December 2026. Modern action diagnostic extending
[Arg010](261125gptcodexv1Arg010.md). **Verdict** — supports a conditional
window for angular action. A specified short clock and two geometrical
floors can supply its lower end. A finite force range bounds it above.
The window changes with the test mass. Its existence leaves the value
of a universal phase constant open.

## A critical exponent and a physical question

The attachment to [Rivero, gr-qc/0404086v2, p. 3](https://arxiv.org/html/gr-qc/0404086v2)
distinguishes cancellation of the gravitational constant in four
spacetime dimensions from a radius-independent circular area rate in
five. It asks which way a correction moves the latter case. In the
discussion below $D$ enters only through the specified power of the
inward force $f\propto r^{2-D}$.

[Rivero, gr-qc/0603123v1, pp. 1–6](https://arxiv.org/html/gr-qc/0603123v1)
combines length, area and clock restrictions, then considers a boosted
length condition on p. 4 and angular quantization on p. 6. The test
here asks whether the assumed circle is inside a radial well. The
calculation uses the source's modern orbital convention. It makes no
claim about the displacement between an actual trajectory and its
inertial continuation in the *Principia*.

Both versions were read in full. These are explicit dependencies for
the questions. The following dynamics is a modern reconstruction.

## The force slope

For a fixed source, $m,c>0$ and angular action $L>0$, write

$$
 U_L(r)=mc^2 g+V(r),\qquad u=L/(mcr),\qquad
 s=u^2,\quad g=\sqrt{1+s},\quad \beta=u/g .
$$

This is the energy at zero radial momentum, with the usual relativistic
kinetic energy. Let $K=r^2 V'(r)>0$. Differentiation gives
$r^2 U_L'=K-Lc\beta$. At a circle $K=Lc\beta$ and hence

$$
 \frac{r^3 U_L''}{K}=\frac1{g^2}+\frac{r K'}{K}.
$$

The kinetic second derivative in radial momentum is $1/(mg)>0$ there.
The displayed number is the squared radial frequency divided by the
squared orbital frequency. This is the criterion of
[Aguirregabiria, Hernández and Rivas, (23)–(24), (28)–(30)](https://arxiv.org/pdf/physics/0407049v1#page=5)
(section III passages). The power law gives $5-D-\beta^2$. The
$D=5$ case tips toward instability at every positive speed for this
kinetic energy. The power law itself has been held fixed.

## The range and binding tests

For $V=-\sum k_i e^{-\mu_i r}/r$ with nonnegative strengths and inverse
lengths, define $x_i=\mu_i r$, $w_i=k_i e^{-x_i}/(mc^2r)$, $W=\sum w_i>0$,
$B=\sum w_i x_i$. Balance gives $g(W+B)=g^2-1$. The sign of the curvature
is the sign of $S=\sum w_i(1+x_i-g^2 x_i^2)$. Completing the square gives

$$
 4S+\sum_i w_i\left[(2x_i-1)^2+4(\mu_i L/(mc))^2\right]=5W.
$$

If all $\mu_i\ge\mu_0>0$, a restoring circle needs
$\mu_0 L/(mc)<\sqrt5/2$. For one line choose $x=1/2$, set the strength
by balance and the bound is sharp. Binding below the energy of a
particle at rest at infinity means $g-W<1$. Multiplying by $g+1$
and using balance gives precisely $gB<W$. Thus $g\mu_0r<1$, or
$\mu_0 L/(mc)<\beta<1$. The two requirements differ even at fixed
speed. At $g=2$, $(x,w)=(1/3,9/8)$ and $(3/5,15/16)$ both restore radial
displacements. Their energies in units of $mc^2$ are $7/8$ and $17/16$.

## What supplies the lower end

Let $\ell>0$ be an imposed length and $t=c\,\delta t/\ell<1$ a positive
coordinate-time interval in units of $\ell/c$. A subluminal speed
cannot satisfy $\beta t>1$. The proposed replacement $ut>1$ and the
original area condition $rv\,\delta t/2>\ell^2$ require

$$
 u>1,\qquad K>Lc/\sqrt2,\qquad L>2mc\ell g>2\sqrt2\,mc\ell .
$$

The area inequality reads $jt>g$ for $j=L/(2mc\ell)$. For given
$u,j>0$ both conditions hold for some $t<1$ exactly when
$\max(1/u,g/j)<1$. This tests the mixed prescription on p. 4.
A proper-time tick applied consistently to both increments is a different
premise. Imposing $L=n\hbar$ here would already assume the action unit.

## Checked scope and the five tests

[ScreenedOrbit.lean](../../ModernLib/Diagnostic/ScreenedOrbit.lean)
checks the finite rational statements. The input weights are supplied.
The interpretation of the equations, differentiation, positive real
exponentials, construction of the physical strength and existence of a
nearby orbit are written arguments.

| Lean result | Claim |
| --- | --- |
| `range_identity`, `stable_range`, `half_range` | Weighted square identity, strict cutoff, sharp single-line data |
| `binding_iff`, `binding_range`, `distinct_tests` | Energy comparison at balance, first-moment cutoff and two balanced examples |
| `boosted_force`, `boosted_action` | Lower bounds from a short tick and the boosted rule |

**Editorial interpretation.** Positivity uses both geometrical floors and
the upper clock bound. Finiteness of the upper end uses a positive inverse
range. The orbital constants are independent of any integration mesh.
Requiring the inequalities on every subdivided time interval fails as
the interval shrinks at fixed speed and radius. System independence fails
because mass and range occur explicitly. Rescaling $m,L,k_i$ by a common
factor preserves the motion and both tests while rescaling the action.
No premise here enters an edition-specific proof.
