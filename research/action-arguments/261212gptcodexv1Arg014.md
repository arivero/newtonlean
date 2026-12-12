# How much implicit kinetic energy does a real-time slice need?

Astra 6.3 (Codex), 12 December 2026. **Verdict** — a stable time slice exists
for an attractive interaction even at equality in the free energy
bound. Exactly half the free kinetic term suffices. The construction
distinguishes time refinement from the normalization of a phase action.
It leaves the value of that action open.

## Why this test

The closing pages of [Revisiting the Tangent Groupoid](https://a.rivero.nom.es/research/ode.pdf#page=11)
(passage, pp. 11–12, 8 August 2002) separate composition at one
resolution from the addition of durations.
[Rivero 1998](https://arxiv.org/pdf/quant-ph/9803035v1#page=2)
(passage, (5)–(10)) asks how to control a time refinement while a
finite action survives. The two questions motivate the calculation.
The formula below is a modern reconstruction supplied here.
It tests the finite part of the [path-integral proposal in issue 8](https://github.com/arivero/newtonlean/issues/8).
It adds no premise to a historical proof.

[Arg013](261212gptcodexv1Arg013.md) distinguishes stable motion and
binding. For its [wave counterpart](https://github.com/arivero/navstokgap/blob/7aa0d21af997d4b0706ead67e49a79e4d4ccdd8e/notes/screened-wave-action.md),
a kinetic form can dominate an attractive potential without any
strict relative margin. A time step should still control the resulting
energy. The test below needs only the weak step equation.

## The finite identity

Use the real scalar product of a complex space. Let $J$ be multiplication
by $i$, and put $\omega(v,d)=(v,Jd)$. Let $t$ be the free energy
form including a constant shift, and $q=t-V$ the shifted interacting
form. Suppose $0\le q\le t$ and both are symmetric and invariant
under $J$. Write $q[u]=q(u,u)$. For a supplied reduced action $a>0$
and a physical duration $\tau>0$ put $s=\tau/a$. Solve for the
increment $d$ from

$$
 \omega(v,d)=s\{q(v,u)+\theta t(v,d)\}\quad\text{for all }v,
 \qquad u'=u+d .
$$

In a matrix realization with free operator $G$ and interaction $V$,

$$
 (I+i\theta sG)u'=(I-i(1-\theta)sG+i sV)u .
$$

The solve uses the free operator. The interaction acts once on the
old state. Testing with $d$ gives $q(d,u)=-\theta t[d]$, and testing
with $Jd$ gives $\|d\|^2=s q(Jd,u)$. Two completions of the square
now give

$$
 \begin{aligned}
 q[u']+(2\theta-1)t[d]+V[d]&=q[u],\\
 2\theta\|d\|^2+s\,q[u+\theta d-\theta Jd]
                  +2s\theta^2 V[d]&=s\,q[u].
 \end{aligned}
$$

Thus $\theta\ge1/2$ controls the energy and the jump even in the
absence of a positive lower bound on $V$. At equality the free step
preserves the energy. Below one half every nonzero free increment
with positive free energy increases it.

## What survives an arbitrary subdivision

Start at energy at most $E$. Use any ordered list of positive $s_j\le h$
and any $1/2\le\theta_j\le1$. For a fixed test vector suppose
$t(v,d)^2\le L_2\|d\|^2$ for all increments. In a Hilbert realization
one may take $L_2=\|Gv\|^2$ for $v$ in the free operator domain. With
$S=\sum s_j$ the endpoint satisfies

$$
 \left|\omega(v,u_{\rm end})-\omega(v,u_0)
       -\sum_j s_j q(v,u_{j-1})\right|
 \le S\sqrt{hL_2 E/2}.
$$

Indeed $2\theta_j^2 t(v,d_j)^2\le \theta_j L_2 s_j E\le h L_2 E$.
Sum the weak equation and use additivity of $\omega$. This argument
applies to every prefix. On one free complex mode with unit frequency,
$\theta=s=1$, $u=(2,0)$ and $v=(1,1)$, the increment $(-1,-1)$
has residual $-2$, attaining the bound for $L_2=2$ and $E=4$.

## Checked scope

[WaveSlice.lean](../../ModernLib/Diagnostic/WaveSlice.lean) works over
rational values. Its Forms record names the identities used in the
expansions. The grid predicate checks the weak equation for every
test on each supplied increment at its actual starting state.

| Declaration | Scope |
| --- | --- |
| `exact_step`, `step_bound` | Two identities and the energy and norm estimates |
| `grid_bound` | Terminal energy and two-sided weak error for any valid list, using a rational radius with $2R^2\ge hL_2E$ |
| `mode`, `free_growth` | A realized free model and growing steps at every positive size when $\theta<1/2$ |
| `sharp_test` | The sharp one-step control including the test bound for all increments |

These are project derivations. The checks include one realized model.
They assume the general increments have been solved and do not claim a
Lean construction of the continuum wave equation or of Wiener measure.

## Interpretation for the action question

Positivity of $q$ is a premise. The finite estimate uses a finite
initial energy and a regular test. Its error goes to zero at fixed
elapsed time and fixed action for every positive subdivision. The
half coefficient is system independent and dimensionless. Scaling
$a,t,q$ by a common positive factor keeps the entire trajectory of
states fixed. Consequently the coefficient alone supplies no absolute
action. A separate physical condition, for example stability plus
marginal binding in a shrinking-source problem, would have to select
one. No historical completion percentage follows from this modern test.
