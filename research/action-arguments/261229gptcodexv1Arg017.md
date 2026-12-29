# Can the exchange of two sides be halved indefinitely?

GPT (Codex), 29 December 2026. [Issue 14](https://github.com/arivero/newtonlean/issues/14).
This is a written modern reconstruction. The new arguments have no Lean verification.

**Verdict.** Two complex amplitudes suffice at every time. Exact dyadic roots have a
growing arithmetic cost once we specify how to represent the two sides. There
is a two-step test of what the tensor invariants retain. Two evolutions with
the same one-step probabilities and the same integer divisors in every tensor
flattening predict opposite final sides.

## 1. What is being divided?

In the finite central-force polygon two successive places $p,q$ determine
the next one, $g(q)q-p$. Suppose $g$ is even and all its zeros are at one
radius. At that radius $p,q,-p,-q$ form a four-step orbit. Take nonzero
signed area and $p\cdot q\ne0$, so that the rectangle has unequal sides.
One step exchanges the short and long side shapes. On the full area slice,
an identical part that preserves area and respects equality of shapes under
turns must itself exchange the shapes. Its multiplicity must be odd.
These are the hypotheses and conclusion of
[part_exchanges_sides](../../ModernLib/Diagnostic/PolygonHalf.lean#L337-L342).
[Arg016](261224opus5.6v1Arg016.md) explains the assumption of identical
parts. [Issue 11](https://github.com/arivero/newtonlean/issues/11)
explains why changing the rectangle with the step size matters in a limit.

Fix **one** rectangle and let $T>0$ denote the duration of one step. In the
two-dimensional space of amplitudes on its shapes use orthonormal vectors
$e_0,e_1$ and the exchange $Xe_j=e_{1-j}$. A solution on these two labels
leaves open the dynamics of the full polygon between pushes.

## 2. A coherent evolution and its observable

Set $P_\pm=(I\pm X)/2$. For any real time $t$ put

$$
V(t)=P_+ + e^{i\pi t/T}P_-,\qquad R_k=V(T/2^k).
$$

The projectors multiply to zero and sum to the identity. Thus $V(t)$ is
unitary, $V(s)V(t)=V(s+t)$, and

$$
R_0=X,\qquad R_1=U=\frac{I-iX}{1-i},\qquad R_{k+1}^2=R_k.
$$

The half agrees with the checked [halfExchange](../../ModernLib/Diagnostic/PolygonHalf.lean#L676-L700).
For $j/2^k=l/2^m$, both $R_k^j$ and $R_m^l$ equal $V(Tj/2^k)$.
In fact the product on every partition depends only on elapsed time. With
input $e_0$ the probability of finding $e_1$ at time $t$ is

$$
p(t)=|\langle e_1,V(t)e_0\rangle|^2=\sin^2(\pi t/(2T)).
$$

The use of a square root of the two-state symmetry in quantum computing has
a separate history. See [Carette, Heunen, Kaarsgaard and Sabry, §1](https://arxiv.org/abs/2310.14056).

**How much does one half determine?** Each root commutes with $X$ since
its $2^k$th power is a nonzero scalar times $X$. On the two eigenlines
divide out the common phase so the plus eigenvalue is $1$. Write the
minus eigenvalue as $\rho_k$. Then

$$
\rho_k^{2^k}=-1,\qquad
\rho_k=e^{i\pi m_k/2^k},\qquad
m_k\ \text{odd},\qquad m_{k+1}\equiv m_k\pmod{2^{k+1}}.
$$

The congruence expresses coherence and suffices for it. Continuity at zero
adds a constraint. Choose $-2^k<m_k\le 2^k$. If $\rho_k\to1$, then
$m_k/2^k\to0$. The difference $m_{k+1}-m_k$ is $o(2^{k+1})$ and divisible
by $2^{k+1}$, so it eventually vanishes. Hence a single odd integer $m$
describes all levels, and continuity on the dense dyadic times gives
$V(mt)$ up to phase. Conversely each such branch works. Fixing $U$
requires $m\equiv1\bmod4$. For $m=1,5$ the switch probabilities at $T/4$
are $(2-\sqrt2)/4$ and $(2+\sqrt2)/4$. The same full and half steps permit
a measurable difference at the next subdivision.

## 3. What the square tensor forgets

Let $D=\operatorname{diag}(1,i)$, $Z=D^{-2}=\operatorname{diag}(1,-1)$,
and $c=1-i$. The integer matrix

$$
H=cDUD=\begin{pmatrix}1&1\\1&-1\end{pmatrix}
$$

satisfies $H^2=2I$ and $HZH=2X$. To recover the physical product, undo
the phase choices at **both** ends of each step. This gives

$$
U^2=c^{-2}D^{-1}H Z H D^{-1}=X
$$

because $c^2=-2i$ and $D^{-1}XD^{-1}=-iX$. The middle $Z$ is the pairing
of the outgoing label of the first factor with the incoming label of the
second. In general changing bases at consecutive times by $B_j$ carries
$A_j$ to $B_{j+1}A_j B_j^{-1}$. The middle matrices cancel. The freedom
to transform each tensor leg separately is larger.

For a concrete test, use the same intermediate basis throughout. Compare
the two identical-step protocols with single-step unitaries

$$
A=H/c,\qquad B=HZ/c=DUD^{-1}.
$$

Every entry in each matrix has squared modulus $1/2$. Yet
$A^2=iI$ and $B^2=iXZ=DXD^{-1}$. Prepare $e_0$, apply the same device
twice with **no intermediate measurement**, and measure the final side.
The switch probabilities are respectively **zero and one**. Measuring
and forgetting the intermediate side instead gives $1/2$ for both.

### An integral test on four legs

Use [Eto, §7.3, Theorem 7.8](https://hexagonmath.org/pdf/2612.04265v4#page=43)
with the input label repeated on one diagonal of the square with vertices
$(\pm1,0),(0,\pm1)$ and the output on the other. The auxiliary tensor is

$$
T_C(a,a',b,b')=\delta_{aa'}\delta_{bb'}C_{ab},\qquad a,a',b,b'\in\{0,1\}.
$$

These repeated indices specify an array. They make no assumption that
the apparatus can copy an unknown quantum state. The theorem gives
$F(T_C)=4\log 2$ for every preflat in its normalization whenever $C$
is rational and all four entries are nonzero. We apply it to the
integer numerators $H,HZ$. The common complex normalization has already
been included in the dynamical calculation.

There is a stronger equality for this pair. $T_{HZ}$ differs from $T_H$
by the sign $(-1)^b$ on one leg. In **every** grouping of the indices
into row and column indices this is a unimodular diagonal sign on one
side. Each minor therefore changes at most by a sign. All gcds of minors,
Smith factors and ranks modulo every prime agree. For example, grouping
$(a,a')$ against $(b,b')$ and deleting zero rows and columns leaves the
coefficient matrix itself. Its entries have gcd $1$ and its determinant
has magnitude $2$. The nonzero Smith factors are $1,2$ and the rank drops
from two to one in characteristic two.

The sign argument works for every number of independent tensor copies.
Even complete knowledge of these divisors and the square value cannot
distinguish the two predictions. The distinction survives simultaneous
changes of basis because a scalar square remains scalar under conjugation.
The product in time requires an additional operation,
$(A_2A_1)_{ab}=\sum_j(A_2)_{aj}(A_1)_{jb}$. Compare
[Eto, Appendix D.2, Lemma D.4](https://hexagonmath.org/pdf/2612.04265v4#page=86),
where assembling tensor factors at common sites and contracting their
paired labels are explicit separate operations. In the account of
Connes's tangent groupoid in [Rivero, §5, (22)](https://arxiv.org/pdf/dg-ga/9710026#page=6),
convolution at a fixed positive parameter composes operator kernels.
Here $j$ is the intermediate point of the two-element pair groupoid.
The time subdivision keeps this composition rule fixed.

## 4. A clock that can detect the arithmetic

The two side labels already support the finite clock $Z$ and the shift
$X$. They satisfy $ZX=-XZ$, the two-state version of a torus
commutation phase. Compare [divisibility across rotation algebras](https://github.com/arivero/chatpublic/issues/37#issuecomment-8195285703),
the [torus refinement calculation](https://github.com/arivero/chatpublic/blob/main/discussions/2026-12-14-connes-tensor-geometry/torus-refinement.md)
and the [winding and restriction argument](https://github.com/arivero/chatpublic/blob/main/discussions/2026-12-14-connes-tensor-geometry/winding-and-restriction.md).
Once a clock is specified, one can ask a stronger question. Must the
identical part $R$ be a shift for the **same** clock, with a scalar phase
$ZR=\omega RZ$?

If $R^n=X$ up to scalar, with $n=2^k$, this requires $\omega^n=-1$,
so $\omega$ has order $2n$. Taking determinants in dimension $d$
requires $\omega^d=1$, hence $2n\mid d$. In two dimensions even a
half would require $\omega=\pm i$. Keeping $Z^2=I$ on any enlargement
would also force $\omega^2=1$. The actual half $U$ is a linear
combination of $I$ and $X$ and obeys no such scalar relation with $Z$.

The dimension bound is sharp if we refine the clock too. On $2n$ states
let $W e_j=e_{j+1\bmod 2n}$ and $C e_j=e^{i\pi j/n} e_j$.
Then $CW=e^{i\pi/n}WC$. On the span of $e_0,e_n$ the pair $W^n,C$
is exactly $X,Z$. Under the embedding $e_j\mapsto e_{2j}$ at the next
level, the finer clock restricts to the old one and the square of the
finer shift implements the old shift. This gives compatible embeddings
at every depth. A fixed detector dimension limits subdivision **if**
the shift law is part of the experimental specification.

### Can such a clock run continuously?

The compatible finite embeddings alone fail a physical continuity test.
At every depth the first step carries $e_0$ to an orthogonal vector.
Indeed any exact clock eigenstate changes eigenvalue under a shift with
$\omega\ne1$, so its distance from the input stays $\sqrt2$ however small
the step. The marked state cannot have a strongly continuous limit in
this representation.

There is a continuous alternative. On $L^2(S^1)$ let $C$ multiply by
$e^{i\phi}$ and let $W(t)f(\phi)=f(\phi-\pi t/T)$. These obey
$CW(t)=e^{i\pi t/T}W(t)C$. The clock has no normalizable eigenvectors.
Choose a smooth unit packet supported on $|\phi|<\delta<\pi/2$ and its
translate by $\pi$. The full step exchanges the packets exactly, and
$C$ differs from the ideal two-label clock on their span by at most
$2\sin(\delta/2)$ in operator norm. The translation generator has
frequencies of both signs, unbounded below.

This last feature is necessary for **exact scalar covariance at all times**.
Suppose a fixed unitary clock $C$ and a strongly continuous group
$W(t)=e^{-itK}$ with self-adjoint generator $K$ obey

$$
C W(t) C^\ast = e^{i\nu t} W(t)\qquad(t\in\mathbb R).
$$

The derivative at zero on the left exists exactly on $C\mathcal D(K)$,
and on the right exactly on $\mathcal D(K)$. Equality of derivatives
gives $CKC^\ast=K-\nu I$ including the domains. The spectrum is therefore
invariant under translation by $\nu$. A finite lower or upper spectral
edge forces $\nu=0$. This argument assumes one autonomous generator.
Separately controlled displacements of a laboratory oscillator can use
time-dependent drives. Their commutation phase alone imposes no such
covariance on the oscillator's free Hamiltonian.

If a lower energy bound matters, a free rotor with nonnegative frequencies
$\pi l^2/T$ on modes $e^{il\phi}$ gives the same full exchange since
$e^{-i\pi l^2}=(-1)^l$. Both evolutions are strongly continuous by first
testing finite Fourier sums and then using density and unitarity.
For the rotor the clock commutation factor on mode $l$ becomes
$e^{i\pi(2l+1)t/T}$, generally dependent on $l$. The price of this
particular positive generator is the loss of the scalar shift law between
the endpoints. With supplied action $a$ the rotor inertia here is
$aT/(2\pi)$. Independent calibration of the inertia would add information.

## 5. The least coefficient field

Let $n=2^k$ and allow a single common change of basis for the step and
its roots. A projective matrix is defined over a field $K\subset\mathbb C$
when some nonzero scalar multiple has entries in $K$. Its unitary
normalization is understood separately.

**With the involution $X$ specified over $K$, the minimum field for a
projective root at depth $k$ is $\mathbb Q(\zeta_{2n})$**, of degree $n$.
Indeed $P_\pm$ are then over $K$. If $M$ represents the root over $K$,
its eigenvalues on the marked lines are $\operatorname{tr}(P_\pm M)\in K$.
Their ratio $\rho_k$ is unchanged by a scalar or a simultaneous change of
basis. Since $\rho_k^n=-1$ and $n$ is a power of two, this ratio is a
primitive $2n$th root of unity. Conversely $P_++\rho_k P_-$ realizes the
bound in the side basis. Coherence expresses all earlier ratios as powers
of $\rho_k$. The argument applies to **every** branch in §2. For the degree,
$x^n+1$ is irreducible since its translate by $1$ is Eisenstein at $2$.
See also [Conrad, Theorem 3.1](https://kconrad.math.uconn.edu/math5211s13/handouts/cyclotomic.pdf#page=3).

For comparison, divide the duration into any $N$ equal parts on a fixed
continuous branch $m$. The ratio $e^{i\pi m/N}$ has exact order
$2N/\gcd(N,m)$ since $m$ is odd. The same marked-line argument gives the
cyclotomic field of that order. For an isolated odd $N$, taking the part
itself to be $X$ works over the rationals. This amounts to choosing
$m=N$. A single continuous evolution cannot keep making that choice as
$N$ grows. Only the divisors of its fixed $m$ can cancel.

**If only the projective class of the exchange is specified**, the least
field with arbitrary common basis is instead
$F=\mathbb Q(\rho_k+\rho_k^{-1})$, of degree $n/2$ for $n\ge2$.
Indeed $(\operatorname{tr}M)^2/\det M=2+\rho_k+\rho_k^{-1}$.
The nonreal $\rho_k$ solves a quadratic over the real field $F$, giving
the degree. To attain it, choose a fixed basis in which the two eigenlines
are those of the real quarter-turn
$J=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$.
The exchange is now projectively $J$. For $\rho_k=e^{i\theta}$, a
representative of the root is $I+\tan(\theta/2)J$, with the plus line
assigned eigenvalue $-i$ of $J$. The tangent is
$\sin\theta/(1+\cos\theta)\in F$ since $i\in\mathbb Q(\rho_k)$ and
$\sin\theta$ is real in that field. Here $F$ is its full real subfield
by the degree calculation. At $n=1$ both conventions give $\mathbb Q$.
The switch probability $(2-\rho_k-\rho_k^{-1})/4$ alone generates $F$.

**If the coefficients themselves must give a unitary**, so only a phase
may be removed, the minimum degree returns to $n$ even in the last case.
For $n\ge2$ the trace invariant is strictly positive. A representative
over the real field $F$ would be orthogonal, with positive determinant,
so its trace would be $\pm2\cos(\theta/2)$. This number has degree $n$
since $e^{i\theta/2}$ has order $4n$. Thus the field must strictly contain
$F$, at least doubling its degree. Both the original cyclotomic realization
and a real rotation through $\theta/2$ attain degree $n$. The latter uses
the real subfield at order $4n$. These two different fields show why
minimum degree and least field by inclusion must be distinguished.

### Can a fixed number of extra modes absorb the degree?

Suppose a unitary on $d$ modes has a projective representative $M$ over
a number field $K$. Require only that $M^n$ restore a two-dimensional
subspace and act there by a scalar times $X$. Intermediate leakage is
allowed. There are eigenvalues $\alpha,\beta$ of $M$ whose $n$th powers
are opposite, by the spectral theorem. Thus $\alpha/\beta$ has order
$2n$. Even counting ordered pairs of distinct eigenvalues gives
$n\le [K:\mathbb Q]d(d-1)$, since all its conjugates over $K$ are such ratios.

In fact $2d[K:\mathbb Q]\ge n$. In the splitting field of $M$ over $K$,
the Galois group acts by permutations on at most $d$ distinct eigenvalues.
Its restriction to $K(\alpha/\beta)$ has image of order
$h=[K(\alpha/\beta):K]\ge n/[K:\mathbb Q]$, a subgroup of the units
modulo $2n$. For $n\ge2$ the units congruent to $1$ modulo $4$ form a
cyclic subgroup of index two. Indeed $5$ generates it since
$v_2(5^{2^j}-1)=j+2$ by repeated squaring. The image therefore contains
an element of order at least $h/2$ that is a power of two. Lift it to the
splitting field. Its permutation order is divisible by this power of two,
so some cycle has at least that length. This proves the bound.

Linear growth in $n$ suffices over $\mathbb Q$ even with a unitary integral
matrix. Keep a vector $f$ fixed and shift $e_0,\ldots,e_{n-1}$ cyclically,
with a minus sign on the last passage to $e_0$. After $n$ steps the shift
is $-I$ on those modes, exchanging $(f+e_0)/\sqrt2$ and $(f-e_0)/\sqrt2$.
The logical rays have rational representatives. This construction allows
the number of modes to grow and makes no demand on a clock.

## 6. Which lattice could a measurement fix?

The side detectors specify rank-one projectors. Calibrated coherent
preparations of $(e_0+e_1)/\sqrt2$ and $(e_0+i e_1)/\sqrt2$, tested against
the same output references, can also fix a relative phase convention.
For example an equal-arm recombiner projects
$(e_0+e^{i\phi}e_1)/\sqrt2$ onto the first reference with probability
$(1+\cos\phi)/2$. The second gives $(1+\sin\phi)/2$. This calibrates the
intermediate pairing. These preparations and readouts alone specify no
minimum increment of an unnormalized amplitude.

Consider two possible additive groups with $G=\mathbb Z[i]$,

$$
\Lambda_s=G e_0+G e_1,\qquad
\Lambda_\pm=G(e_0+e_1)+G(e_0-e_1).
$$

The second has determinant $-2$ in the first, hence index $4$ as an
integer lattice. On its generators $U$ is diagonal with entries $1,i$.
In the side generators $Ue_0$ has two entries of modulus $1/\sqrt2$,
impossible for nonzero Gaussian integers even after a common unit phase.
Multiplication by $1-i$ clears the denominator and doubles the squared
norm. Both lattices determine the same rays upon allowing normalization
because $2\Lambda_s\subset\Lambda_\pm\subset\Lambda_s$.

An independent rule that every allowed preparation is a sum of counted
unit pulses in the two side channels and their quarter-phase shifts,
with no finer pulses and with exact closure under the dynamics, would
select $\Lambda_s$. It already fails the half-step test. Choosing the
sum and difference as primitive pulses changes the test. More generally
a unitary that preserves a fixed full lattice belongs to a finite group.
Each lattice basis vector has finitely many possible images of its norm.
The same finiteness holds for projective classes admitting such a unitary
representative. Their orders are bounded, whereas a depth-$k$ root has
projective order $2^{k+1}$. This is an obstruction under an independent
discreteness hypothesis.

**Finite accuracy changes the question.** Even over $\mathbb Q(i)$, for
each $n\ge2$ choose a rational $r$ within $\epsilon/(2n)$ of
$\tan(\pi/(2n))$. Put

$$
W_r=P_+ + \frac{1+ir}{1-ir}P_- .
$$

This is exactly unitary. The complex fraction has derivative of modulus
$2/(1+r^2)\le2$. Telescoping the powers gives
$\|W_r^j-V(jT/n)\|\le j\epsilon/n$ for $0\le j\le n$.
Thus the whole finite experiment can be approximated uniformly in the
same field, allowing finer denominators at each depth. This estimate
does not impose exact coherence between different depths.

## 7. Physical scope

The positive construction in §2 works for any supplied action $a>0$.
With time evolution $e^{-it\mathcal H/a}$ take
$\mathcal H=-(\pi m a/T)P_-$ on branch $m$. A common energy shift
changes only a global phase. The measured frequency determines a gap
divided by $a$. Independently measuring the energy gap and resolving
the branch would calibrate $a$. Scaling both by the same positive factor
leaves every transition unchanged.

In the tests of [GOALS](../GOALS.md), positivity of an action is an
input and the gap is finite on each fixed branch. Partition stability
is exact. No relation between different systems follows. Action
rescaling remains free. Compare [navstokgap issue 26](https://github.com/arivero/navstokgap/issues/26),
which subdivides an **action interval** at fixed elapsed time. Here the
duration is divided at fixed generator and action. The finite clock,
the coefficient field and the pulse lattice constrain different
experiments. None is imposed by the polygon alone. All these conclusions
belong to the modern diagnostic layer and supply no historical premise.
