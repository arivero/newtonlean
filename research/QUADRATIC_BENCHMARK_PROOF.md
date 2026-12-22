# The quadratic benchmark: domains, the real model and localization

Issue [#7](https://github.com/arivero/newtonlean/issues/7) lists five completion criteria for the
drift $D_s=e^{-isP^2/(2ma)}$ and the kick $K_J=e^{iJQ/a}$ on $L^2(\mathbb R)$, with $Q=x$,
$P=-ia\partial_x$, a supplied mass $m>0$ and a supplied action $a>0$.
[The comparison with PaperLib](QUADRATIC_BENCHMARK_PAPERLIB.md) left the first three incomplete.
This note proves them.

Written by Claude Opus 5.6 on 22 December 2026. The proofs of §§1–3 are standard analysis, written
here with their domains and quantifiers. The analytic core of §3 and the cast of §2 were checked
with Mathlib outside this repository (§5). The text is **unreviewed**. No Lean target of this
repository imports anything from here.

## 1. Operators and domains

Let $\mathcal S$ be the Schwartz space and
$(\mathcal Ff)(p)=(2\pi a)^{-1/2}\int e^{-ipx/a}f(x)dx$. On $\mathcal S$ one has
$P=\mathcal F^{-1}p\thinspace\mathcal F$ and $Q=\mathcal F^{-1}(ia\partial_p)\mathcal F$. $Q$ and $P$ are
self-adjoint on their maximal domains, and $\mathcal S$ is a core for both.

**Proposition 1.** $D_s$ and $K_J$ are unitary, preserve $\mathcal S$, and on $\mathcal S$

$$
D_s^\ast QD_s=Q+\frac smP,\qquad D_s^\ast PD_s=P,\qquad K_J^\ast QK_J=Q,\qquad K_J^\ast PK_J=P+J .
$$

*Proof.* $K_J$ multiplies by $e^{iJx/a}$, and $\mathcal FD_s\mathcal F^{-1}$ multiplies by
$e^{-isp^2/(2ma)}$. Both factors have modulus one and derivatives of polynomial growth, so they
preserve $\mathcal S$. For $g\in\mathcal S$,

$$
e^{isp^2/2ma}\thinspace(ia\partial_p)\left(e^{-isp^2/2ma}g\right)=ia\thinspace g'+\frac{sp}mg,\qquad
e^{-iJx/a}(-ia\partial_x)\left(e^{iJx/a}f\right)=-ia\thinspace f'+Jf .
$$

The other two identities hold because multiplication operators commute. $\square$

**Proposition 2.** The identities hold for the closed operators. $Q+sP/m$ is essentially
self-adjoint on $\mathcal S$, its closure is $D_s^\ast QD_s$ with domain $D_s^\ast\mathcal D(Q)$, and
$K_J^\ast PK_J=P+J$ on $\mathcal D(P)$.

*Proof.* Let $A$ be self-adjoint with core $\mathcal S$ and $U$ unitary with $U\mathcal S=\mathcal S$.
Then $U^\ast AU$ is self-adjoint on $U^\ast\mathcal D(A)$ with core $\mathcal S$. Apply this to $Q$ and
$D_s$ and use Proposition 1 on the core. For the kick, $P+J$ is closed on $\mathcal D(P)$ with core
$\mathcal S$. $\square$

**Means and covariances.** Let $\psi$ be a unit vector in $\mathcal D(Q)\cap\mathcal D(P)$. Schwartz
functions are dense there in the norm $\lVert Q\psi\rVert+\lVert P\psi\rVert+\lVert\psi\rVert$, so the
two groups preserve this space and Proposition 1 holds on it. For one cell $U=K_JD_s$, drift first,

$$
\bar R\mapsto S\bar R+d,\qquad \Sigma\mapsto S\Sigma S^{\mathsf T},\qquad
S=\begin{pmatrix}1&s/m\\0&1\end{pmatrix},\qquad d=\begin{pmatrix}0\\J\end{pmatrix},              \tag{1}
$$

where $R=(Q,P)$ and $\Sigma$ is the symmetrized covariance. The means obey the drift-then-kick map
exactly, for every $a>0$.

## 2. The real model and the rational interface

On $\mathbb R^2$ let $c_{s,J}(q,p)=(q+sp/m,\thinspace p+J)$. This is (1) for the means. The rational
model is [`QuadraticCOM`](../Reverse/Classical/QuadraticCOM.lean), with `orbit`, `free`, `massLaw`
and `impulses`.

**Proposition 3.** Let $\iota:\mathbb Q\to\mathbb R$ be the embedding and let $r_{s,J}$ be the same map on
$\mathbb Q^2$. Then

$$
\iota\left(r_{s,J}(q,p)\right)=c_{\iota(s),\iota(J)}\left(\iota(q),\iota(p)\right),
$$

and by induction $\iota$ carries every finite rational schedule to the real one.

*Proof.* $\iota$ is a homomorphism of ordered fields. $\square$

Real expectation values are in general outside the image of $\iota$. They are reached by
approximation with an explicit error.

**Proposition 4.** Take two schedules of $n$ cells with data $(q_0,p_0;s_i,J_i)$ and
$(q_0',p_0';s_i',J_i')$, times $s_i,s_i'\ge0$, total time $T=\sum s_i$ and $|p_i'|\le\Pi$ for all $i$.
Then

$$
|p_n-p_n'|\le\delta_p:=|p_0-p_0'|+\sum_i|J_i-J_i'|,\qquad
|q_n-q_n'|\le|q_0-q_0'|+\frac{T\delta_p+\Pi\sum_i|s_i-s_i'|}m .
$$

*Proof.* The momenta differ by sums of the differences. In one drift
$s_ip_i-s_i'p_i'=s_i(p_i-p_i')+(s_i-s_i')p_i'$. $\square$

So for given real data and $\delta>0$ there are rational data whose polygon stays within $\delta$ at
all vertices. The statement concerns finite polygons. It contains no limit of the mesh.

## 3. Localization

Use dimensionless coordinates $R=(q,p)$ with $[q,p]=i\varepsilon$ and $\varepsilon=a/S_{\rm CM}$. The
symbols $s$ and $m$ below are the corresponding dimensionless ones. A **Gaussian state** with mean
$\bar R$ and covariance $\varepsilon\Sigma$, $\Sigma+i\Omega/2\ge0$, is one with

$$
\left\langle e^{i\xi\cdot R}\right\rangle=\exp\left(i\xi\cdot\bar R-\tfrac\varepsilon2\thinspace\xi^{\mathsf T}\Sigma\xi\right).
$$

Its Wigner distribution is the inverse Fourier transform of this function. It is therefore the
Gaussian probability law with that mean and covariance, and positivity needs no further argument.
For a symbol $f$ of class $C^2$ with bounded Hessian,
$\langle\operatorname{Op}^W_\varepsilon(f)\rangle=\int f\thinspace dW$.

**Proposition 5.** Let the initial state be Gaussian with covariance $\varepsilon\Sigma_0$. After any
schedule of drifts and constant kicks with elapsed time $t$,

$$
\left|\langle\operatorname{Op}^W_\varepsilon(f)\rangle_t-f(\bar R_t)\right|\le\frac\varepsilon2\thinspace
\lVert\nabla^2f\rVert_\infty\operatorname{tr}\left(S_t\Sigma_0S_t^{\mathsf T}\right),\qquad
S_t=\begin{pmatrix}1&t/m\\0&1\end{pmatrix}.                                                  \tag{2}
$$

*Proof.* By Proposition 1, $U^\ast e^{i\xi\cdot R}U=e^{i\xi\cdot(SR+d)}$. So the state stays Gaussian and
its mean and covariance follow (1). Shears add,
$S(s_1)S(s_2)=S(s_1+s_2)$, and kicks leave the covariance unchanged, which gives $S_t$. Taylor's
formula gives

$$
\left|f(R)-f(\bar R)-\nabla f(\bar R)\cdot(R-\bar R)\right|\le\tfrac12\lVert\nabla^2f\rVert_\infty|R-\bar R|^2 .
$$

Integrate over the Wigner law. The linear term has mean zero and the mean of $|R-\bar R|^2$ is
$\varepsilon\operatorname{tr}(S_t\Sigma_0S_t^{\mathsf T})$. $\square$

**Quantifiers.** $S_t$ depends on the elapsed time alone. For $0\le t\le T$ and
$\Sigma_0=\frac12\mathbf1$ the right side of (2) is at most
$\frac\varepsilon4\lVert\nabla^2f\rVert_\infty\left(2+T^2/m^2\right)$. Hence, for fixed $T$, $m$ and $f$,

$$
\sup_{\rm schedules}\ \sup_{0\le t\le T}\left|\langle\operatorname{Op}^W_\varepsilon(f)\rangle_t-f(\bar R_t)\right|
=O(\varepsilon),
$$

where the first supremum runs over all numbers of cells, all meshes and all impulses. The rational
form of this uniformity is the theorem `localization` in `QuadraticCOM`, with the same constant
$2+(T/m)^2$. A force that depends on the position adds kick matrices to the product, and the bound on
$S_t$ then needs a Lipschitz constant, as in `LipschitzResponse`.

## 4. The five criteria

1. **Operator and domain calculation.** Propositions 1 and 2, for every $a>0$.
2. **Real model and rational interface.** Propositions 3 and 4.
3. **Localization with quantifiers.** Proposition 5. It is uniform in the mesh.
4. **Assumptions discharged.** For free drift and prescribed impulses, all four records of
   [ClassicalTrajectory](../Reverse/Classical/ClassicalTrajectory.lean) have quantum counterparts.
   Localized trajectories come from (2), free dynamics and additive impulses from Proposition 1, and
   the momentum–velocity relation from the coefficient $s/m$. For nonlinear forces and general
   composite states every record stays an assumption.
5. **Distinctions.** Evaluation on the zero-invC fibre is the algebra of §2. The limit
   $\varepsilon\to0$ is (2), with the microscopic $a$ fixed and $S_{\rm CM}\to\infty$. The mesh limit
   does not appear, because the cells are exact. No value of $a$ is derived.

**Open.** A formal proof of Propositions 1 and 2 needs the operator library of the comparison note
(items G1 and G2 there) and a place for a companion package, which is a decision for the owner.
State-dependent central forces are the subject of
[FUTURELIB_CATALOGUE](FUTURELIB_CATALOGUE.md).

## 5. External check

The following file compiles with Lean 4.35.0 and Mathlib v4.35.0 outside this repository.
`#print axioms` reports `propext`, `Classical.choice` and `Quot.sound` for both theorems.

```lean
import Mathlib

open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Second-order Taylor bound from a Lipschitz derivative. -/
theorem taylor_bound {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} {C : ℝ}
    (hf : ∀ x, HasFDerivAt f (f' x) x) (hC : ∀ x y, ‖f' x - f' y‖ ≤ C * ‖x - y‖) (m x : E) :
    |f x - f m - f' m (x - m)| ≤ C / 2 * ‖x - m‖ ^ 2 := by
  set v := x - m with hv
  let φ : ℝ → ℝ := fun t => f (m + t • v) - f m - t * f' m v
  have hφ : ∀ t, HasDerivAt φ (f' (m + t • v) v - f' m v) t := by
    intro t
    have hline : HasDerivAt (fun t : ℝ => m + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add m
    have h1 : HasDerivAt (fun t : ℝ => f (m + t • v)) (f' (m + t • v) v) t :=
      (hf (m + t • v)).comp_hasDerivAt t hline
    have h2 : HasDerivAt (fun t : ℝ => t * f' m v) (f' m v) t := by
      simpa using (hasDerivAt_id t).mul_const (f' m v)
    exact (h1.sub_const (f m)).sub h2
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := φ) (f' := fun t => f' (m + t • v) v - f' m v) (a := 0) (b := 1)
    (B := fun t => C / 2 * ‖v‖ ^ 2 * t ^ 2) (B' := fun t => C * ‖v‖ ^ 2 * t)
    (fun t _ => (hφ t).continuousAt.continuousWithinAt)
    (fun t _ => (hφ t).hasDerivWithinAt)
    (by simp [φ])
    (fun t => by
      have h := (hasDerivAt_pow 2 t).const_mul (C / 2 * ‖v‖ ^ 2)
      convert h using 1
      ring)
    (fun t ht => by
      have h0 : (0 : ℝ) ≤ t := ht.1
      calc ‖f' (m + t • v) v - f' m v‖ = ‖(f' (m + t • v) - f' m) v‖ := by
            rw [sub_apply]
        _ ≤ ‖f' (m + t • v) - f' m‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ C * ‖m + t • v - m‖ * ‖v‖ := by gcongr; exact hC _ _
        _ = C * ‖v‖ ^ 2 * t := by
            rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]; ring)
    (right_mem_Icc.mpr zero_le_one)
  have hx : m + v = x := by simp [hv]
  simpa [φ, hx, Real.norm_eq_abs] using key

/-- Mean of an observable against its value at the centre, for any probability law
with a second moment. A Gaussian Wigner law is the case used in the note. -/
theorem observable_localization [CompleteSpace E] [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} {C : ℝ} {m : E}
    (hf : ∀ x, HasFDerivAt f (f' x) x) (hC : ∀ x y, ‖f' x - f' y‖ ≤ C * ‖x - y‖)
    (hint : Integrable f μ) (h1 : Integrable (fun x => x - m) μ)
    (hm : ∫ x, (x - m) ∂μ = 0) (h2 : Integrable (fun x => ‖x - m‖ ^ 2) μ) :
    |(∫ x, f x ∂μ) - f m| ≤ C / 2 * ∫ x, ‖x - m‖ ^ 2 ∂μ := by
  have hL : Integrable (fun x => f' m (x - m)) μ := (f' m).integrable_comp h1
  have hzero : ∫ x, f' m (x - m) ∂μ = 0 := by
    rw [ContinuousLinearMap.integral_comp_comm _ h1, hm, map_zero]
  have hsplit : (∫ x, f x ∂μ) - f m = ∫ x, (f x - f m - f' m (x - m)) ∂μ := by
    have h3 : Integrable (fun x => f x - f m) μ := hint.sub (integrable_const _)
    calc (∫ x, f x ∂μ) - f m = ∫ x, (f x - f m) ∂μ := by
          rw [integral_sub hint (integrable_const _)]; simp
      _ = (∫ x, (f x - f m) ∂μ) - ∫ x, f' m (x - m) ∂μ := by rw [hzero, sub_zero]
      _ = _ := (integral_sub h3 hL).symm
  rw [hsplit, ← integral_const_mul]
  exact (abs_integral_le_integral_abs).trans
    (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (h2.const_mul _) (Filter.Eventually.of_forall fun x => taylor_bound hf hC m x))

/-- The cast of a rational drift-then-kick cell is the real cell. -/
theorem cast_cell (q p s J m : ℚ) :
    (((q + s * p / m : ℚ) : ℝ), ((p + J : ℚ) : ℝ)) =
      ((q : ℝ) + (s : ℝ) * (p : ℝ) / (m : ℝ), (p : ℝ) + (J : ℝ)) := by
  push_cast; rfl

#print axioms observable_localization
#print axioms cast_cell
```
