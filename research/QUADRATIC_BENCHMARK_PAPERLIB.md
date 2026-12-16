# The quadratic Reverse benchmark against PaperLib, declaration by declaration

Issue [#7](https://github.com/arivero/newtonlean/issues/7) asks which PaperLib
results could discharge the operator side of a quadratic quantum-to-Newton
benchmark: free drift $D_s=e^{-isP^2/(2ma)}$ and constant kick
$K_J=e^{iJQ/a}$ on $L^2(\mathbb R)$, with $Q=x$, $P=-ia\partial_x$ and a
supplied action $a>0$. This note answers with a declaration-by-declaration
comparison (the first option of the issue) and records a small companion
check built against Mathlib outside this repository. The core-only build is
unchanged: nothing here is imported by any Lean target.

Written by Claude Opus 5.5 on 16 December 2026. Status: source comparison and
an external Mathlib check, both **unreviewed**. No PaperLib declaration was
compiled here.

## 1. Sources and verification level

* PaperLib (`google-deepmind/formal-papers`) at
  [b2c4f738](https://github.com/google-deepmind/formal-papers/tree/b2c4f738f3933a9eb0929fd7f27a98fd92eaa729),
  the pin of issue #7. The five files used below are byte-identical at
  [7308d778](https://github.com/google-deepmind/formal-papers/tree/7308d778fb017668cbed66cd6ebb2cd693f6d181),
  the pin of issue #8, so one pin serves both issues for this benchmark.
  Both pins use Lean `v4.36.0`, Mathlib `fc4f59e577fe` (tag v4.36.0) and
  TauCeti `d91980bdc255` (their `lake-manifest.json`).
* Files read in source: `Analysis/UnboundedOperator/HeisenbergAlgebra.lean`
  (HA), `Analysis/LinearCanonicalTransform/OneDim.lean` (LCT),
  `Analysis/Metaplectic/TimeFrequencyShift.lean` (TFS),
  `Analysis/Metaplectic/Operator.lean` (MP),
  `Analysis/Microlocal/MoyalPolynomial.lean` (MOY). Line numbers refer to
  the pinned revision. The statements quoted were read in full; the proofs
  were not checked, no `#print axioms` was run on them, and their transitive
  dependencies (TauCeti, the rest of PaperLib) were not inspected.
* Units. PaperLib uses $q=x$ and $p=-i\partial_x$, so $[q,p]=i$. The issue's
  momentum is $P=a\thinspace p$. Every PaperLib coefficient below is translated with
  this factor.

## 2. Which declaration discharges which hypothesis

| Benchmark hypothesis | PaperLib declaration (file:line) and exact statement | Assumptions | Missing glue |
|---|---|---|---|
| $Q$ and $P$ self-adjoint on $L^2(\mathbb R)$, Schwartz functions in both domains | `MeasureTheory.isSelfAdjoint_positionOp : IsSelfAdjoint positionOp` (HA:632); `isSelfAdjoint_momentumOp` (HA:672); `toLp_mem_positionOp_domain`, `toLp_mem_momentumOp_domain` (HA:676, 695); `positionOp_toLp`, `momentumOp_toLp` (HA:685, 701): on `f.toLp 2` the operators act as `positionSchwartzCLM f` and `momentumSchwartzCLM f` | Concrete types only: `Lp ℂ 2 (volume : Measure ℝ)`, `𝓢(ℝ, ℂ)`. No universe or typeclass parameters. `momentumOp` is defined as `positionOp.unitaryConj angularFourierLIE.symm` (HA:637) | Scale by $a$: $P=a\cdot$`momentumOp`. Self-adjointness survives multiplication by a real nonzero scalar; that lemma was not located in the files read |
| Drift on $Q$: $D_s^\ast QD_s=Q+sP/m$ | `lct1DLIE_symm_positionOp_lct1DLIE_toLp (A : SL(2, ℝ)) (f : 𝓢(ℝ, ℂ))` (HA:844): `(lct1DLIE A).symm (positionOp ⟨lct1DLIE A (f.toLp 2), _⟩) = (A 0 0 : ℂ) • positionOp ⟨f.toLp 2, _⟩ + (A 0 1 : ℂ) • momentumOp ⟨f.toLp 2, _⟩` | `A : SL(2, ℝ)`; statement on the Schwartz core `f.toLp 2` | Take for `A` the matrix with rows $(1, sa/m)$ and $(0, 1)$, which has determinant one. Then $A_{01}\thinspace p=(sa/m)p=sP/m$. Identify `lct1DLIE A` with $D_s$; see the next row |
| Drift on $P$: $D_s^\ast PD_s=P$ | `lct1DLIE_symm_momentumOp_lct1DLIE_toLp` (HA:859): the same with `(A 1 0) • positionOp + (A 1 1) • momentumOp` | as above | With the same $A$: $A_{10}=0$, $A_{11}=1$ |
| $D_s$ is the operator $e^{-isP^2/(2ma)}$ | No declaration names it. Two routes: (i) `exists_eq_exp_I_mul_lct1DLIE_of_heisenberg_eq` (HA:1209): a unitary `U` with the same Heisenberg action on `𝓢(ℝ, ℂ)` equals `exp(i φ) • lct1DLIE A` for some real `φ`; (ii) build $D_s$ as $\mathcal F^{-1}C_r\mathcal F$ from `angularFourierLIE` (LCT:273) and `chirpMulLIE r` (LCT:559, multiplication by $e^{irx^2/2}$) with $r=-sa/m$ | `SL(2, ℝ)`; the uniqueness theorem needs `U` to map Schwartz functions into both domains | **G1.** Define $D_s:=\mathcal F^{-1}C_{-sa/m}\mathcal F$. Since `momentumOp` is $\mathcal F^{-1}q\mathcal F$, this is multiplication by $e^{-isa k^2/(2m)}$ in the Fourier variable, that is $e^{-isP^2/(2ma)}$ by definition of the functional calculus of a unitarily conjugated multiplication operator. Its covariance follows from four PaperLib lemmas: `angularFourierCLE_symm_positionSchwartzCLM_angularFourierCLE` ($\mathcal F^{-1}q\mathcal F=p$, HA:192), `..._momentumSchwartzCLM_...` ($\mathcal F^{-1}p\mathcal F=-q$, HA:217), `chirpMulCLE_symm_positionSchwartzCLM` (HA:262) and `chirpMulCLE_symm_momentumSchwartzCLM` ($C_r^{-1}pC_r=p+rq$, HA:274). By hand: $D^{-1}qD=\mathcal F^{-1}C_r^{-1}(-p)C_r\mathcal F=q-rp$ and $D^{-1}pD=p$. The $L^2$ lift uses `chirpMulLIE_toLp` (LCT:568) and `angularFourierLIE_toLp` (LCT:282). The group law $D_sD_t=D_{s+t}$ follows from `chirpMulCLE_comp` (LCT:543). Neither the composed lemma nor the group law exists as a declaration |
| Kick on $Q$: $K_J^\ast QK_J=Q$ | Not stated. $K_J$ is the modulation `modulateSchwartz ω` (TFS:416), multiplication by `modulateChar ω t = exp(2π i ⟪ω, t⟫)` (TFS:250), with $\omega=J/(2\pi a)$ | `{E} [NormedAddCommGroup E] [InnerProductSpace ℝ E]`, here `E = ℝ` | Multiplication operators commute: one line (companion check `kick_position`) |
| Kick on $P$: $K_J^\ast PK_J=P+J$ | **Not found.** No declaration in HA or TFS conjugates `momentumSchwartzCLM` or `momentumOp` by a modulation (searched for `modulat` and `translat` in HA: no hit). MP:730 `metaplecticLp_tfShiftLp_conj` intertwines time–frequency shifts with symplectic matrices, `metaplecticLp A (tfShiftLp 2 z ((metaplecticLp A).symm f)) = tfShiftLp 2 (Matrix.toEuclideanLin A.1 z) f`; it states nothing about $Q$ or $P$ | MP: `{ι : Type*} [Fintype ι] [DecidableEq ι]`, `A : Matrix.symplecticGroup ι ℝ`, functions on `EuclideanSpace ℝ ι`; `tfShiftLp` needs `[Fact (1 ≤ p)]` | **G2.** The Weyl relation $M_\omega^{-1}pM_\omega=p+2\pi\omega$ on `𝓢(ℝ, ℂ)` and its $L^2$ form. The pointwise identity is `kick_momentum` of the companion check below; the Schwartz form needs `SchwartzMap.smulLeftCLM` with `hasTemperateGrowth_modulateChar` (TFS:290) |
| Momentum–velocity relation, $\partial_p(p^2/2m)=p/m$ | Implicit in the drift row: the shear coefficient $A_{01}=sa/m$ is the velocity $P/m$ per unit time | — | None beyond G1 |
| Quadratic symbol calculus (commutators of $P^2/2m$ with $Q$) | `Analysis.Microlocal.weylPolyOp_moyalStar (a b : MvPolynomial (Fin 2) ℂ) : weylPolyOp (moyalStar 1 a b) = weylPolyOp a ∘L weylPolyOp b` (MOY:1435); `weylPolyOp : MvPolynomial (Fin 2) ℂ →ₗ[ℂ] (𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ))` (MOY:698) | Parameter fixed to 1; operators on `𝓢(ℝ, ℂ)` only | **G3.** `posOp` and `momOp` (MOY:605, 609) have the same defining terms as `positionSchwartzCLM` and `momentumSchwartzCLM` (HA:123, 137) but are distinct constants; their equality is expected by `rfl` and was not checked. Restoring $a$ requires rescaling the symbol variable $\xi\mapsto\xi/a$ |
| Several dimensions (a centre of mass in the plane or in space) | MP covers `EuclideanSpace ℝ ι` for every finite `ι`; HA is one-dimensional | see above | **G4.** For $\iota$ = `Fin 1`, an isometry between `Lp` on `EuclideanSpace ℝ (Fin 1)` and on `ℝ`. For $d>1$, either a tensor-product argument from HA or generators for MP (derivatives of `tfShiftLp` in $z$ at $0$). Neither was located |
| Real versus rational data | — | PaperLib is real-valued; [QuadraticCOM](../Reverse/Classical/QuadraticCOM.lean) is rational | **G5.** The cast `Rat → ℝ` commutes with the affine drift and kick maps; to be stated in the companion, never inside the core build |
| Gaussian localization, $\lvert\langle\operatorname{Op}^W_\varepsilon f\rangle_t-f(\bar R_t)\rvert\le\tfrac\varepsilon2\lVert\nabla^2f\rVert_\infty\operatorname{tr}(S_t\Sigma_0S_t^{\mathsf T})$ | **Not in the files read.** No Wigner function or Gaussian-state positivity statement appears in HA, MP or MOY | — | The covariance transport is proved in-tree in rational form (`QuadraticCOM.covariance`, `QuadraticCOM.localization`; `LipschitzResponse.harmonic_localization`). The observable estimate needs Wigner positivity of Gaussians and a Taylor bound, neither of which is available |

## 3. Which of the four Reverse assumptions the benchmark discharges

The four records are `HasLocalizedCOMTrajectory`, `HasFreeCOMDynamics`,
`HasMomentumVelocityRelation` and `HasImpulseDynamics`
([ClassicalTrajectory](../Reverse/Classical/ClassicalTrajectory.lean)).
Commit [3101e7f](https://github.com/arivero/newtonlean/commit/3101e7f14c21dad0ee2e074efd4efc8c5fd697f3)
already inhabits all four for the free model on the zero-invC fibre, with
rational data (`orbit`, `free`, `massLaw`, `impulses` in
[QuadraticCOM](../Reverse/Classical/QuadraticCOM.lean)).
PaperLib adds the operator meaning of three of them:

* (2) free dynamics: the drift rows, once G1 is supplied;
* (3) momentum–velocity relation: the shear coefficient $sa/m$ of the same rows;
* (4) additive impulses: the kick rows, once G2 is supplied.

(1) localization stays open in both places. The record carries position and
momentum functions without a state, a variance or a bound, as issue #8 points
out; PaperLib supplies no Gaussian estimate. Nonlinear forces and general
composite states remain outside the benchmark: a prescribed impulse $J$ is
not a state-dependent central force schedule.

## 4. Companion check (external, Mathlib only)

The two pointwise identities behind G1 and G2 were checked against Mathlib.
The file below was compiled on 16 December 2026 with
`lake env lean Kick.lean` inside the scratch project `~/lean-ym-prep`
(Lean 4.35.0, Mathlib tag v4.35.0, already built on this machine; about 30 s).
Both theorems compile without warnings, and `#print axioms` reports
`[propext, Classical.choice, Quot.sound]` for each. PaperLib was not
available: its pin needs Lean 4.36.0 with a different Mathlib, TauCeti and
cslib, which would require a full source build.

The check states the identities for differentiable functions. Lifting them to
`𝓢(ℝ, ℂ)` and to the $L^2$ domains, and transporting the drift identity from
the momentum to the position representation, remain to be done (G1, G2).
Here $a$, $m$, $s$ and $J$ are free real parameters with $a\ne0$, $m\ne0$.

```lean
import Mathlib

open Complex

/-- Kick identity at the level of differentiable functions: with
`K(x) = exp(i J x / a)`, `-i a (K f)' = K (-i a f' + J f)`. -/
theorem kick_momentum (a J : ℝ) (ha : a ≠ 0) (f : ℝ → ℂ) (x : ℝ)
    (hf : DifferentiableAt ℝ f x) :
    -I * (a : ℂ) * deriv (fun y : ℝ => exp (I * (J : ℂ) * (y : ℂ) / (a : ℂ)) * f y) x =
      exp (I * (J : ℂ) * (x : ℂ) / (a : ℂ)) * (-I * (a : ℂ) * deriv f x + (J : ℂ) * f x) := by
  have hK : HasDerivAt (fun y : ℝ => exp (I * (J : ℂ) * (y : ℂ) / (a : ℂ)))
      (exp (I * (J : ℂ) * (x : ℂ) / (a : ℂ)) * (I * (J : ℂ) / (a : ℂ))) x := by
    have hlin : HasDerivAt (fun y : ℝ => I * (J : ℂ) * (y : ℂ) / (a : ℂ))
        (I * (J : ℂ) / (a : ℂ)) x := by
      have := ((hasDerivAt_id (x : ℝ)).ofReal_comp).const_mul (I * (J : ℂ))
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this.mul_const ((a : ℂ)⁻¹)
    exact hlin.cexp
  have hprod := hK.mul hf.hasDerivAt
  rw [show (fun y : ℝ => exp (I * (J : ℂ) * (y : ℂ) / (a : ℂ)) * f y) =
      (fun y : ℝ => exp (I * (J : ℂ) * (y : ℂ) / (a : ℂ))) * f from rfl, hprod.deriv]
  show -I * (a : ℂ) * (exp (I * (J : ℂ) * (x : ℂ) / (a : ℂ)) * (I * (J : ℂ) / (a : ℂ)) * f x + exp (I * (J : ℂ) * (x : ℂ) / (a : ℂ)) * deriv f x) = _
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- Position commutes with the kick: multiplication operators commute. -/
theorem kick_position (a J : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    (x : ℂ) * (exp (I * (J : ℂ) * (x : ℂ) / (a : ℂ)) * f x) =
      exp (I * (J : ℂ) * (x : ℂ) / (a : ℂ)) * ((x : ℂ) * f x) := by ring

#print axioms kick_momentum

/-- Drift identity in the momentum representation: with `Q = i a ∂_p` and
`D(p) = exp(-i s p² / (2 m a))`, `D⁻¹ Q D g = Q g + (s p / m) g`. -/
theorem drift_position (a m s : ℝ) (ha : a ≠ 0) (hm : m ≠ 0) (g : ℝ → ℂ) (p : ℝ)
    (hg : DifferentiableAt ℝ g p) :
    exp (I * (s : ℂ) * (p : ℂ) ^ 2 / (2 * (m : ℂ) * (a : ℂ))) *
        (I * (a : ℂ) * deriv (fun q : ℝ =>
          exp (-(I * (s : ℂ) * (q : ℂ) ^ 2 / (2 * (m : ℂ) * (a : ℂ)))) * g q) p) =
      I * (a : ℂ) * deriv g p + (s : ℂ) * (p : ℂ) / (m : ℂ) * g p := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hin : HasDerivAt (fun q : ℝ => -(I * (s : ℂ) * (q : ℂ) ^ 2 / (2 * (m : ℂ) * (a : ℂ))))
      (-(I * (s : ℂ) * (2 * (p : ℂ)) / (2 * (m : ℂ) * (a : ℂ)))) p := by
    have h1 := ((hasDerivAt_id (p : ℝ)).ofReal_comp).pow 2
    have h2 := (h1.const_mul (I * (s : ℂ))).div_const (2 * (m : ℂ) * (a : ℂ))
    convert h2.neg using 1
    · funext q; simp
    · simp
  have hD := hin.cexp
  have hprod := hD.mul hg.hasDerivAt
  rw [show (fun q : ℝ => exp (-(I * (s : ℂ) * (q : ℂ) ^ 2 / (2 * (m : ℂ) * (a : ℂ)))) * g q) =
      (fun q : ℝ => exp (-(I * (s : ℂ) * (q : ℂ) ^ 2 / (2 * (m : ℂ) * (a : ℂ))))) * g from rfl,
    hprod.deriv]
  show exp (I * (s : ℂ) * (p : ℂ) ^ 2 / (2 * (m : ℂ) * (a : ℂ))) *
      (I * (a : ℂ) * (exp (-(I * (s : ℂ) * (p : ℂ) ^ 2 / (2 * (m : ℂ) * (a : ℂ)))) *
        (-(I * (s : ℂ) * (2 * (p : ℂ)) / (2 * (m : ℂ) * (a : ℂ)))) * g p +
        exp (-(I * (s : ℂ) * (p : ℂ) ^ 2 / (2 * (m : ℂ) * (a : ℂ)))) * deriv g p)) = _
  have hE : exp (I * (s : ℂ) * (p : ℂ) ^ 2 / (2 * (m : ℂ) * (a : ℂ))) *
      exp (-(I * (s : ℂ) * (p : ℂ) ^ 2 / (2 * (m : ℂ) * (a : ℂ)))) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  have hII : I * I = -1 := I_mul_I
  have hai : (a : ℂ) * (a : ℂ)⁻¹ = 1 := mul_inv_cancel₀ ha'
  linear_combination (I * (a : ℂ) * (-(I * (s : ℂ) * (2 * (p : ℂ)) / (2 * (m : ℂ) * (a : ℂ)))) * g p
      + I * (a : ℂ) * deriv g p) * hE + (-(s : ℂ) * (p : ℂ) / (m : ℂ) * g p) * hII
      + (-(I ^ 2) * (s : ℂ) * (p : ℂ) * (m : ℂ)⁻¹ * g p) * hai

#print axioms drift_position
```

## 5. Status against the completion criteria of issue #7

1. Criterion 1, the operator and domain calculation with positive $a$. The drift reduces to two
   PaperLib theorems plus glue G1, the kick to glue G2; the pointwise
   identities of both are checked above against Mathlib. The Schwartz and
   $L^2$ lifts are open.
2. Criterion 2, the real free COM model and its comparison with the rational interface. The
   rational model exists in-tree (3101e7f). The real embedding G5 is open.
3. Criterion 3, the Gaussian localization bound. Rational covariance transport exists
   in-tree. The observable estimate is open; PaperLib does not supply it.
4. Criterion 4, which assumptions are discharged. Section 3: (2), (3) and (4) in
   operator form once G1 and G2 are proved; (1) stays assumed.
5. Criterion 5, the distinctions. The comparison keeps $a$ fixed and free; it says nothing
   about $\varepsilon=a/S_{\rm CM}\to0$, about convergence to the zero-invC
   fibre, or about a numerical value of $a$.

Where to put an actual companion build is a decision for the owner, since
[AGENTS.md](../AGENTS.md) keeps the project core-only and asks for
reconsideration before any dependency expansion. Section 4 of
[FUTURELIB_CATALOGUE.md](FUTURELIB_CATALOGUE.md#4-what-a-futurelib-package-would-need)
lists what such a package would need.
