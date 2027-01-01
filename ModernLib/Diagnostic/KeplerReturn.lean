import ModernLib.Diagnostic.KeplerEccentricity
import ModernLib.Diagnostic.KeplerAction

/-!
# What an eccentricity measurement at return detects

Modern diagnostics for research/KeplerMatchedArea.md and
research/KeplerEscape.md. The first calculation uses only two observed
states. Compare the radial frame in §4 of the scattering manuscript
https://github.com/arivero/navstokgap/blob/46c7114ebca0ec860142edbb65e4abfc3499c93a/papers/kepler-verlet-scattering.tex#L272-L280.
The second reads the signed-line experiment on the existing rational
boxes. These are project derivations, OpenAI Codex, 1 January 2027.
-/

namespace NewtonLimitDynamics.Diagnostic.Kepler
open Polygon.ChordAction

/-- Radius times radial velocity. -/
def State.radial (x : State) := x.q.1*x.v.1 + x.q.2*x.v.2

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem State.decomposition (x : State) :
    x.radial^2 + x.h^2 = x.r^2 * sq x.v := by
  rw [← x.metric]
  simp only [radial, h, det, sq]
  grind

/-- In a radial frame this complex number represents the eccentricity
vector. Its imaginary part remembers the sign of the radial motion. -/
def State.coeff (x : State) (g : Gravity) : Vec :=
  (x.h^2 / g.μ / x.r - 1, -(x.h*x.radial / g.μ / x.r))

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem State.frame (x : State) (g : Gravity) :
    x.ecc g = mul (x.coeff g) x.ray := by
  have inv := Rat.inv_mul_cancel _ (Rat.ne_of_gt x.positive)
  have metric := x.metric
  simp only [ecc, coeff, mul, cw, h, det, radial, ray, sub, scale, Prod.mk.injEq,
    Rat.div_def, sq] at *
  grind

-- Modern dependency score: 1/1 (M=1, H=0; transitive project theorems/axioms).
theorem State.coeff_norm (x : State) (g : Gravity) :
    sq (x.coeff g) = 1 + 2*x.energy g*x.h^2 / g.μ^2 := by
  have a := x.decomposition
  have b := Rat.inv_mul_cancel _ (Rat.ne_of_gt x.positive)
  have c := Rat.inv_mul_cancel _ (Rat.ne_of_gt g.positive)
  have d := Rat.inv_mul_cancel (g.μ^2) (Rat.ne_of_gt (Rat.pow_pos g.positive))
  simp only [coeff, energy, sq, Rat.div_def] at *
  grind

-- Modern dependency score: 5/5 (M=5, H=0; transitive project theorems/axioms).
theorem State.ecc_norm (x : State) (g : Gravity) :
    sq (x.ecc g) = 1 + 2*x.energy g*x.h^2 / g.μ^2 := by
  rw [x.frame, mul_metric, x.unit_ray, Rat.mul_one, x.coeff_norm]

-- Modern dependency score: 1/1 (M=1, H=0; transitive project theorems/axioms).
private theorem radial_sq_eq {g : Gravity} {x y : State}
    (radius : x.r = y.r) (momentum : x.h = y.h) (energy : x.energy g = y.energy g) :
    x.radial^2 = y.radial^2 := by
  have speed : sq x.v = sq y.v := by
    unfold State.energy at energy
    rw [radius] at energy
    grind
  have decomp := x.decomposition
  rw [radius, momentum, speed] at decomp
  have := y.decomposition
  grind

/-- Inward and outward readings on a common sphere. The vector selects
the ray. Equal energy supplies the speed and the signs select reversal. -/
-- Modern dependency score: 3/3 (M=3, H=0; transitive project theorems/axioms).
theorem radial_reflection_iff {g : Gravity} {x y : State}
    (radius : x.r = y.r) (hx : x.h = 0) (hy : y.h = 0)
    (energy : x.energy g = y.energy g) (inX : x.radial ≤ 0) (outY : 0 ≤ y.radial) :
    x.ecc g = y.ecc g ↔ x.q = y.q ∧ y.v = scale (-1) x.v := by
  rw [radial_match g hx hy]
  have inv := Rat.inv_mul_cancel _ (Rat.ne_of_gt y.positive)
  constructor
  · intro agree
    have same : x.q = y.q := by
      simp only [State.ray, radius, scale, Prod.mk.injEq] at agree
      exact Prod.ext (by grind) (by grind)
    have equal := radial_sq_eq radius (hx.trans hy.symm) energy
    have opp : x.radial = -y.radial := by
      have split : (x.radial-y.radial)*(x.radial+y.radial) = 0 := by grind
      have := Rat.mul_eq_zero.mp split
      grind
    have radial (z : State) (hz : z.h = 0) : scale (z.r^2) z.v = scale z.radial z.q := by
      rw [← z.metric]
      simp only [sq, State.radial, State.h, det, scale, Prod.mk.injEq] at *
      grind
    have a := radial x hx
    have b := radial y hy
    rw [radius, opp, same] at a
    refine ⟨same, ?_⟩
    simp only [scale, Prod.mk.injEq] at a b ⊢
    grind
  · rintro ⟨same,_⟩
    rw [State.ray, State.ray, radius, same]

-- Modern dependency score: 2/2 (M=2, H=0; transitive project theorems/axioms).
private theorem common_coeff {g : Gravity} {x y : State}
    (radius : x.r = y.r) (momentum : x.h = y.h) (energy : x.energy g = y.energy g)
    (outX : 0 ≤ x.radial) (outY : 0 ≤ y.radial) :
    x.coeff g = y.coeff g := by
  have equal := radial_sq_eq radius momentum energy
  have radial : x.radial = y.radial := by
    have split : (x.radial-y.radial)*(x.radial+y.radial) = 0 := by grind
    have := Rat.mul_eq_zero.mp split
    grind
  rw [State.coeff, State.coeff, radius, momentum, radial]

-- Modern dependency score: 1/1 (M=1, H=0; transitive project theorems/axioms).
private theorem rotation (z a b : Vec) (unit : sq z = 1) :
    sq (sub (mul z a) (mul z b)) = sq (sub a b) ∧
    det (mul z a) (mul z b) = det a b := by
  have diff : sub (mul z a) (mul z b) = mul z (sub a b) := by
    simp only [mul, sub, Prod.mk.injEq]
    grind
  rw [diff, mul_metric, unit, Rat.one_mul]
  simp only [mul, det, sq] at *
  grind

/-- At return from two parabolic passages the same rotation takes
both unit rays to their respective eccentricity vectors. We require
equal radii, equal angular momenta and outward motion. No numerical
force law or small step enters. -/
-- Modern dependency score: 7/7 (M=7, H=0; transitive project theorems/axioms).
theorem parabolic_returns {g : Gravity} {x y : State}
    (radius : x.r = y.r) (momentum : x.h = y.h)
    (zeroX : x.energy g = 0) (zeroY : y.energy g = 0)
    (outX : 0 ≤ x.radial) (outY : 0 ≤ y.radial) :
    sq (sub (x.ecc g) (y.ecc g)) = sq (sub x.ray y.ray) ∧
    det (x.ecc g) (y.ecc g) = det x.ray y.ray := by
  have coeff := common_coeff radius momentum (zeroX.trans zeroY.symm) outX outY
  have unit : sq (y.coeff g) = 1 := by rw [y.coeff_norm, zeroY]; grind
  rw [x.frame, y.frame, coeff]
  exact rotation _ _ _ unit

/-- In physical coordinates the second equality concerns the doubled
signed area of the terminal triangle. It requires no identification of
that triangle with the region of matched connectors. -/
-- Modern dependency score: 8/8 (M=8, H=0; transitive project theorems/axioms).
theorem return_triangle {g : Gravity} {x y : State}
    (radius : x.r = y.r) (momentum : x.h = y.h)
    (zeroX : x.energy g = 0) (zeroY : y.energy g = 0)
    (outX : 0 ≤ x.radial) (outY : 0 ≤ y.radial) :
    sq (sub x.q y.q) = x.r^2 * sq (sub (x.ecc g) (y.ecc g)) ∧
    det x.q y.q = x.r^2 * det (x.ecc g) (y.ecc g) := by
  have ⟨dist,area⟩ := parabolic_returns radius momentum zeroX zeroY outX outY
  rw [dist,area]
  have inv := Rat.inv_mul_cancel _ (Rat.ne_of_gt x.positive)
  simp only [State.ray, ← radius, sq, sub, det, scale]
  grind

end NewtonLimitDynamics.Diagnostic.Kepler

namespace NewtonLimitDynamics.Diagnostic.KeplerEscape
open Kepler Polygon.ChordAction

/-- Collinear position and velocity in scaled coordinates. The velocity
component drops out of the eccentricity because the determinant is zero. -/
def axialState (p : Pair) (nz : p.x ≠ 0) : State where
  q := (p.x,0)
  v := (p.d,0)
  r := p.x.abs
  positive := Rat.abs_pos_iff.mpr nz
  metric := by rw [abs_sq]; simp only [sq]; grind

def Reads (p : Pair) (e : Vec) : Prop :=
  ∃ nz : p.x ≠ 0, ∀ g : Gravity, (axialState p nz).ecc g = e

-- Modern dependency score: 1/1 (M=1, H=0; transitive project theorems/axioms).
private theorem on_right {p : Pair} (h : 0 < p.x) : Reads p (-1,0) := by
  refine ⟨Rat.ne_of_gt h, fun g => ?_⟩
  have := Rat.inv_mul_cancel _ (Rat.ne_of_gt h)
  simp only [State.ecc, State.h, State.ray, axialState, cw, det, scale, sub,
    Rat.abs_of_nonneg (Rat.le_of_lt h), Prod.mk.injEq]
  grind

-- Modern dependency score: 1/1 (M=1, H=0; transitive project theorems/axioms).
private theorem on_left {p : Pair} (h : p.x < 0) : Reads p (1,0) := by
  refine ⟨Rat.ne_of_lt h, fun g => ?_⟩
  have := Rat.inv_mul_cancel (-p.x) (by grind)
  simp only [State.ecc, State.h, State.ray, axialState, cw, det, scale, sub,
    Rat.abs_of_nonpos (Rat.le_of_lt h), Prod.mk.injEq]
  grind

-- Modern dependency score: 13/13 (M=13, H=0; transitive project theorems/axioms).
theorem even_reverses_vector {p : Pair} (h : Between evenLow p evenHigh) (i : Nat) :
    Reads p (-1,0) ∧ Reads (path p (21+i)) (1,0) := by
  have pos : 0 < evenLow.x := by decide +kernel
  have neg : 0 < -(path p (21+i)).x := (even_escape h i).2.1
  exact ⟨on_right (by have := h.1; grind), on_left (by grind)⟩

private def negativeEnd (_ b : Pair) := decide (b.x < 0)

set_option maxHeartbeats 4000000 in
-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
private theorem negative_sample : check negativeEnd 21 oddLow oddHigh = true := by decide +kernel

/-- The odd run restores the initial vector after changing it. The
outgoing chord cost still satisfies the escape lower bound. -/
-- Modern dependency score: 19/19 (M=19, H=0; transitive project theorems/axioms).
theorem odd_restores_vector {p : Pair} (h : Between oddLow p oddHigh)
    (s : Rat) (hs : 0 < s) (i : Nat) :
    Reads p (-1,0) ∧ Reads (path p 21) (1,0) ∧ Reads (path p (22+i)) (-1,0) ∧
    elapsed (outgoing p s hs 22 i) ≤ s^2 * cost (outgoing p s hs 22 i) := by
  have pos : 0 < oddLow.x := by decide +kernel
  obtain ⟨_,_,_,box,neg⟩ := replay negative_sample h
  simp only [negativeEnd, decide_eq_true_eq] at neg
  have right : 0 < (path p (22+i)).x := (odd_escape h i).2.1
  exact ⟨on_right (by have := h.1; grind), on_left (by have := box.2.1; grind),
    on_right right, odd_cost h s hs i⟩

end NewtonLimitDynamics.Diagnostic.KeplerEscape
