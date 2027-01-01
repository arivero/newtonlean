import ModernLib.Polygon.ChordFan

/-!
# Kepler eccentricity at a radial encounter

Modern comparison for research/KeplerReflection.md. The ordinary vector
is v × h / μ − q/r (Bryan Weber, Classical Orbital Elements and the State
Vector, under “Eccentricity”, https://orbital-mechanics.space/classical-orbital-elements/orbital-elements-and-the-state-vector/).
The Levi-Civita change of variables below uses half the canonical momentum
of Theorem 1.12 in https://assets.press.princeton.edu/chapters/s7687.pdf#page=19.
The rational identities and bounds are derived here (OpenAI Codex,
1 January 2027). No priority or historical attribution is claimed.

The ordinary state requires r > 0. Only the polynomial invariant on the
lift is evaluated at collision. All products of planar vectors called
'mul' below are complex products, implemented as pairs of core rationals.
-/

namespace NewtonLimitDynamics.Diagnostic.Kepler
open Polygon.ChordAction

structure Gravity where
  μ : Rat
  positive : 0 < μ

structure State where
  q : Vec
  v : Vec
  r : Rat
  positive : 0 < r
  metric : sq q = r^2

def cw (x : Vec) : Vec := (x.2, -x.1)

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem scale_sq (t : Rat) (z : Vec) : sq (scale t z) = t^2 * sq z := by
  simp only [sq, scale]
  grind

def State.h (x : State) := det x.q x.v
def State.ray (x : State) := scale x.r⁻¹ x.q
def State.ecc (x : State) (g : Gravity) :=
  sub (scale (x.h / g.μ) (cw x.v)) x.ray
def State.energy (x : State) (g : Gravity) := sq x.v / 2 - g.μ / x.r

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem State.unit_ray (x : State) : sq x.ray = 1 := by
  have inv := Rat.inv_mul_cancel _ (Rat.ne_of_gt x.positive)
  have metric := x.metric
  simp only [ray, scale, sq] at *
  grind

/-- Only one-sided observations occur. This criterion does not restrict
the energy or prescribe the time spent at the singularity. -/
-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem radial_match (g : Gravity) {x y : State} (hx : x.h = 0) (hy : y.h = 0) :
    x.ecc g = y.ecc g ↔ x.ray = y.ray := by
  simp only [State.ecc, hx, hy, sub, scale, Prod.mk.injEq]
  grind

/-- At the same positive radius the eccentricity jump and position
jump differ by an explicit transverse velocity term. -/
-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem return_identity (g : Gravity) (x y : State) (hr : x.r = y.r) (hh : x.h = y.h) :
    scale g.μ (add (sub y.q x.q) (scale x.r (sub (y.ecc g) (x.ecc g)))) =
      scale (x.r * x.h) (cw (sub y.v x.v)) := by
  have hi := Rat.inv_mul_cancel _ (Rat.ne_of_gt x.positive)
  have div : x.h / g.μ * g.μ = x.h := Rat.div_mul_cancel (Rat.ne_of_gt g.positive)
  simp only [State.ecc, State.ray, ← hr, ← hh, scale, sub, add, cw, Prod.mk.injEq]
  grind

-- Modern dependency score: 2/2 (M=2, H=0; transitive project theorems/axioms).
private theorem difference_sq (a b : Vec) :
    sq (sub a b) ≤ 2 * (sq a + sq b) := by
  have h₁ := sq_nonneg (a.1+b.1)
  have h₂ := sq_nonneg (a.2+b.2)
  simp only [sub, sq]
  grind

/-- With common eccentricity, bounded speed at the comparison radius and
small angular momentum force a small separation, for any energy sign. -/
-- Modern dependency score: 5/5 (M=5, H=0; transitive project theorems/axioms).
theorem return_bound (g : Gravity) (x y : State) (hr : x.r = y.r) (hh : x.h = y.h)
    (he : x.ecc g = y.ecc g) :
    g.μ^2 * sq (sub y.q x.q) ≤
      2 * (x.r * x.h)^2 * (sq y.v + sq x.v) := by
  have h := return_identity g x y hr hh
  rw [← he] at h
  have eq : scale g.μ (sub y.q x.q) = scale (x.r*x.h) (cw (sub y.v x.v)) := by
    simpa only [add, sub, scale, Rat.sub_self, Rat.mul_zero, Rat.add_zero] using h
  have rot (z : Vec) : sq (cw z) = sq z := by simp only [sq, cw]; grind
  rw [← scale_sq, eq, scale_sq, rot]
  have := Rat.mul_le_mul_of_nonneg_left (difference_sq y.v x.v) (sq_nonneg (x.r*x.h))
  grind

/-! ## Levi-Civita coordinates, dt/ds = |z|², w = 2 dz/ds -/

def mul (a b : Vec) : Vec := (a.1*b.1 - a.2*b.2, a.1*b.2 + a.2*b.1)
def square (z : Vec) := mul z z

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem mul_metric (a b : Vec) : sq (mul a b) = sq a * sq b := by
  simp only [sq, mul]
  grind

-- Modern dependency score: 1/1 (M=1, H=0; transitive project theorems/axioms).
theorem square_metric (z : Vec) : sq (square z) = (sq z)^2 := by
  rw [square, mul_metric]
  grind

structure Lift where
  z : Vec
  w : Vec

namespace Lift

def Shell (x : Lift) (g : Gravity) (E : Rat) : Prop :=
  sq x.w = 2 * g.μ + 2 * E * sq x.z

def state (x : Lift) (h : 0 < sq x.z) : State where
  q := square x.z
  v := scale (sq x.z)⁻¹ (mul x.z x.w)
  r := sq x.z
  positive := h
  metric := square_metric _

/-- The numerator 2μ e is defined even on the collision fibre. -/
def invariant (E : Rat) (x : Lift) : Vec :=
  sub (scale (2*E) (square x.z)) (square x.w)

-- Modern dependency score: 2/2 (M=2, H=0; transitive project theorems/axioms).
theorem angular (x : Lift) (h : 0 < sq x.z) : (x.state h).h = det x.z x.w := by
  have id : det (square x.z) (mul x.z x.w) = sq x.z * det x.z x.w := by
    simp only [square, det, mul, sq]
    grind
  have d (r : Rat) (a b : Vec) : det a (scale r b) = r * det a b := by
    simp only [det, scale]
    grind
  change det _ _ = _
  rw [state, d, id, ← Rat.mul_assoc, Rat.inv_mul_cancel _ (Rat.ne_of_gt h), Rat.one_mul]

-- Modern dependency score: 3/3 (M=3, H=0; transitive project theorems/axioms).
theorem physical_energy {x : Lift} {g : Gravity} {E : Rat}
    (shell : x.Shell g E) (h : 0 < sq x.z) : (x.state h).energy g = E := by
  have inv := Rat.inv_mul_cancel _ (Rat.ne_of_gt h)
  simp only [State.energy, state, scale_sq, mul_metric, show sq x.w = _ from shell, Rat.div_def]
  grind

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
private theorem eccentric_numerator (x : Lift) :
    sub (scale (2 * det x.z x.w) (cw (mul x.z x.w))) (scale (sq x.w) (square x.z)) =
      scale (-(sq x.z)) (square x.w) := by
  simp only [det, mul, scale, sub, square, cw, sq, Prod.mk.injEq]
  grind

-- Modern dependency score: 4/4 (M=4, H=0; transitive project theorems/axioms).
theorem physical_ecc {x : Lift} {g : Gravity} {E : Rat}
    (shell : x.Shell g E) (h : 0 < sq x.z) :
    scale (2*g.μ) ((x.state h).ecc g) = invariant E x := by
  have inv := Rat.inv_mul_cancel _ (Rat.ne_of_gt h)
  have div : det x.z x.w / g.μ * g.μ = det x.z x.w :=
    Rat.div_mul_cancel (Rat.ne_of_gt g.positive)
  have alg := eccentric_numerator x
  rw [show sq x.w = _ from shell] at alg
  rw [State.ecc, angular]
  simp only [state, State.ray, invariant, sub, cw, scale, Prod.mk.injEq] at alg ⊢
  grind

/-! The fundamental matrix of z' = w/2, w' = E z has diagonal c,
upper right b and lower left 2 E b. Its determinant is one. All
statements below use the finite transfer, including when z vanishes.
The continuous derivation of the matrix is separate. -/

structure Transfer (E : Rat) where
  c : Rat
  b : Rat
  unit : c^2 - 2*E*b^2 = 1

variable {E : Rat} {g : Gravity}

def advance (f : Transfer E) (x : Lift) : Lift :=
  ⟨add (scale f.c x.z) (scale f.b x.w), add (scale (2*E*f.b) x.z) (scale f.c x.w)⟩

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem advance_shell (f : Transfer E) {x : Lift} (shell : x.Shell g E) :
    (advance f x).Shell g E := by
  have h := f.unit
  simp only [Shell, advance, add, scale, sq] at shell ⊢
  grind

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem advance_invariant (f : Transfer E) (x : Lift) :
    invariant E (advance f x) = invariant E x := by
  have h := f.unit
  simp only [invariant, advance, add, sub, scale, square, mul, Prod.mk.injEq]
  grind

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
private theorem cancel_scale (g : Gravity) (a b : Vec) :
    a = b ↔ scale (2*g.μ) a = scale (2*g.μ) b := by
  have inv := Rat.inv_mul_cancel g.μ (Rat.ne_of_gt g.positive)
  simp only [scale, Prod.mk.injEq]
  grind

-- Modern dependency score: 8/8 (M=8, H=0; transitive project theorems/axioms).
theorem advance_ecc (f : Transfer E) {x : Lift} (shell : x.Shell g E)
    (before : 0 < sq x.z) (after : 0 < sq (advance f x).z) :
    ((advance f x).state after).ecc g = (x.state before).ecc g := by
  rw [cancel_scale g, physical_ecc (advance_shell f shell), physical_ecc shell,
    advance_invariant]

def collision (w : Vec) : Lift := ⟨(0,0),w⟩

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem collision_shell {w : Vec} (hw : sq w = 2*g.μ) :
    (collision w).Shell g E := by
  change sq w = 2*g.μ + 2*E*sq (0,0)
  rw [hw]
  simp only [sq]
  grind

-- Modern dependency score: 2/2 (M=2, H=0; transitive project theorems/axioms).
theorem positive_radius (f : Transfer E) {w : Vec} (hw : sq w = 2*g.μ) (hb : f.b ≠ 0) :
    0 < sq (advance f (collision w)).z := by
  have eq : (advance f (collision w)).z = scale f.b w := by
    simp only [advance, collision, add, scale, Rat.mul_zero, Rat.zero_add]
  rw [eq, scale_sq, hw]
  have pos := g.positive
  have a : 0 < f.b^2 := by
    rw [← abs_sq]
    exact Rat.pow_pos (Rat.abs_pos_iff.mpr hb)
  exact Rat.mul_pos a (by grind)

/-- Reading only at positive radius, every transfer from a given
collision state returns the same eccentricity, including across energies. -/
-- Modern dependency score: 11/11 (M=11, H=0; transitive project theorems/axioms).
theorem collision_value (f : Transfer E) {w : Vec} (hw : sq w = 2*g.μ) (hb : f.b ≠ 0) :
    scale (2*g.μ) (((advance f (collision w)).state (positive_radius f hw hb)).ecc g) =
      scale (-1) (square w) := by
  rw [physical_ecc (advance_shell f (collision_shell hw)), advance_invariant]
  simp only [invariant, collision, square, mul, scale, sub, Prod.mk.injEq]
  grind

-- Modern dependency score: 4/4 (M=4, H=0; transitive project theorems/axioms).
private theorem square_eq_iff (u v : Vec) :
    square u = square v ↔ u = v ∨ u = scale (-1) v := by
  constructor
  · intro h
    have fac : mul (sub u v) (add u v) = (0,0) := by
      simp only [square, mul, add, sub, Prod.mk.injEq] at *
      grind
    have zero {a b : Vec} (h : mul a b = (0,0)) : a = (0,0) ∨ b = (0,0) := by
      have prod : sq a * sq b = 0 := by
        rw [← mul_metric,h]
        simp only [sq]
        grind
      have van {z : Vec} (hz : sq z = 0) : z = (0,0) := by
        have hx := sq_nonneg z.1
        have hy := sq_nonneg z.2
        unfold sq at hz
        have a := UnitOfAction.eq_zero_of_mul_self (a := z.1) (by grind)
        have b := UnitOfAction.eq_zero_of_mul_self (a := z.2) (by grind)
        exact Prod.ext a b
      exact (Rat.mul_eq_zero.mp prod).imp van van
    have := zero fac
    simp only [sub, add, scale, Prod.mk.injEq] at *
    grind
  · rintro (rfl | rfl) <;> simp only [square, mul, scale, Prod.mk.injEq] <;> grind

/-- Two independently chosen regularized arcs match in physical
eccentricity exactly when the two collision momenta agree up to the
sign of the double cover. Equal norms alone do not ensure this. -/
-- Modern dependency score: 17/17 (M=17, H=0; transitive project theorems/axioms).
theorem collision_match_iff {E' : Rat} (f : Transfer E) (j : Transfer E')
    {u v : Vec} (hu : sq u = 2*g.μ) (hv : sq v = 2*g.μ) (hf : f.b ≠ 0) (hj : j.b ≠ 0) :
    ((advance f (collision u)).state (positive_radius f hu hf)).ecc g =
      ((advance j (collision v)).state (positive_radius j hv hj)).ecc g ↔
      u = v ∨ u = scale (-1) v := by
  rw [cancel_scale g, collision_value f hu hf, collision_value j hv hj, ← square_eq_iff]
  simp only [scale, Prod.mk.injEq]
  grind

def Transfer.reverse (f : Transfer E) : Transfer E := ⟨f.c, -f.b, by have := f.unit; grind⟩

/-- Opposite regularized times about the same collision give the same
position and reversed velocity. No velocity is evaluated at the origin. -/
-- Modern dependency score: 18/18 (M=18, H=0; transitive project theorems/axioms).
theorem reflected (f : Transfer E) {w : Vec} (hw : sq w = 2*g.μ) (hb : f.b ≠ 0) :
    let a := (advance f.reverse (collision w)).state
      (positive_radius f.reverse hw (by simp only [Transfer.reverse]; grind))
    let b := (advance f (collision w)).state (positive_radius f hw hb)
    a.q = b.q ∧ a.v = scale (-1) b.v ∧ a.ecc g = b.ecc g := by
  have hr : f.reverse.b ≠ 0 := by simp only [Transfer.reverse]; grind
  refine ⟨?_,?_,(collision_match_iff f.reverse f hw hw hr hb).mpr (Or.inl rfl)⟩
  · simp only [state, advance, collision, Transfer.reverse, square, mul, add, scale, Prod.mk.injEq]
    grind
  · simp only [state, advance, collision, Transfer.reverse, mul, add, scale, sq, Prod.mk.injEq]
    grind

end Lift
end NewtonLimitDynamics.Diagnostic.Kepler
