/-!
# Energy and weak error on a variable real-time grid

Original project derivations, 12 December 2026. Modern diagnostic for
the path-integral comparison in NewtonLean #8. The note in
research/action-arguments/261212gptcodexv1Arg014.md derives the weak
equation. No primary historical proof imports this module.

Use real bilinear tests on a complex wave space. Shift u a d means
u + a d, J is the quarter turn, and omega v d is (v, J d). The rational
interface lists only the needed identities. A source interaction is
attractive when the energy q is below the free form t. The Hilbert
space realization, unbounded operators and limit are separate.
-/

namespace NewtonLimitDynamics.Diagnostic.WaveSlice

structure Forms (X : Type) where
  shift : X → Rat → X → X
  J : X → X
  n : X → Rat
  q : X → X → Rat
  t : X → X → Rat
  omega : X → X → Rat
  norm_pos : ∀ d, 0 ≤ n d
  energy_pos : ∀ d, 0 ≤ q d d
  attractive : ∀ d, q d d ≤ t d d
  expand : ∀ u a d, q (shift u a d) (shift u a d) =
    q u u + 2*a*q d u + a*a*q d d
  linear : ∀ v u a d, q v (shift u a d) = q v u + a*q v d
  rotate : ∀ d, q (J d) (J d) = q d d
  q_orth : ∀ d, q (J d) d = 0
  t_orth : ∀ d, t (J d) d = 0
  skew : ∀ d, omega d d = 0
  turn_norm : ∀ d, omega (J d) d = n d
  add : ∀ v u d, omega v (shift u 1 d) = omega v u + omega v d

structure Cell (X : Type) where
  s : Rat
  θ : Rat
  d : X

variable {X : Type} (F : Forms X)

def next (u : X) (p : Cell X) := F.shift u 1 p.d

/-- The increment is supplied and must satisfy the equation for every test. -/
def Equation (u : X) (p : Cell X) : Prop :=
  ∀ v, F.omega v p.d = p.s * (F.q v u + p.θ * F.t v p.d)

/-- The remainder in the norm estimate is an actual quadratic form. -/
def remainder (u : X) (p : Cell X) :=
  F.shift (F.shift u p.θ p.d) (-p.θ) (F.J p.d)

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem exact_step {u : X} {p : Cell X} (hs : 0 < p.s) (law : Equation F u p) :
    let a := F.t p.d p.d - F.q p.d p.d
    let w := remainder F u p
    F.q (next F u p) (next F u p) + (2*p.θ-1)*F.t p.d p.d + a = F.q u u ∧
    2*p.θ*F.n p.d + p.s*(F.q w w + 2*p.θ*p.θ*a) = p.s*F.q u u := by
  have work := law p.d
  rw [F.skew] at work
  have cross := (Rat.mul_eq_zero.mp work.symm).resolve_left (show p.s ≠ 0 by grind)
  have size := law (F.J p.d)
  rw [F.turn_norm, F.t_orth] at size
  simp only [next, remainder, F.expand, F.linear, F.q_orth, F.rotate]
  grind

/-- Half of the kinetic term suffices even when every cell chooses a
different fraction. The norm on the left is squared. -/
-- Modern dependency score: 1/1 (M=1, H=0; transitive project theorems/axioms).
theorem step_bound {u : X} {p : Cell X} (hs : 0 < p.s) (law : Equation F u p)
    (half : 1 ≤ 2*p.θ) :
    F.q (next F u p) (next F u p) ≤ F.q u u ∧
    2*p.θ*F.n p.d ≤ p.s*F.q u u := by
  obtain ⟨loss, size⟩ := exact_step F hs law
  have gap : 0 ≤ F.t p.d p.d - F.q p.d p.d := by
    have := F.attractive p.d
    grind
  have damp := Rat.mul_nonneg (show 0 ≤ 2*p.θ-1 by grind)
    (show 0 ≤ F.t p.d p.d by have := F.energy_pos p.d; grind)
  have θ : 0 ≤ p.θ := by grind
  have term := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
    (show (0 : Rat) ≤ 2 by decide) θ) θ) gap
  have rest := F.energy_pos (remainder F u p)
  have cost := Rat.mul_nonneg (Rat.le_of_lt hs)
    (show 0 ≤ F.q (remainder F u p) (remainder F u p) +
      2*p.θ*p.θ*(F.t p.d p.d - F.q p.d p.d) by grind)
  grind

def RegularTest (v : X) (L2 : Rat) : Prop :=
  ∀ d, F.t v d * F.t v d ≤ L2 * F.n d

def Allowed (u : X) (h : Rat) (p : Cell X) : Prop :=
  0 < p.s ∧ p.s ≤ h ∧ 1 ≤ 2*p.θ ∧ p.θ ≤ 1 ∧ Equation F u p

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
private theorem abs_from_square {x R : Rat} (hR : 0 ≤ R) (bound : x*x ≤ R*R) :
    -R ≤ x ∧ x ≤ R := by
  rcases Rat.le_total (a := x) (b := R) with h | h
  · rcases Rat.le_total (a := -R) (b := x) with hx | hx
    · exact ⟨hx,h⟩
    · by_cases eq : -R = x
      · grind
      · have := Rat.mul_pos (show 0 < -x-R by grind) (show 0 < -x+R by grind)
        grind
  · by_cases eq : x = R
    · grind
    · have := Rat.mul_pos (show 0 < x-R by grind) (show 0 < x+R by grind)
      grind

-- Modern dependency score: 3/3 (M=3, H=0; transitive project theorems/axioms).
private theorem tested_step {u v : X} {p : Cell X} {L2 h E R : Rat}
    (valid : Allowed F u h p) (test : RegularTest F v L2)
    (en : F.q u u ≤ E) (pos : 0 ≤ L2) (radius : 0 ≤ R)
    (r2 : h*L2*E ≤ 2*R*R) :
    F.q (next F u p) (next F u p) ≤ E ∧
      -p.s*R ≤ F.omega v p.d - p.s*F.q v u ∧
      F.omega v p.d - p.s*F.q v u ≤ p.s*R := by
  obtain ⟨hs, fit, half, cap, law⟩ := valid
  have ⟨loss, size⟩ := step_bound F hs law half
  have th : 0 ≤ p.θ := by grind
  have e : 0 ≤ E := by have := F.energy_pos u; grind
  have s := Rat.le_of_lt hs
  have a := Rat.mul_le_mul_of_nonneg_left (test p.d) (Rat.mul_nonneg th th)
  have b := Rat.mul_le_mul_of_nonneg_left size (Rat.mul_nonneg th pos)
  have c := Rat.mul_le_mul_of_nonneg_left en (Rat.mul_nonneg (Rat.mul_nonneg th pos) s)
  have d := Rat.mul_le_mul_of_nonneg_right cap (Rat.mul_nonneg (Rat.mul_nonneg pos s) e)
  have l := Rat.mul_le_mul_of_nonneg_right fit (Rat.mul_nonneg pos e)
  have bound : (p.θ*F.t v p.d)*(p.θ*F.t v p.d) ≤ R*R := by grind
  have ⟨lo, hi⟩ := abs_from_square radius bound
  have low := Rat.mul_le_mul_of_nonneg_left lo s
  have high := Rat.mul_le_mul_of_nonneg_left hi s
  have eq := law v
  grind

def endpoint (u : X) : List (Cell X) → X
  | [] => u
  | p :: ps => endpoint (next F u p) ps

def duration : List (Cell X) → Rat
  | [] => 0
  | p :: ps => p.s + duration ps

def integral (v u : X) : List (Cell X) → Rat
  | [] => 0
  | p :: ps => p.s*F.q v u + integral v (next F u p) ps

def Grid (h : Rat) (u : X) : List (Cell X) → Prop
  | [] => True
  | p :: ps => Allowed F u h p ∧ Grid h (next F u p) ps

/-- Weak evolution tested on the actual sequence of states. E is any
upper bound on the initial energy. The same hypotheses apply on prefixes. -/
-- Modern dependency score: 4/4 (M=4, H=0; transitive project theorems/axioms).
theorem grid_bound {h E R L2 : Rat} {v u : X} {ps : List (Cell X)}
    (grid : Grid F h u ps) (test : RegularTest F v L2)
    (en : F.q u u ≤ E) (pos : 0 ≤ L2) (radius : 0 ≤ R)
    (r2 : h*L2*E ≤ 2*R*R) :
    let w := endpoint F u ps
    let err := F.omega v w - F.omega v u - integral F v u ps
    F.q w w ≤ E ∧ -(duration ps)*R ≤ err ∧ err ≤ duration ps*R := by
  induction ps generalizing u with
  | nil => simp only [endpoint, duration, integral]; grind
  | cons p ps ih =>
    obtain ⟨step, tail⟩ := grid
    have ⟨bound, lo, hi⟩ := tested_step F step test en pos radius r2
    have ⟨last, low, high⟩ := ih tail bound
    have add : F.omega v (next F u p) = F.omega v u + F.omega v p.d := F.add v u p.d
    simp only [endpoint, duration, integral]
    grind

/-! A free complex mode with unit frequency. These data check the
interface and the sharpness of the estimates inside Lean. -/

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
private theorem sq (x : Rat) : 0 ≤ x*x := by
  rcases Rat.le_total (a := 0) (b := x) with h | h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
    grind

def mode : Forms (Rat × Rat) where
  shift u a d := (u.1+a*d.1,u.2+a*d.2)
  J d := (-d.2,d.1)
  n d := d.1*d.1+d.2*d.2
  q v u := v.1*u.1+v.2*u.2
  t v u := v.1*u.1+v.2*u.2
  omega v d := v.2*d.1-v.1*d.2
  norm_pos d := by have := sq d.1; have := sq d.2; grind
  energy_pos d := by have := sq d.1; have := sq d.2; grind
  attractive := by intros; grind
  expand := by intros; grind
  linear := by intros; grind
  rotate := by intros; grind
  q_orth := by intros; grind
  t_orth := by intros; grind
  skew := by intros; grind
  turn_norm := by intros; grind
  add := by intros; grind

/-- Below the half threshold a free mode gains energy at every positive step size.
The chosen starting amplitude clears the denominator of the implicit solve. -/
-- Modern dependency score: 1/1 (M=1, H=0; transitive project theorems/axioms).
theorem free_growth (s θ : Rat) (hs : 0 < s) (small : 2*θ < 1) :
    let u : Rat × Rat := (1+θ*θ*s*s,0)
    let p : Cell (Rat × Rat) := ⟨s,θ,(-θ*s*s,-s)⟩
    Equation mode u p ∧ mode.q u u < mode.q (next mode u p) (next mode u p) := by
  have pos := Rat.mul_pos hs hs
  have amp : 0 < 1+θ*θ*s*s := by have := sq (θ*s); grind
  have := Rat.mul_pos (Rat.mul_pos pos amp) (show 0 < 1-2*θ by grind)
  simp only [Equation, next, mode]
  constructor
  · intro v; grind
  · grind

/-- Equality in the squared weak-error estimate, with h = 1, E = 4,
L² = 2 and R = 2. The test condition holds on all increments. -/
-- Modern dependency score: 1/1 (M=1, H=0; transitive project theorems/axioms).
theorem sharp_test :
    let u : Rat × Rat := (2,0)
    let v : Rat × Rat := (1,1)
    let ps : List (Cell (Rat × Rat)) := [⟨1,1,(-1,-1)⟩]
    Grid mode 1 u ps ∧ RegularTest mode v 2 ∧ mode.q u u = 4 ∧
      mode.omega v (endpoint mode u ps) - mode.omega v u - integral mode v u ps =
        -(duration ps)*2 := by
  simp only [Grid, Allowed, Equation, RegularTest, endpoint, next, integral, duration, mode]
  have regular : ∀ d : Rat × Rat, (1*d.1+1*d.2)*(1*d.1+1*d.2) ≤ 2*(d.1*d.1+d.2*d.2) := by
    intro d
    have := sq (d.1-d.2)
    grind
  grind

end NewtonLimitDynamics.Diagnostic.WaveSlice
