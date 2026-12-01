/-!
# Galilean boosts of rational polygonal actions

The free-particle Lagrangian and its Galilean boundary term are standard
classical mechanics (Daniel Arovas, *Physics 110A Course Notes*, §6.2.4,
equations (6.9)–(6.10), https://courses.physics.ucsd.edu/2007/Fall/physics110a/LECTURES/110_COURSE.pdf).
Here the original project statements concern a discrete converse for every
function on the rational velocity line. The proof uses two equal-duration
cells and additivity over the rationals. It requires no limiting process.

Straight subdivision also derives the duration factor in the action ansatz
from an arbitrary positive-time cell weight.

Newton's Laws Corollary V concerns mutual motions under uniform translation.
The action ansatz and its endpoint condition are additional modern premises.
The 30 November 2026 Gemini discussion, *From Newton's Polygons to Feynman's
Path Integrals*, pp. 63–77 and 91–99, proposed testing quadratic and cubic
cuts. A mechanical cell for density `v³` has weight `dx³ / dt²`.
-/

namespace NewtonLimitDynamics.Diagnostic.GalileanSliceAction

structure Cell where
  dt : Rat
  velocity : Rat
  positive : 0 < dt

/-- Additive, spatially and temporally homogeneous action on straight cells.
The parameter `u` adds a common velocity to every cell. -/
def action (f : Rat → Rat) (u : Rat) : List Cell → Rat
  | [] => 0
  | c :: cs => c.dt * f (c.velocity + u) + action f u cs

def duration : List Cell → Rat := action (fun _ => 1) 0
def displacement : List Cell → Rat := action id 0
def shift (f : Rat → Rat) (u : Rat) (p : List Cell) : Rat :=
  action f u p - action f 0 p

/-- For polygons with a common origin, matching these two totals matches
both spacetime endpoints. The comparison allows distinct time partitions. -/
def EndpointOnly (f : Rat → Rat) : Prop :=
  ∀ (u : Rat) (p q : List Cell), duration p = duration q →
    displacement p = displacement q → shift f u p = shift f u q

def unitCell (v : Rat) : Cell := ⟨1, v, by decide⟩

/-- The two polygons both run for two time units and end at `x + y`. -/
def TwoCellTest (f : Rat → Rat) : Prop :=
  ∀ u x y, shift f u [unitCell x, unitCell y] =
    shift f u [unitCell (x + y), unitCell 0]

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem endpoint_two_cells {f : Rat → Rat} (h : EndpointOnly f) : TwoCellTest f := by
  intro u x y
  apply h
  · rfl
  · simp only [displacement, action, unitCell, id_eq]
    grind

/-- Every additive rational-valued function on the rational line is linear. -/
-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
private theorem additive_rat (g : Rat → Rat)
    (add : ∀ x y, g (x + y) = g x + g y) (x : Rat) : g x = x * g 1 := by
  have zero : g 0 = 0 := by have := add 0 0; grind
  have natMul (n : Nat) (v : Rat) : g ((n : Rat) * v) = n * g v := by
    induction n with
    | zero => simp [zero]
    | succ n ih =>
      rw [Rat.natCast_add, Rat.natCast_ofNat, Rat.add_mul, Rat.one_mul, add, ih]
      grind
  have intVal (z : Int) : g (z : Rat) = z * g 1 := by
    cases z with
    | ofNat n =>
      change g ((n : Int) : Rat) = ((n : Int) : Rat) * g 1
      simpa only [Rat.intCast_natCast, Rat.mul_one] using natMul n 1
    | negSucc n =>
      have opp := add (n + 1 : Nat) (-((n + 1 : Nat) : Rat))
      change g ((-((n + 1 : Nat) : Int) : Int) : Rat) = ((-((n + 1 : Nat) : Int) : Int) : Rat) * g 1
      rw [Rat.intCast_neg, Rat.intCast_natCast]
      have pos := natMul (n + 1) 1
      grind
  have den : (x.den : Rat) ≠ 0 := fun h => x.den_nz (Rat.natCast_eq_zero_iff.mp h)
  have repr : (x.num : Rat) / x.den = x := by rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
  have clear : (x.den : Rat) * x = x.num := by grind
  have mult := natMul x.den x
  rw [clear, intVal] at mult
  grind

/-- The finite difference in one variable after removing its value at zero. -/
private def mixed (f : Rat → Rat) (u v : Rat) : Rat :=
  f (v + u) - f v - f u + f 0

/-- Two unit cells already force degree at most two, with arbitrary affine
part. All boosts and all rational intermediate vertices are tested. -/
-- Modern dependency score: 1/1 (M=1, H=0; transitive project theorems/axioms).
theorem two_cells_quadratic {f : Rat → Rat} (h : TwoCellTest f) :
    ∃ a b c : Rat, ∀ v, f v = a * v * v + b * v + c := by
  have add (u x y : Rat) : mixed f u (x + y) = mixed f u x + mixed f u y := by
    have test := h u x y
    simp [shift, action, unitCell] at test
    simp only [mixed]
    grind
  have linear (u v : Rat) := additive_rat (mixed f u) (add u) v
  have symm (u v : Rat) : mixed f u v = mixed f v u := by
    simp only [mixed, Rat.add_comm v u]
    grind
  let k := mixed f 1 1
  have bilinear (u v : Rat) : mixed f u v = k * u * v := by
    rw [linear u v, symm u 1, linear 1 u]
    dsimp [k]
    grind
  let g := fun v => f v - k / 2 * v * v - f 0
  have remainder (x y : Rat) : g (x + y) = g x + g y := by
    have eq := bilinear y x
    unfold mixed at eq
    dsimp [g]
    grind
  refine ⟨k / 2, g 1, f 0, fun v => ?_⟩
  have eq := additive_rat g remainder v
  change f v - k / 2 * v * v - f 0 = v * g 1 at eq
  grind

/-- Explicit boundary term on every finite rational schedule. -/
-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem quadratic_shift (a b c u : Rat) (p : List Cell) :
    shift (fun v => a * v * v + b * v + c) u p =
      2 * a * u * displacement p + (a * u * u + b * u) * duration p := by
  induction p with
  | nil => simp only [shift, action, displacement, duration]; grind
  | cons s p ih =>
    simp only [shift, displacement, duration, action, id_eq, Rat.add_zero, Rat.mul_one] at *
    grind

-- Modern dependency score: 4/4 (M=4, H=0; transitive project theorems/axioms).
theorem endpoint_iff_quadratic (f : Rat → Rat) :
    EndpointOnly f ↔ ∃ a b c : Rat, ∀ v, f v = a * v * v + b * v + c := by
  constructor
  · intro h
    exact two_cells_quadratic (endpoint_two_cells h)
  · rintro ⟨a, b, c, hf⟩
    rw [show f = _ from funext hf]
    intro u p q ht hx
    rw [quadratic_shift, quadratic_shift, ht, hx]

/-- Splitting a straight cell at any positive rational time preserves every
density's action, before and after each boost. -/
-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem split_cell (f : Rat → Rat) (u t s v : Rat) (ht : 0 < t) (hs : 0 < s)
    (p : List Cell) :
    action f u (⟨t + s, v, by grind⟩ :: p) =
      action f u (⟨t, v, ht⟩ :: ⟨s, v, hs⟩ :: p) := by
  simp only [action]
  grind

/-- Straight subdivision is an additional physical premise on a general
cell weight `W dt v`. It only constrains strictly positive durations. -/
def StraightAdditive (W : Rat → Rat → Rat) : Prop :=
  ∀ t s v, 0 < t → 0 < s → W (t + s) v = W t v + W s v

/-- At fixed velocity, positive rational subdivision fixes the action at
every duration from its value at unit time. Extend positive-time increments
by differences between two positive times, then use rational additivity. -/
-- Modern dependency score: 1/1 (M=1, H=0; transitive project theorems/axioms).
theorem straight_refinement_density {W : Rat → Rat → Rat} (h : StraightAdditive W)
    (t v : Rat) (ht : 0 < t) : W t v = t * W 1 v := by
  let base (x : Rat) := if 0 ≤ x then 1 else 1 - x
  have pos (x : Rat) : 0 < base x ∧ 0 < base x + x := by
    dsimp [base]
    split <;> grind
  let g (x : Rat) := W (base x + x) v - W (base x) v
  have atBase (x s : Rat) (hs : 0 < s) (hsx : 0 < s + x) :
      g x = W (s + x) v - W s v := by
    have left := h (base x + x) s v (pos x).2 hs
    have right := h (s + x) (base x) v hsx (pos x).1
    rw [show base x + x + s = s + x + base x by grind] at left
    dsimp [g]
    grind
  have add (x y : Rat) : g (x + y) = g x + g y := by
    let s := base x + base y
    have ⟨px, px'⟩ := pos x
    have ⟨py, py'⟩ := pos y
    have hs : 0 < s := by dsimp [s]; grind
    have hx : 0 < s + x := by dsimp [s]; grind
    have hxy : 0 < s + x + y := by dsimp [s]; grind
    rw [atBase (x + y) s hs (by grind), atBase x s hs hx, atBase y (s + x) hx hxy]
    rw [Rat.add_assoc]
    grind
  have agree (x : Rat) (hx : 0 < x) : g x = W x v := by
    rw [atBase x 1 (by decide) (by grind), h 1 x v (by decide) hx]
    grind
  simpa only [agree t ht, agree 1 (by decide)] using additive_rat g add t

/-- Full cell classification from straight refinement and the two-cell boost
test at a single duration. In displacement coordinates the three summands
become `a dx²/dt`, `b dx` and `c dt`. -/
-- Modern dependency score: 6/6 (M=6, H=0; transitive project theorems/axioms).
theorem refined_weight_iff (W : Rat → Rat → Rat) :
    (StraightAdditive W ∧ TwoCellTest (W 1)) ↔
      ∃ a b c : Rat, ∀ t v, 0 < t → W t v = t * (a * v * v + b * v + c) := by
  constructor
  · rintro ⟨hs, hp⟩
    obtain ⟨a, b, c, eq⟩ := two_cells_quadratic hp
    exact ⟨a, b, c, fun t v ht => by rw [straight_refinement_density hs t v ht, eq v]⟩
  · rintro ⟨a, b, c, eq⟩
    constructor
    · intro t s v ht hs
      rw [eq (t + s) v (by grind), eq t v ht, eq s v hs]
      grind
    · apply endpoint_two_cells
      apply (endpoint_iff_quadratic (W 1)).2
      exact ⟨a, b, c, fun v => by rw [eq 1 v (by decide), Rat.one_mul]⟩

/-- All affine weights pass. Their boost change contains only the elapsed
time, including the zero shift for constant densities. -/
-- Modern dependency score: 1/1 (M=1, H=0; transitive project theorems/axioms).
theorem affine_shift (b c u : Rat) (p : List Cell) :
    shift (fun v => b * v + c) u p = b * u * duration p := by
  simpa only [Rat.zero_mul, Rat.mul_zero, Rat.zero_add] using quadratic_shift 0 b c u p

/-- Converting a displacement to velocity supplies both inverse powers of time. -/
-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem cubic_cell (dx dt : Rat) (ht : 0 < dt) :
    action (fun v => v ^ 3) 0 [⟨dt, dx / dt, ht⟩] = dx ^ 3 / dt ^ 2 := by
  simp [action]
  grind

/-- The extra cubic boost term measures the sum of `dt * v²` along the
polygon, which can vary at fixed displacement and elapsed time. -/
-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem cubic_shift (u : Rat) (p : List Cell) :
    shift (fun v => v ^ 3) u p = 3 * u * action (fun v => v ^ 2) 0 p
      + 3 * u ^ 2 * displacement p + u ^ 3 * duration p := by
  induction p with
  | nil => simp only [shift, action, displacement, duration]; grind
  | cons s p ih =>
    simp only [shift, displacement, duration, action, id_eq, Rat.add_zero, Rat.mul_one] at *
    grind

/-- The rest path and the out-and-back path have the same endpoints. At boost
one their cubic action shifts are respectively two and eight. -/
-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem cubic_obstruction :
    let p := [unitCell 0, unitCell 0]
    let q := [unitCell 1, unitCell (-1)]
    duration p = duration q ∧ displacement p = displacement q ∧
      shift (fun v => v ^ 3) 1 p = 2 ∧ shift (fun v => v ^ 3) 1 q = 8 :=
  by
    simp only [duration, displacement, unitCell, action, shift, id_eq]
    grind

end NewtonLimitDynamics.Diagnostic.GalileanSliceAction
