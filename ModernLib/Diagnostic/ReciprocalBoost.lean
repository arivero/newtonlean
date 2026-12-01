import ModernLib.Diagnostic.ReciprocalPhase
import ModernLib.Diagnostic.GalileanSliceAction

/-! Rational two-body actions with a constant symmetric kinetic matrix.

The original English statements and finite proofs below extend the project's
`ReciprocalPhase` spring calibration to a shared velocity cross term. The
potential is sampled at the drifted endpoint. Adjacent positive rational
cell lengths may differ. The exact centered action difference at a movable
vertex tests stationarity without a derivative or a continuum limit.
The Newton witnesses supply no action or potential premise. -/

namespace NewtonLimitDynamics.Diagnostic.ReciprocalBoost

open ReciprocalPhase

structure Kinetic where
  aa : Rat
  ab : Rat
  bb : Rat

def Kinetic.energy (K : Kinetic) (x y : Rat) : Rat :=
  (K.aa * x^2 + 2 * K.ab * x * y + K.bb * y^2) / 2

def Kinetic.pA (K : Kinetic) (x y : Rat) : Rat := K.aa * x + K.ab * y
def Kinetic.pB (K : Kinetic) (x y : Rat) : Rat := K.ab * x + K.bb * y

/-- Vary the joint interior position by `(a,b)`, fixing both outer vertices.
The potential on the outgoing cell has a fixed endpoint and cancels. -/
def vertexAction (K : Kinetic) (W : Phase) (h s : Rat) (z z' : State) (a b : Rat) : Rat :=
  h * K.energy (z.vA + a/h) (z.vB + b/h) - h * W.value (z'.qA+a) (z'.qB+b) +
  s * K.energy (z'.vA - a/s) (z'.vB - b/s)

/-- The two rational time steps cancel independently in the linear response. -/
-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem centered_vertex (K : Kinetic) (W : Phase) (h s : Rat) (hh : 0 < h) (hs : 0 < s)
    (z z' : State) (a b : Rat) :
    vertexAction K W h s z z' a b - vertexAction K W h s z z' (-a) (-b) =
      2 * (a * (K.pA z.vA z.vB - K.pA z'.vA z'.vB - h * W.dA z'.qA z'.qB) +
           b * (K.pB z.vA z.vB - K.pB z'.vA z'.vB - h * W.dB z'.qA z'.qB)) := by
  have eh : h * h⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have es : s * s⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  simp only [vertexAction, Kinetic.energy, Kinetic.pA, Kinetic.pB, Phase.value, Phase.dA,
    Phase.dB, Rat.div_def]
  grind

/-- The two independent vertex variations test both impulse equations. -/
-- Modern dependency score: 1/1 (M=1, H=0; transitive project theorems/axioms).
theorem vertex_iff (K : Kinetic) (W : Phase) (h s : Rat) (hh : 0 < h) (hs : 0 < s)
    (z z' : State) : (∀ a b, vertexAction K W h s z z' a b = vertexAction K W h s z z' (-a) (-b)) ↔
    K.pA z.vA z.vB - K.pA z'.vA z'.vB = h * W.dA z'.qA z'.qB ∧
    K.pB z.vA z.vB - K.pB z'.vA z'.vB = h * W.dB z'.qA z'.qB := by
  constructor
  · intro test
    have ea := centered_vertex K W h s hh hs z z' 1 0
    have eb := centered_vertex K W h s hh hs z z' 0 1
    rw [test 1 0] at ea
    rw [test 0 1] at eb
    grind
  · rintro ⟨eA,eB⟩ a b
    have e := centered_vertex K W h s hh hs z z' a b
    rw [eA,eB] at e
    grind

/-- Both discrete Euler–Lagrange equations on every calibrated orbit cell. -/
def Fits (K : Kinetic) (mA mB F k : Rat) (W : Phase) : Prop :=
  ∀ (h : Rat), 0 < h → ∀ z : State,
    let z' := cell mA mB F k h z
    K.pA z.vA z.vB - K.pA z'.vA z'.vB = h * W.dA z'.qA z'.qB ∧
    K.pB z.vA z.vB - K.pB z'.vA z'.vB = h * W.dB z'.qA z'.qB

/-- With invertible kinetic matrix, the stationary two-cell action singles out
exactly the measured outgoing velocities for every pair of positive durations. -/
-- Modern dependency score: 2/2 (M=2, H=0; transitive project theorems/axioms).
theorem stationary_iff_cell {K : Kinetic} {mA mB F k : Rat} {W : Phase}
    (fit : Fits K mA mB F k W) (det : K.aa * K.bb - K.ab^2 ≠ 0)
    (h s : Rat) (hh : 0 < h) (hs : 0 < s) (z : State) (x y : Rat) :
    let z' := cell mA mB F k h z
    let trial := { z' with vA := x, vB := y }
    (∀ a b, vertexAction K W h s z trial a b = vertexAction K W h s z trial (-a) (-b)) ↔
      x = z'.vA ∧ y = z'.vB := by
  dsimp only
  rw [vertex_iff K W h s hh hs]
  let z' := cell mA mB F k h z
  have ⟨eA,eB⟩ := fit h hh z
  change K.pA z.vA z.vB - K.pA z'.vA z'.vB = _ at eA
  change K.pB z.vA z.vB - K.pB z'.vA z'.vB = _ at eB
  change (_ - K.pA x y = _ ∧ _ - K.pB x y = _) ↔ x = z'.vA ∧ y = z'.vB
  constructor
  · rintro ⟨tx,ty⟩
    have ex : K.pA x y = K.pA z'.vA z'.vB := by grind
    have ey : K.pB x y = K.pB z'.vA z'.vB := by grind
    simp only [Kinetic.pA, Kinetic.pB] at ex ey
    have dx : (K.aa * K.bb - K.ab^2)*(x-z'.vA) = 0 := by
      have := congrArg (· * K.bb) ex
      have := congrArg (· * K.ab) ey
      grind
    have dy : (K.aa * K.bb - K.ab^2)*(y-z'.vB) = 0 := by
      have := congrArg (· * K.aa) ey
      have := congrArg (· * K.ab) ex
      grind
    have := (Rat.mul_eq_zero.mp dx).resolve_left det
    have := (Rat.mul_eq_zero.mp dy).resolve_left det
    grind
  · rintro ⟨rfl,rfl⟩
    exact ⟨eA,eB⟩

/-- Reciprocal acceleration is a single direction. A nonconstant spring tests
its two covector components through one shared mixed potential coefficient. -/
-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem boost_row_ratio {K : Kinetic} {mA mB F k : Rat} {W : Phase}
    (hA : 0 < mA) (hB : 0 < mB) (hk : k ≠ 0) (fit : Fits K mA mB F k W) :
    (K.aa + K.ab) * mB = (K.bb + K.ab) * mA := by
  have e0 := fit 1 (by decide) ⟨0,0,0,0⟩
  have eA := fit 1 (by decide) ⟨1,0,0,0⟩
  have eB := fit 1 (by decide) ⟨0,0,1,0⟩
  simp only [cell, Kinetic.pA, Kinetic.pB, Phase.dA, Phase.dB, slope, Rat.div_def] at e0 eA eB
  have h : k * ((K.aa + K.ab) * mA⁻¹ - (K.bb + K.ab) * mB⁻¹) = 0 := by grind
  have h' := (Rat.mul_eq_zero.mp h).resolve_left hk
  have ea := Rat.mul_inv_cancel mA (show mA ≠ 0 by grind)
  have eb := Rat.mul_inv_cancel mB (show mB ≠ 0 by grind)
  have he := congrArg (fun x : Rat => x * (mA*mB)) h'
  grind

/-- Add a boost-invariant relative kinetic energy `d (vA-vB)²/2`. -/
def family (mA mB c d : Rat) : Kinetic := ⟨c*mA+d, -d, c*mB+d⟩

def gain (mA mB c d : Rat) : Rat := c + d * (mA⁻¹ + mB⁻¹)

def scaledSpring (g F k : Rat) : Phase := ⟨g*F,-(g*F),g*k/2,-(g*k),g*k/2⟩

/-- The relative mode changes the potential coefficient needed to generate
exactly the same calibrated motions. The construction includes zero gain. -/
-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem family_fits {mA mB : Rat} (hA : 0 < mA) (hB : 0 < mB) (c d F k : Rat) :
    Fits (family mA mB c d) mA mB F k (scaledSpring (gain mA mB c d) F k) := by
  intro h _ z
  have ea := Rat.mul_inv_cancel mA (show mA ≠ 0 by grind)
  have eb := Rat.mul_inv_cancel mB (show mB ≠ 0 by grind)
  simp only [cell, family, gain, Kinetic.pA, Kinetic.pB, scaledSpring, Phase.dA,
    Phase.dB, slope, Rat.div_def]
  constructor <;> grind

/-- Complete classification for an unknown quadratic potential at nonzero spring slope. -/
-- Modern dependency score: 2/2 (M=2, H=0; transitive project theorems/axioms).
theorem fits_iff_family (K : Kinetic) {mA mB F k : Rat} (hA : 0 < mA) (hB : 0 < mB)
    (hk : k ≠ 0) : (∃ W, Fits K mA mB F k W) ↔ ∃ c d, K = family mA mB c d := by
  constructor
  · rintro ⟨W, fit⟩
    have ratio := boost_row_ratio hA hB hk fit
    refine ⟨(K.aa + K.ab) / mA, -K.ab, ?_⟩
    cases K with
    | mk x y z =>
      simp only [family, Kinetic.mk.injEq] at *
      exact ⟨by grind, by grind, by grind⟩
  · rintro ⟨c,d,rfl⟩
    exact ⟨_,family_fits hA hB c d F k⟩

/-- The measured potential normalization selects exactly the relative gain.
Knowing the spring strength in the action and the boost coefficient therefore
fixes the cross term separately. -/
-- Modern dependency score: 1/1 (M=1, H=0; transitive project theorems/axioms).
theorem fixed_spring_iff {mA mB F k : Rat} (hA : 0 < mA) (hB : 0 < mB) (hk : k ≠ 0)
    (c d g : Rat) : Fits (family mA mB c d) mA mB F k (scaledSpring g F k) ↔
    g = gain mA mB c d := by
  have refFit := family_fits hA hB c d F k
  constructor
  · intro test
    have atPos (x : Rat) := (test 1 (by decide) ⟨x,0,0,0⟩).1.symm.trans
      (refFit 1 (by decide) ⟨x,0,0,0⟩).1
    have e0 := atPos 0
    have e1 := atPos 1
    simp only [cell, scaledSpring, Phase.dA] at e0 e1
    have e : (g - gain mA mB c d)*k = 0 := by grind
    have := (Rat.mul_eq_zero.mp e).resolve_right hk
    grind
  · rintro rfl
    exact refFit

/-- A common straight time interval for the two trajectories. The list can
have different durations at every step. -/
structure Segment where
  dt : Rat
  vA : Rat
  vB : Rat
  positive : 0 < dt

def integral (f : Rat → Rat → Rat) : List Segment → Rat
  | [] => 0
  | h :: hs => h.dt * f h.vA h.vB + integral f hs

/-- The trial action samples a relative potential at each right endpoint,
with the same convention as the calibrated drift/impulse cell. -/
def action (K : Kinetic) (V : Rat → Rat) (u : Rat) (r : Rat) : List Segment → Rat
  | [] => 0
  | h :: hs =>
    let x := h.vA + u
    let y := h.vB + u
    let r' := r + h.dt * (x-y)
    h.dt * (K.energy x y - V r') + action K V u r' hs

/-- The common boost sees only the mass-weighted displacement and elapsed
 time. The relative kinetic coefficient and the relative potential cancel. -/
-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem polygon_boost (mA mB c d : Rat) (V : Rat → Rat) (u r : Rat) (p : List Segment) :
    action (family mA mB c d) V u r p - action (family mA mB c d) V 0 r p =
      c*u*integral (fun x y => mA*x + mB*y) p + c*(mA+mB)*u^2/2*integral (fun _ _ => 1) p := by
  induction p generalizing r with
  | nil => simp only [action, integral]; grind
  | cons h hs ih =>
    have e := ih (r + h.dt * (h.vA - h.vB))
    simp only [action, integral, Rat.add_zero, show h.vA + u - (h.vB + u) = h.vA - h.vB by grind]
    simp only [Kinetic.energy, family] at e ⊢
    clear ih
    grind

/-- The projections of a joint grid reproduce the two supplied paths by
splitting straight cells at breakpoints of the other body. -/
inductive Synchronizes : List GalileanSliceAction.Cell → List GalileanSliceAction.Cell → List Segment → Prop
  | nil : Synchronizes [] [] []
  | both (a b : GalileanSliceAction.Cell) {as bs p} (eq : a.dt = b.dt) (rest : Synchronizes as bs p) :
      Synchronizes (a::as) (b::bs) (⟨a.dt,a.velocity,b.velocity,a.positive⟩ :: p)
  | left (a b : GalileanSliceAction.Cell) {as bs p} (lt : a.dt < b.dt)
      (rest : Synchronizes as (⟨b.dt-a.dt,b.velocity,by grind⟩::bs) p) :
      Synchronizes (a::as) (b::bs) (⟨a.dt,a.velocity,b.velocity,a.positive⟩ :: p)
  | right (a b : GalileanSliceAction.Cell) {as bs p} (lt : b.dt < a.dt)
      (rest : Synchronizes (⟨a.dt-b.dt,a.velocity,by grind⟩::as) bs p) :
      Synchronizes (a::as) (b::bs) (⟨b.dt,a.velocity,b.velocity,b.positive⟩ :: p)

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
private theorem time_nonneg (p : List GalileanSliceAction.Cell) : 0 ≤ GalileanSliceAction.duration p := by
  induction p with
  | nil => exact Rat.le_refl
  | cons h hs ih =>
    change 0 ≤ h.dt * 1 + GalileanSliceAction.duration hs
    have := h.positive
    grind

/-- The earlier of the two next breakpoints consumes at least one original
cell. Positive rational grids of equal total time always admit a joint grid. -/
-- Modern dependency score: 1/1 (M=1, H=0; transitive project theorems/axioms).
theorem synchronize (p q : List GalileanSliceAction.Cell)
    (eq : GalileanSliceAction.duration p = GalileanSliceAction.duration q) :
    ∃ joint, Synchronizes p q joint := by
  cases p with
  | nil =>
    cases q with
    | nil => exact ⟨[], .nil⟩
    | cons b bs =>
      change 0 = b.dt * 1 + GalileanSliceAction.duration bs at eq
      have := time_nonneg bs
      have := b.positive
      grind
  | cons a as =>
    cases q with
    | nil =>
      change a.dt * 1 + GalileanSliceAction.duration as = 0 at eq
      have := time_nonneg as
      have := a.positive
      grind
    | cons b bs =>
      change a.dt * 1 + GalileanSliceAction.duration as = b.dt * 1 + GalileanSliceAction.duration bs at eq
      if e : a.dt = b.dt then
        obtain ⟨joint,h⟩ := synchronize as bs (by grind)
        exact ⟨_, .both a b e h⟩
      else if lt : a.dt < b.dt then
        let b' : GalileanSliceAction.Cell := ⟨b.dt-a.dt,b.velocity,by grind⟩
        obtain ⟨joint,h⟩ := synchronize as (b'::bs) (by
          change _ = (b.dt-a.dt)*1 + GalileanSliceAction.duration bs
          grind)
        exact ⟨_, .left a b lt h⟩
      else
        have lt' : b.dt < a.dt := by grind
        let a' : GalileanSliceAction.Cell := ⟨a.dt-b.dt,a.velocity,by grind⟩
        obtain ⟨joint,h⟩ := synchronize (a'::as) bs (by
          change (a.dt-b.dt)*1 + GalileanSliceAction.duration as = _
          grind)
        exact ⟨_, .right a b lt' h⟩
termination_by p.length + q.length

/-- Reading a joint grid recovers elapsed time and both original endpoint
displacements, including when one original step spans several of the other. -/
-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem synchronized_totals {p q joint} (h : Synchronizes p q joint) (mA mB : Rat) :
    integral (fun _ _ => 1) joint = GalileanSliceAction.duration p ∧
    integral (fun x y => mA*x + mB*y) joint =
      mA * GalileanSliceAction.displacement p + mB * GalileanSliceAction.displacement q := by
  induction h with
  | nil => simp only [integral, GalileanSliceAction.duration, GalileanSliceAction.displacement, GalileanSliceAction.action]; grind
  | both a b e rest ih | left a b e rest ih | right a b e rest ih =>
    simp only [integral, GalileanSliceAction.duration, GalileanSliceAction.displacement,
      GalileanSliceAction.action, id_eq, Rat.add_zero, Rat.mul_one] at ih ⊢
    grind

/-- With independently sampled velocities, the original one-body data suffice
to predict the interacting action's boost change on a common refinement. -/
-- Modern dependency score: 4/4 (M=4, H=0; transitive project theorems/axioms).
theorem independent_grid_boost (mA mB c d : Rat) (V : Rat → Rat) (u r : Rat)
    (p q : List GalileanSliceAction.Cell) (eq : GalileanSliceAction.duration p = GalileanSliceAction.duration q) :
    ∃ joint, Synchronizes p q joint ∧
      action (family mA mB c d) V u r joint - action (family mA mB c d) V 0 r joint =
      c*u*(mA*GalileanSliceAction.displacement p + mB*GalileanSliceAction.displacement q) +
      c*(mA+mB)*u^2/2*GalileanSliceAction.duration p := by
  obtain ⟨joint,sync⟩ := synchronize p q eq
  have ⟨ht,hx⟩ := synchronized_totals sync mA mB
  exact ⟨joint,sync,by rw [polygon_boost,hx,ht]⟩

/-- Keeping the same spring potential fixes the relative gain. Even with this
calibration there is no unique common-boost response. -/
-- Modern dependency score: 1/1 (M=1, H=0; transitive project theorems/axioms).
theorem same_spring_counterexample :
    let K := family 1 2 (1/4) (1/2)
    Fits (family 1 2 1 0) 1 2 0 1 (scaledSpring 1 0 1) ∧
    Fits K 1 2 0 1 (scaledSpring 1 0 1) ∧ K.ab ≠ 0 ∧ K.aa / 1 ≠ K.bb / 2 ∧
    K.aa * K.bb - K.ab^2 ≠ 0 ∧
    (∀ x y, x ≠ 0 ∨ y ≠ 0 → 0 < K.energy x y) := by
  have std := family_fits (mA := 1) (mB := 2) (by decide) (by decide) 1 0 0 1
  have alt := family_fits (mA := 1) (mB := 2) (by decide) (by decide) (1/4) (1/2) 0 1
  rw [show gain 1 2 1 0 = 1 by unfold gain; grind] at std
  rw [show gain 1 2 (1/4) (1/2) = 1 by unfold gain; grind] at alt
  refine ⟨std, alt, by unfold family; grind, by unfold family; grind, by unfold family; grind, ?_⟩
  intro x y h
  have ex := Lean.Grind.OrderedRing.sq_nonneg (a := x)
  have ey := Lean.Grind.OrderedRing.sq_nonneg (a := y)
  have ed := Lean.Grind.OrderedRing.sq_nonneg (a := x-y)
  simp only [family, Kinetic.energy]
  rcases h with hx | hy
  · have : x*x ≠ 0 := fun h => hx ((Rat.mul_eq_zero.mp h).elim id id)
    grind
  · have : y*y ≠ 0 := fun h => hy ((Rat.mul_eq_zero.mp h).elim id id)
    grind

end NewtonLimitDynamics.Diagnostic.ReciprocalBoost
