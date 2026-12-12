import BarrowLib.Polygon.CentralSchedule

/-!
# Response to an initial velocity change on a Newton polygon

Modern diagnostic, original project statements and proofs (12 December
2026, 6.1 Sol Max). The right endpoint is the one in CentralSchedule.cell.
For a restoring acceleration with secant slopes in [-w,0], the displacement
between launches separated by speed d is between d*T*(1-5*w*T²/24) and d*T
on every nonnegative schedule with w*T² ≤ 24/5. Two equal harmonic steps give
the coefficient 1/8. Reversing the step list interchanges the off-diagonal
transfer entries up to -w. This is a finite rational calculation. No
historical witness or Hilbert-space representation is assumed here.
-/

namespace NewtonLimitDynamics.Diagnostic.HarmonicResponse

open NewtonLimitDynamics.Polygon NewtonLimitDynamics.Polygon.TimeSubdivision

abbrev State := Rat × Rat

def step (F : Rat → Rat) (h : Rat) (z : State) : State :=
  let x := z.1 + h*z.2
  (x, z.2 + h*F x)

def run (F : Rat → Rat) : List Rat → State → State
  | [], z => z
  | h :: hs, z => run F hs (step F h z)

def readX (s : Point × Point) : State := (s.1.1.toRat, s.2.1.toRat)

/-- Read the first coordinate in the actual represented schedule. The field
hypothesis is pointwise and does not require extensionality in the other coordinate. -/
-- Modern dependency score: 0/2 (M=0, H=2; transitive project theorems/axioms).
theorem read_schedule (a : CentralSchedule.Field) (F : Rat → Rat)
    (axis : ∀ q, (a q).1.toRat = F q.1.toRat) (hs : List Fraction) (s : Point × Point) :
    readX (CentralSchedule.schedule a hs s) = run F (hs.map Fraction.toRat) (readX s) := by
  induction hs generalizing s with
  | nil => rfl
  | cons h hs ih =>
    rw [CentralSchedule.schedule, ih, List.map_cons, run]
    simp only [readX, CentralSchedule.cell, pointAdd, pointScale, Fraction.toRat_add,
      Fraction.toRat_mul, axis, step]

def Restoring (F : Rat → Rat) (w : Rat) : Prop :=
  ∀ x y, y ≤ x → 0 ≤ F y - F x ∧ F y - F x ≤ w*(x-y)

/-- Twenty-four times the integral of the decreasing majorant of
r ↦ r(u-r) up to t. Its value at u is 5u³. -/
private def budget (u t : Rat) : Rat :=
  6*t*u*u - if 2*t ≤ u then 0 else (2*t-u)^3

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
private theorem sq_nonneg (x : Rat) : 0 ≤ x*x := by
  by_cases H : 0 ≤ x
  · exact Rat.mul_nonneg H H
  · have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
    grind

-- Modern dependency score: 1/1 (M=1, H=0; transitive project theorems/axioms).
private theorem budget_step {t r u : Rat} (le : t ≤ r) :
    24*(r-t)*(u-r)*r ≤ budget u r - budget u t := by
  unfold budget
  by_cases low : 2*r ≤ u
  · rw [ite_eq_left low, ite_eq_left (show 2*t ≤ u by grind)]
    have := Rat.mul_nonneg (show 0 ≤ r-t by grind) (sq_nonneg (u-2*r))
    grind
  rw [ite_eq_right low]
  by_cases early : 2*t ≤ u
  · rw [ite_eq_left early]
    have := Rat.mul_nonneg (show 0 ≤ 6*(r-t)-(2*r-u) by grind) (sq_nonneg (2*r-u))
    grind
  rw [ite_eq_right early]
  have := Rat.mul_nonneg (show 0 ≤ 2*(2*r-u)+(2*t-u) by grind) (sq_nonneg (r-t))
  grind

-- Modern dependency score: 2/2 (M=2, H=0; transitive project theorems/axioms).
private theorem budget_cap {t u T : Rat} (ht : 0 ≤ t) (hu : t ≤ u) (hT : u ≤ T) :
    budget u t ≤ 5*T*T*u := by
  have n : 0 ≤ u := by grind
  have a := budget_step (u := u) hu
  have b : budget u u = 5*u*u*u := by
    unfold budget
    split
    · have : u = 0 := by grind
      rw [this]
      grind
    · grind
  have c := Rat.mul_nonneg (show 0 ≤ T-u by grind) (show 0 ≤ T+u by grind)
  have := Rat.mul_le_mul_of_nonneg_right (show u*u ≤ T*T by grind) n
  grind

-- Modern dependency score: 2/2 (M=2, H=0; transitive project theorems/axioms).
private theorem loss_bound {r t u w d f h : Rat}
    (eq : r = t+h) (hu : r ≤ u) (hw : 0 ≤ w) (hd : 0 ≤ d)
    (hf : 0 ≤ f) (cap : f ≤ w*(r*d)) (hh : 0 ≤ h) :
    0 ≤ (u-r)*h*f ∧ 24*((u-r)*h*f) ≤ w*(budget u r-budget u t)*d := by
  have b := Rat.mul_le_mul_of_nonneg_left cap (Rat.mul_nonneg (show 0 ≤ u-r by grind) hh)
  have c := Rat.mul_le_mul_of_nonneg_right (budget_step (u := u) (show t ≤ r by grind))
    (Rat.mul_nonneg hw hd)
  subst r
  exact ⟨Rat.mul_nonneg (Rat.mul_nonneg (by grind) hh) hf, by grind⟩

/-- At time t extrapolate the two launches freely to every remaining u.
A kick spends at most the corresponding increment of the budget. -/
private def Envelope (T w d t : Rat) (x y : State) : Prop :=
  ∀ u : Rat, t ≤ u → u ≤ T →
    let gap := x.1 - y.1 + (u-t)*(x.2-y.2)
    (24*u-w*budget u t)*d ≤ 24*gap ∧ gap ≤ u*d

-- Modern dependency score: 4/4 (M=4, H=0; transitive project theorems/axioms).
private theorem advance {F : Rat → Rat} {T w d t h : Rat} {x y : State}
    (force : Restoring F w) (hw : 0 ≤ w) (hd : 0 ≤ d) (short : 5*w*T*T ≤ 24)
    (ht : 0 ≤ t) (hh : 0 ≤ h) (fit : t+h ≤ T) (prev : Envelope T w d t x y) :
    Envelope T w d (t+h) (step F h x) (step F h y) := by
  let X := x.1 + h*x.2
  let Y := y.1 + h*y.2
  have hr : 0 ≤ t+h := by grind
  have atR := prev (t+h) (by grind) fit
  have nonneg := Rat.mul_le_mul_of_nonneg_right short hr
  have cap := Rat.mul_le_mul_of_nonneg_left (budget_cap ht (show t ≤ t+h by grind) fit) hw
  have start := Rat.mul_nonneg (show 0 ≤ 24*(t+h)-w*budget (t+h) t by grind) hd
  have order : Y ≤ X := by unfold X Y; dsimp only at atR; grind
  have top : X-Y ≤ (t+h)*d := by unfold X Y; dsimp only at atR; grind
  obtain ⟨lo,hi⟩ := force X Y order
  have upper := Rat.le_trans hi (Rat.mul_le_mul_of_nonneg_left top hw)
  intro u hu hT
  have loss := loss_bound (t := t) (h := h) rfl hu hw hd lo upper hh
  have old := prev u (by grind) hT
  dsimp only [step] at old ⊢
  unfold X Y at loss
  grind

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem elapsed_nonneg (hs : List Rat) (pos : ∀ h ∈ hs, 0 ≤ h) : 0 ≤ hs.sum := by
  induction hs with
  | nil => exact Rat.le_refl
  | cons h hs ih =>
    rw [List.sum_cons]
    exact Rat.add_nonneg (pos h (by simp)) (ih (fun s mem => pos s (by simp [mem])))

-- Modern dependency score: 6/6 (M=6, H=0; transitive project theorems/axioms).
private theorem finish {F : Rat → Rat} {T w d : Rat}
    (force : Restoring F w) (hw : 0 ≤ w) (hd : 0 ≤ d) (short : 5*w*T*T ≤ 24)
    (hs : List Rat) (pos : ∀ h ∈ hs, 0 ≤ h) (t : Rat) (ht : 0 ≤ t)
    (fit : t + hs.sum = T) (x y : State) (prev : Envelope T w d t x y) :
    Envelope T w d T (run F hs x) (run F hs y) := by
  induction hs generalizing t x y with
  | nil =>
    simp only [List.sum_nil, Rat.add_zero] at fit
    subst t
    exact prev
  | cons h hs ih =>
    have hh := pos h (by simp)
    have tail : ∀ s ∈ hs, 0 ≤ s := fun s mem => pos s (by simp [mem])
    have rest := elapsed_nonneg hs tail
    rw [List.sum_cons] at fit
    exact ih tail (t+h) (by grind) (by grind) _ _ (advance force hw hd short ht hh (by grind) prev)

/-- Secant response. No division by a launch separation is needed. -/
-- Modern dependency score: 7/7 (M=7, H=0; transitive project theorems/axioms).
theorem displacement {F : Rat → Rat} {w d : Rat}
    (force : Restoring F w) (hw : 0 ≤ w) (hd : 0 ≤ d)
    (hs : List Rat) (pos : ∀ h ∈ hs, 0 ≤ h) (short : 5*w*hs.sum*hs.sum ≤ 24) (q v : Rat) :
    let T := hs.sum
    let Δ := (run F hs (q,v+d)).1 - (run F hs (q,v)).1
    (24-5*w*T*T)*T*d ≤ 24*Δ ∧ Δ ≤ T*d := by
  have e : Envelope hs.sum w d 0 (q,v+d) (q,v) := by
    intro u hu _
    dsimp only [budget]
    rw [ite_eq_left (show (2:Rat)*0 ≤ u by grind)]
    grind
  have r := finish force hw hd short hs pos 0 (by decide) (by grind) _ _ e
    hs.sum Rat.le_refl Rat.le_refl
  have n := elapsed_nonneg hs pos
  have top := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left (budget_cap n Rat.le_refl Rat.le_refl) hw) hd
  dsimp only at r ⊢
  grind

def hooke (w x : Rat) : Rat := -w*x

def response (w : Rat) (hs : List Rat) : Rat := (run (hooke w) hs (0,1)).1

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
private theorem fixed_zero (w : Rat) (hs : List Rat) : run (hooke w) hs (0,0) = (0,0) := by
  induction hs with
  | nil => rfl
  | cons h hs ih => rw [run, show step (hooke w) h (0,0) = (0,0) by simp only [step,hooke,Prod.mk.injEq]; grind, ih]

/-- The polynomial lower bound. Optimality of the uniform coefficient
and the exact real infimum are separate analytic arguments in Navstokgap. -/
-- Modern dependency score: 9/9 (M=9, H=0; transitive project theorems/axioms).
theorem polynomial_bound {w : Rat} (hw : 0 ≤ w) (hs : List Rat) (pos : ∀ h ∈ hs, 0 ≤ h)
    (short : 5*w*hs.sum*hs.sum ≤ 24) :
    (24-5*w*hs.sum*hs.sum)*hs.sum ≤ 24*response w hs ∧ response w hs ≤ hs.sum := by
  have restore : Restoring (hooke w) w := by
    intro x y le
    have := Rat.mul_le_mul_of_nonneg_left le hw
    unfold hooke
    grind
  have r := displacement restore hw (show (0:Rat) ≤ 1 by decide) hs pos short 0 0
  simp only [Rat.zero_add, fixed_zero, Rat.mul_one] at r
  unfold response
  grind

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem two_equal (w h : Rat) : 8*response w [h,h] = (8-w*(h+h)*(h+h))*(h+h) := by
  simp only [response, run, step, hooke]
  grind

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem two_order_difference (w h s : Rat) :
    response w [h,s] - response w [s,h] = w*h*s*(s-h) := by
  simp only [response, run, step, hooke]
  grind

-- Modern dependency score: 1/1 (M=1, H=0; transitive project theorems/axioms).
theorem two_step_zero : response 2 [1,1] = 0 := by
  have := two_equal 2 1
  grind

def pairing (w : Rat) (x y : State) := x.2*y.2 - w*x.1*y.1

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
private theorem run_append (F : Rat → Rat) (l r : List Rat) (z : State) :
    run F (l ++ r) z = run F r (run F l z) := by
  induction l generalizing z with
  | nil => rfl
  | cons h l ih => exact ih _

/-- A drift followed by a kick is self-adjoint for this indefinite pairing. -/
-- Modern dependency score: 1/1 (M=1, H=0; transitive project theorems/axioms).
theorem reverse_pairing (w : Rat) (hs : List Rat) (x y : State) :
    pairing w (run (hooke w) hs x) y = pairing w x (run (hooke w) hs.reverse y) := by
  induction hs generalizing x y with
  | nil => rfl
  | cons h hs ih =>
    rw [run, ih, List.reverse_cons, run_append]
    generalize run (hooke w) hs.reverse y = z
    simp only [run, pairing, step, hooke]
    grind

-- Modern dependency score: 2/2 (M=2, H=0; transitive project theorems/axioms).
theorem reverse_response (w : Rat) (hs : List Rat) :
    (run (hooke w) hs (1,0)).2 = -w * response w hs.reverse := by
  have r := reverse_pairing w hs (1,0) (0,1)
  simp only [pairing] at r
  unfold response
  grind

end NewtonLimitDynamics.Diagnostic.HarmonicResponse
