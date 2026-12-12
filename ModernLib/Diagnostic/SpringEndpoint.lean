import ModernLib.Diagnostic.HarmonicResponse
import ModernLib.Diagnostic.ReciprocalBoost

/-!
# Comparing action constants at the last vertex of a spring polygon

Modern diagnostic, original English statements and rational proofs by
6.1 Sol Max (12 December 2026). See Navstokgap, "Composition and action
normalization", section "A spring tested only at the last vertex".
Here K acts on momenta to give velocities, so K is the *inverse* kinetic
matrix. Its two off-diagonal entries agree. The endpoint coefficient is
the alternating form of the two actual momentum rows, using the initial
brackets [q_i,p_j]/i = a_i δ_ij. This checks finite coefficients only.
Interpreting them as operator commutators requires an invariant domain.
No trajectory limit, source attribution to Newton or choice of a
nonzero action is part of the proof.
-/

namespace NewtonLimitDynamics.Diagnostic.SpringEndpoint

open HarmonicResponse
open ReciprocalBoost (Kinetic)

structure Point where
  qA : Rat
  qB : Rat
  pA : Rat
  pB : Rat

def driftKick (K : Kinetic) (k h : Rat) (z : Point) : Point :=
  let x := z.qA + h*K.pA z.pA z.pB
  let y := z.qB + h*K.pB z.pA z.pB
  let j := h*k*(x-y)
  ⟨x, y, z.pA-j, z.pB+j⟩

def evolve (K : Kinetic) (k : Rat) : List Rat → Point → Point
  | [], z => z
  | h :: hs, z => evolve K k hs (driftKick K k h z)

def mechanical (mA mB : Rat) (z : ReciprocalPhase.State) : Point :=
  ⟨z.qA, z.qB, mA*z.vA, mB*z.vB⟩

/-- On diagonal inverse mass this is exactly the existing Arg009 schedule. -/
-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem mechanical_schedule {mA mB : Rat} (hA : 0 < mA) (hB : 0 < mB)
    (k : Rat) (hs : List Rat) (z : ReciprocalPhase.State) :
    mechanical mA mB (ReciprocalPhase.schedule mA mB 0 k hs z) =
      evolve ⟨mA⁻¹,0,mB⁻¹⟩ k hs (mechanical mA mB z) := by
  induction hs generalizing z with
  | nil => rfl
  | cons h hs ih =>
    rw [ReciprocalPhase.schedule, ih, evolve]
    have ca := Rat.mul_inv_cancel mA (by grind)
    have cb := Rat.mul_inv_cancel mB (by grind)
    congr 1
    simp only [mechanical, ReciprocalPhase.cell, ReciprocalPhase.slope, driftKick,
      Kinetic.pA, Kinetic.pB, Point.mk.injEq, Rat.div_def]
    grind

def inverseMass (K : Kinetic) : Rat := K.aa - 2*K.ab + K.bb

def relative (K : Kinetic) (z : Point) : State :=
  (z.qA-z.qB, K.pA z.pA z.pB - K.pB z.pA z.pB)

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
private theorem relative_cell (K : Kinetic) (k h : Rat) (z : Point) :
    relative K (driftKick K k h z) =
      step (hooke (k*inverseMass K)) h (relative K z) := by
  simp only [relative, driftKick, step, hooke, inverseMass, Kinetic.pA, Kinetic.pB, Prod.mk.injEq]
  grind

/-- The relative oscillator and the two conserved linear combinations. -/
-- Modern dependency score: 1/1 (M=1, H=0; transitive project theorems/axioms).
theorem trajectory (K : Kinetic) (k : Rat) (hs : List Rat) (z : Point) :
    let y := evolve K k hs z
    relative K y = run (hooke (k*inverseMass K)) hs (relative K z) ∧
    y.pA + y.pB = z.pA + z.pB ∧
    (relative K y).2 - (relative K z).2 = inverseMass K * (y.pA-z.pA) := by
  induction hs generalizing z with
  | nil => simp only [evolve, run]; grind
  | cons h hs ih =>
    have r := ih (driftKick K k h z)
    dsimp only at r
    simp only [evolve, run]
    refine ⟨by rw [r.1, relative_cell], ?_, ?_⟩
    · rw [r.2.1]
      simp only [driftKick]
      grind
    · have e : (relative K (driftKick K k h z)).2 - (relative K z).2 =
          inverseMass K * ((driftKick K k h z).pA - z.pA) := by
        simp only [relative, driftKick, Kinetic.pA, Kinetic.pB, inverseMass]
        grind
      have := r.2.2
      grind

/-- Coordinates of a linear observable, dual to (qA,qB,pA,pB). -/
def eval (f z : Point) : Rat := f.qA*z.qA + f.qB*z.qB + f.pA*z.pA + f.pB*z.pB

def bracket (aA aB : Rat) (f g : Point) : Rat :=
  aA*(f.qA*g.pA - f.pA*g.qA) + aB*(f.qB*g.pB - f.pB*g.qB)

def rowA (K : Kinetic) (k : Rat) (hs : List Rat) : Point :=
  let y := run (hooke (k*inverseMass K)) hs.reverse (0,1)
  let d := (y.2-1)/inverseMass K
  ⟨-k*y.1, k*y.1, 1 + d*(K.aa-K.ab), d*(K.ab-K.bb)⟩

def rowB (K : Kinetic) (k : Rat) (hs : List Rat) : Point :=
  let f := rowA K k hs
  ⟨-f.qA, -f.qB, 1-f.pA, 1-f.pB⟩

-- Modern dependency score: 4/4 (M=4, H=0; transitive project theorems/axioms).
private theorem impulse {K : Kinetic} (nonzero : inverseMass K ≠ 0)
    (k : Rat) (hs : List Rat) (z : Point) :
    (evolve K k hs z).pA = eval (rowA K k hs) z := by
  let w := k*inverseMass K
  have p := reverse_pairing w hs (relative K z) (0,1)
  have ⟨r,_,e⟩ := trajectory K k hs z
  unfold w at p
  rw [← r] at p
  simp only [pairing] at p
  have c := Rat.mul_inv_cancel _ nonzero
  have eq : inverseMass K * ((evolve K k hs z).pA - eval (rowA K k hs) z) = 0 := by
    simp only [rowA, eval, relative, Kinetic.pA, Kinetic.pB, Rat.div_def] at e p ⊢
    grind
  have := (Rat.mul_eq_zero.mp eq).resolve_left nonzero
  grind

/-- Both rows act on arbitrary input data, including nonzero launch momenta. -/
-- Modern dependency score: 5/5 (M=5, H=0; transitive project theorems/axioms).
theorem endpoint_rows {K : Kinetic} (nonzero : inverseMass K ≠ 0)
    (k : Rat) (hs : List Rat) (z : Point) :
    (evolve K k hs z).pA = eval (rowA K k hs) z ∧
    (evolve K k hs z).pB = eval (rowB K k hs) z := by
  have first := impulse nonzero k hs z
  have total := (trajectory K k hs z).2.1
  refine ⟨first, ?_⟩
  simp only [rowB, eval] at first ⊢
  grind

def defect (K : Kinetic) (k aA aB : Rat) (hs : List Rat) : Rat :=
  bracket aA aB (rowA K k hs) (rowB K k hs)

/-- Coefficient of iI in the commutator of the two final momenta. -/
-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem endpoint_bracket (K : Kinetic) (k aA aB : Rat) (hs : List Rat) :
    defect K k aA aB hs =
      k * (aB-aA) * response (k*inverseMass K) hs.reverse := by
  simp only [defect, bracket, rowB, rowA, response]
  grind

/-- A terminal test with finite tolerance, independent of the number of cells. -/
-- Modern dependency score: 11/11 (M=11, H=0; transitive project theorems/axioms).
theorem endpoint_bound {K : Kinetic} {k : Rat} (mass : 0 < inverseMass K)
    (spring : 0 < k) (aA aB : Rat) (hs : List Rat) (pos : ∀ h ∈ hs, 0 ≤ h)
    (short : 5*(k*inverseMass K)*hs.sum*hs.sum ≤ 24) :
    k * ((24-5*(k*inverseMass K)*hs.sum*hs.sum)*hs.sum) * (aB-aA).abs ≤
      24*(defect K k aA aB hs).abs := by
  let R := response (k*inverseMass K) hs.reverse
  have bound := polynomial_bound (Rat.le_of_lt (Rat.mul_pos spring mass)) hs.reverse
    (fun h mem => pos h (List.mem_reverse.mp mem)) (by rw [List.sum_reverse]; exact short)
  rw [List.sum_reverse] at bound
  have time := elapsed_nonneg hs pos
  have low := Rat.mul_nonneg (show 0 ≤ 24-5*(k*inverseMass K)*hs.sum*hs.sum by grind) time
  have hr : 0 ≤ R := by unfold R; grind
  have e : defect K k aA aB hs = k * (aB-aA) * R := endpoint_bracket K k aA aB hs
  have hb := Rat.mul_le_mul_of_nonneg_left bound.1 (Rat.le_of_lt spring)
  have scaled := Rat.mul_le_mul_of_nonneg_right hb (Rat.abs_nonneg (x := aB-aA))
  change k * _ * _ ≤ k * (24*R) * _ at scaled
  have weight := Rat.mul_nonneg (Rat.le_of_lt spring) hr
  by_cases order : 0 ≤ aB-aA
  · have sign := Rat.mul_nonneg weight order
    rw [Rat.abs_of_nonneg order, Rat.abs_of_nonneg (show 0 ≤ defect K k aA aB hs by grind)]
    rw [Rat.abs_of_nonneg order] at scaled
    grind
  · have sign := Rat.mul_nonneg weight (show 0 ≤ -(aB-aA) by grind)
    rw [Rat.abs_of_nonpos (show aB-aA ≤ 0 by grind),
        Rat.abs_of_nonpos (show defect K k aA aB hs ≤ 0 by grind)]
    rw [Rat.abs_of_nonpos (show aB-aA ≤ 0 by grind)] at scaled
    grind

/-- A tested edge may have its own grid, masses and coupling. -/
structure Test where
  K : Kinetic
  k : Rat
  steps : List Rat
  mass : 0 < inverseMass K
  spring : 0 < k
  nonneg : ∀ h ∈ steps, 0 ≤ h
  forward : 0 < steps.sum
  short : 5*(k*inverseMass K)*steps.sum*steps.sum < 24

def Test.margin (t : Test) : Rat :=
  t.k * ((24-5*(t.k*inverseMass t.K)*t.steps.sum*t.steps.sum)*t.steps.sum)

def Test.loss (t : Test) (a b : Rat) : Rat :=
  24*(defect t.K t.k a b t.steps).abs

-- Modern dependency score: 12/12 (M=12, H=0; transitive project theorems/axioms).
theorem Test.estimate (t : Test) (a b : Rat) {e : Rat}
    (pass : t.loss a b ≤ t.margin*e) : (b-a).abs ≤ e := by
  have positive : 0 < t.margin :=
    Rat.mul_pos t.spring (Rat.mul_pos (by have := t.short; grind) t.forward)
  have bound : t.margin*(b-a).abs ≤ t.loss a b :=
    endpoint_bound t.mass t.spring a b t.steps t.nonneg (Rat.le_of_lt t.short)
  apply Classical.byContradiction
  intro bad
  have := Rat.mul_lt_mul_of_pos_left (show e < (b-a).abs by grind) positive
  grind

/-- Only the final momentum bracket is tested. -/
-- Modern dependency score: 13/13 (M=13, H=0; transitive project theorems/axioms).
theorem Test.compatible (t : Test) (a b : Rat) :
    defect t.K t.k a b t.steps = 0 ↔ a = b := by
  constructor
  · intro eq
    have h := t.estimate a b (e := 0) (by unfold Test.loss; rw [eq, Rat.abs_zero]; grind)
    have h0 := Rat.abs_nonneg (x := b-a)
    have := Rat.abs_eq_zero_iff.mp (show (b-a).abs = 0 by grind)
    grind
  · intro eq
    rw [endpoint_bracket, eq]
    grind

/-- The window matters even with diagonal unit masses and positive coupling. -/
-- Modern dependency score: 3/3 (M=3, H=0; transitive project theorems/axioms).
theorem blind_endpoint (a b : Rat) : defect ⟨1,0,1⟩ 1 a b [1,1] = 0 := by
  rw [endpoint_bracket]
  have w : 1*inverseMass ⟨1,0,1⟩ = 2 := by unfold inverseMass; grind
  rw [w, show [1,1].reverse = ([1,1] : List Rat) by rfl, two_step_zero]
  grind

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
private theorem grid_time (p : List ReciprocalBoost.Segment) :
    (p.map ReciprocalBoost.Segment.dt).sum = ReciprocalBoost.integral (fun _ _ => 1) p := by
  induction p with
  | nil => rfl
  | cons h hs ih =>
    rw [List.map_cons, List.sum_cons, ih, ReciprocalBoost.integral, Rat.mul_one]

/-- Independently sampled grids supply breakpoints only. Recompute the mechanics
on the common refinement. No equality to a coarse trajectory is claimed. -/
-- Modern dependency score: 18/18 (M=18, H=0; transitive project theorems/axioms).
theorem independent_grids {K : Kinetic} {k : Rat} (mass : 0 < inverseMass K)
    (spring : 0 < k) (p q : List GalileanSliceAction.Cell)
    (same : GalileanSliceAction.duration p = GalileanSliceAction.duration q)
    (time : 0 < GalileanSliceAction.duration p)
    (short : 5*(k*inverseMass K)*GalileanSliceAction.duration p*GalileanSliceAction.duration p < 24) :
    ∃ joint, ReciprocalBoost.Synchronizes p q joint ∧
      ∀ a b, defect K k a b (joint.map ReciprocalBoost.Segment.dt) = 0 ↔ a = b := by
  obtain ⟨joint, sync⟩ := ReciprocalBoost.synchronize p q same
  have elapsed := (grid_time joint).trans (ReciprocalBoost.synchronized_totals sync 1 1).1
  have pos : ∀ h ∈ joint.map ReciprocalBoost.Segment.dt, 0 ≤ h := by
    intro h mem
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp mem
    exact Rat.le_of_lt s.positive
  let t : Test := ⟨K,k,_,mass,spring,pos,by rw [elapsed]; exact time, by rw [elapsed]; exact short⟩
  exact ⟨joint, sync, t.compatible⟩

/-- A path of separately tested springs, with an additive tolerance in action units. -/
inductive Path {V : Type} (a : V → Rat) : V → V → Rat → Prop
  | start (x : V) : Path a x x 0
  | extend {x y z : V} {d e : Rat} (prev : Path a x y d) (t : Test)
      (pass : t.loss (a y) (a z) ≤ t.margin*e) : Path a x z (d+e)

-- Modern dependency score: 13/13 (M=13, H=0; transitive project theorems/axioms).
theorem path_estimate {V : Type} {a : V → Rat} {x y : V} {d : Rat}
    (chain : Path a x y d) : (a y-a x).abs ≤ d := by
  induction chain with
  | start => unfold Rat.abs; split <;> grind
  | @extend y z d e _ t pass ih =>
    have step := t.estimate (a y) (a z) pass
    unfold Rat.abs at step ih ⊢
    split at step <;> split at ih <;> split <;> grind

/-- Exact edge tests on a connected network leave one arbitrary constant. -/
-- Modern dependency score: 14/14 (M=14, H=0; transitive project theorems/axioms).
theorem connected {V : Type} (a : V → Rat) (root : V) (reach : ∀ x, Path a root x 0) :
    ∀ x, a x = a root := by
  intro x
  have h := path_estimate (reach x)
  have h0 := Rat.abs_nonneg (x := a x-a root)
  have := Rat.abs_eq_zero_iff.mp (show (a x-a root).abs = 0 by grind)
  grind

end NewtonLimitDynamics.Diagnostic.SpringEndpoint
