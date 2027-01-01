import ModernLib.Polygon.ChordAction
import BarrowLib.Polygon.CentralSchedule

/-!
# Replacing consecutive chords by a single chord

Project derivation (OpenAI Codex, 1 January 2027), using the variation
estimate of ChordAction. Fans here are doubled. The signed local estimate
requires no force hypothesis. For the unsigned comparison we use the
common areal rate of the fine triangles, as in CentralSchedule.det_cell_area
and CentralSchedule.cell_momentum. No bound on an acceleration is needed.
This modern comparison does not assert that a given curve is the limit.
-/

namespace NewtonLimitDynamics.Polygon.ChordAction
open NewtonLimitDynamics.Diagnostic.UnitOfAction

def det (x y : Vec) : Rat := x.1*y.2 - x.2*y.1

def fan (p : Vec) : List Chord → Rat
  | [] => 0
  | c :: cs => det p (add p c.d) + fan (add p c.d) cs

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
private theorem abs_mul (a b : Rat) : (a*b).abs = a.abs*b.abs := by
  rcases Rat.le_total (a := 0) (b := a) with ha | ha <;>
    rcases Rat.le_total (a := 0) (b := b) with hb | hb
  · rw [Rat.abs_of_nonneg (Rat.mul_nonneg ha hb), Rat.abs_of_nonneg ha, Rat.abs_of_nonneg hb]
  · have := Rat.mul_le_mul_of_nonneg_left hb ha
    rw [Rat.abs_of_nonneg ha, Rat.abs_of_nonpos hb, Rat.abs_of_nonpos (by grind)]
    grind
  · have := Rat.mul_le_mul_of_nonneg_right ha hb
    rw [Rat.abs_of_nonpos ha, Rat.abs_of_nonneg hb, Rat.abs_of_nonpos (by grind)]
    grind
  · have := Rat.mul_nonneg (show 0 ≤ -a by grind) (show 0 ≤ -b by grind)
    rw [Rat.abs_of_nonpos ha, Rat.abs_of_nonpos hb, Rat.abs_of_nonneg (by grind)]
    grind

-- Modern dependency score: 4/4 (M=4, H=0; transitive project theorems/axioms).
private theorem det_net (d : Vec) (cs : List Chord) :
    (det d (net cs)).abs ≤ d.1.abs * (variation cs).2 + d.2.abs * (variation cs).1 := by
  have ⟨x,y⟩ := net_bounds cs
  have hx := Rat.mul_le_mul_of_nonneg_left x (Rat.abs_nonneg (x := d.2))
  have hy := Rat.mul_le_mul_of_nonneg_left y (Rat.abs_nonneg (x := d.1))
  have h := triangle (d.1*(net cs).2) (-(d.2*(net cs).1))
  rw [Rat.abs_neg, abs_mul, abs_mul, ← Rat.sub_eq_add_neg] at h
  unfold det
  grind

/-- Deleting the first internal vertex leaves the tail discrepancy plus
the oriented triangle formed by the first chord and the tail displacement. -/
-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem fan_step (p : Vec) (c : Chord) (cs : List Chord) :
    fan p (c :: cs) - det p (finish p (c :: cs)) =
      (fan (add p c.d) cs - det (add p c.d) (finish (add p c.d) cs)) + det c.d (net cs) := by
  simp only [fan, det, finish, net, total, add]
  grind

-- Modern dependency score: 6/6 (M=6, H=0; transitive project theorems/axioms).
theorem fan_variation (p : Vec) (cs : List Chord) :
    (fan p cs - det p (finish p cs)).abs ≤ (variation cs).1 * (variation cs).2 := by
  induction cs generalizing p with
  | nil => simp [fan, det, finish, net, variation, total, add]; grind
  | cons c cs ih =>
    rw [fan_step]
    apply Rat.le_trans (triangle _ _)
    have h := ih (add p c.d)
    have e := det_net c.d cs
    have pos := Rat.mul_nonneg (Rat.abs_nonneg (x := c.d.1)) (Rat.abs_nonneg (x := c.d.2))
    simp only [variation, total] at *
    grind

-- Modern dependency score: 19/19 (M=19, H=0; transitive project theorems/axioms).
theorem fan_block_bound (p : Vec) (cs : List Chord) :
    2 * (fan p cs - det p (finish p cs)).abs ≤ elapsed cs * cost cs := by
  have e := fan_variation p cs
  have h := sq_nonneg ((variation cs).1 - (variation cs).2)
  apply Rat.le_trans _ (chord_variation_sq_le cs)
  unfold sq
  grind

/-- The area premise is local, one equality for each fine chord.
Neither the orientation nor the rate of a coarse triangle is assumed. -/
def HasRate (ell : Rat) (p : Vec) : List Chord → Prop
  | [] => True
  | c :: cs => det p (add p c.d) = c.dt * ell ∧ HasRate ell (add p c.d) cs

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem rate_fan {ell : Rat} {p : Vec} {cs : List Chord} (h : HasRate ell p cs) :
    fan p cs = elapsed cs * ell := by
  induction cs generalizing p with
  | nil => simp [fan, elapsed, total]
  | cons c cs ih =>
    rw [HasRate] at h
    rw [fan, h.1, ih h.2]
    simp only [elapsed, total, Rat.add_mul]

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
private theorem rate_append {ell : Rat} {p : Vec} (cs ds : List Chord)
    (h : HasRate ell p (cs ++ ds)) :
    HasRate ell p cs ∧ HasRate ell (finish p cs) ds := by
  induction cs generalizing p with
  | nil =>
    have e : finish p [] = p := by simp [finish, add, net, total, Rat.add_zero]
    rw [e]
    exact ⟨trivial, h⟩
  | cons c cs ih =>
    rw [List.cons_append, HasRate] at h
    have ⟨a,b⟩ := ih h.2
    have e : finish p (c :: cs) = finish (add p c.d) cs := by
      simp only [finish, add, net, total, Rat.add_assoc]
    rw [HasRate, e]
    exact ⟨⟨h.1,a⟩,b⟩

def reading (unsigned : Bool) (x : Rat) : Rat := if unsigned then x.abs else x

-- Modern dependency score: 23/23 (M=23, H=0; transitive project theorems/axioms).
theorem rate_block_bound (unsigned : Bool) {ell : Rat} {p : Vec} {cs : List Chord}
    (h : HasRate ell p cs) :
    2 * (elapsed cs * reading unsigned ell - reading unsigned (det p (finish p cs))).abs
      ≤ elapsed cs * cost cs := by
  have e := fan_block_bound p cs
  rw [rate_fan h] at e
  cases unsigned with
  | false => exact e
  | true =>
    have dist (x y : Rat) : (x.abs - y.abs).abs ≤ (x-y).abs := by
      unfold Rat.abs
      split <;> grind
    have d := dist (elapsed cs * ell) (det p (finish p cs))
    rw [abs_mul, Rat.abs_of_nonneg (elapsed_nonneg cs)] at d
    simp only [reading, ↓reduceIte]
    grind

/-- Coarsen a single polygon at arbitrary block boundaries. -/
def coarseFan (unsigned : Bool) (p : Vec) : List (List Chord) → Rat
  | [] => 0
  | cs :: rest =>
    reading unsigned (det p (finish p cs)) + coarseFan unsigned (finish p cs) rest

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
private theorem total_append {α : Type} (f : α → Rat) (l r : List α) :
    total f (l ++ r) = total f l + total f r := by
  induction l with
  | nil => simp [total, Rat.zero_add]
  | cons x l ih => simp only [List.cons_append, total, ih, Rat.add_assoc]

/-- The same error budget controls the sum of signed triangles and the
sum of their absolute areas. A block can contain arbitrarily many chords. -/
-- Modern dependency score: 27/27 (M=27, H=0; transitive project theorems/axioms).
theorem coarse_fan_bound (unsigned : Bool) {ell mesh : Rat} (p : Vec)
    (blocks : List (List Chord)) (rate : HasRate ell p blocks.flatten)
    (small : ∀ cs ∈ blocks, elapsed cs ≤ mesh) :
    2 * (elapsed blocks.flatten * reading unsigned ell - coarseFan unsigned p blocks).abs
      ≤ mesh * cost blocks.flatten := by
  induction blocks generalizing p with
  | nil => simp [elapsed, total, cost, coarseFan]; grind
  | cons cs rest ih =>
    rw [List.flatten_cons] at rate ⊢
    obtain ⟨h₁,h₂⟩ := rate_append cs rest.flatten rate
    have a := rate_block_bound unsigned h₁
    have b := ih (finish p cs) h₂ (fun xs hx => small xs (List.mem_cons_of_mem _ hx))
    have h := Rat.mul_le_mul_of_nonneg_right (small cs (by simp)) (cost_nonneg cs)
    have t := triangle (elapsed cs * reading unsigned ell - reading unsigned (det p (finish p cs)))
      (elapsed rest.flatten * reading unsigned ell - coarseFan unsigned (finish p cs) rest)
    rw [coarseFan]
    simp only [elapsed, cost, total_append] at *
    grind

/-! ## The actual drift–kick schedule -/

open NewtonLimitDynamics TimeSubdivision

abbrev StepTime := {t : Fraction // 0 < t.num}
def coordinates (p : Point) : Vec := (p.1.toRat, p.2.toRat)

def scheduleChords (a : CentralSchedule.Field) (s : Point × Point) :
    List StepTime → List Chord
  | [] => []
  | t :: ts =>
    ⟨t.val.toRat, coordinates (pointScale t.val s.2), (Fraction.positive_iff_toRat _).mp t.property⟩
      :: scheduleChords a (CentralSchedule.cell a t.val s) ts

-- Modern dependency score: 0/1 (M=0, H=1; transitive project theorems/axioms).
private theorem arrival (a : CentralSchedule.Field) (s : Point × Point) (t : Fraction) :
    add (coordinates s.1) (coordinates (pointScale t s.2)) =
      coordinates (CentralSchedule.cell a t s).1 := by
  simp only [add, coordinates, CentralSchedule.cell, pointAdd, Fraction.toRat_add]

-- Modern dependency score: 0/3 (M=0, H=3; transitive project theorems/axioms).
private theorem coordinates_det (p q : Point) :
    det (coordinates p) (coordinates q) = (TimeSubdivision.det p q).toRat := by
  change _ = (Fraction.add (Fraction.mul p.1 q.2)
    (HarmonicStability.negF (Fraction.mul p.2 q.1))).toRat
  simp only [det, coordinates, Fraction.toRat_add, Fraction.toRat_mul, Fraction.toRat_negF,
    Rat.sub_eq_add_neg]

-- Modern dependency score: 1/4 (M=1, H=3; transitive project theorems/axioms).
theorem schedule_finish (a : CentralSchedule.Field) (s : Point × Point) (ts : List StepTime) :
    finish (coordinates s.1) (scheduleChords a s ts) =
      coordinates (CentralSchedule.schedule a (ts.map Subtype.val) s).1 := by
  induction ts generalizing s with
  | nil => simp [scheduleChords, finish, net, add, total, Rat.add_zero, CentralSchedule.schedule]
  | cons t ts ih =>
    rw [List.map_cons, CentralSchedule.schedule, ← ih, ← arrival, scheduleChords]
    simp only [finish, add, net, total, Rat.add_assoc]

-- Modern dependency score: 2/23 (M=2, H=21; transitive project theorems/axioms).
theorem schedule_rate (a : CentralSchedule.Field) (hc : CentralSchedule.central a)
    (s : Point × Point) (ts : List StepTime) :
    HasRate (CentralSchedule.momentum s).toRat (coordinates s.1) (scheduleChords a s ts) := by
  induction ts generalizing s with
  | nil => exact True.intro
  | cons t ts ih =>
    rw [scheduleChords, HasRate]
    dsimp only
    rw [arrival, coordinates_det]
    constructor
    · rw [← Fraction.toRat_mul]
      exact (Fraction.equiv_iff_toRat _ _).mp (CentralSchedule.det_cell_area s.1 s.2 t.val)
    · rw [← (Fraction.equiv_iff_toRat _ _).mp (CentralSchedule.cell_momentum a hc t.val s)]
      exact ih _

-- Modern dependency score: 31/52 (M=31, H=21; transitive project theorems/axioms).
theorem schedule_coarse_bound (a : CentralSchedule.Field) (hc : CentralSchedule.central a)
    (s : Point × Point) (ts : List StepTime) (unsigned : Bool) (mesh : Rat)
    (blocks : List (List Chord)) (grouping : blocks.flatten = scheduleChords a s ts)
    (small : ∀ cs ∈ blocks, elapsed cs ≤ mesh) :
    2 * (elapsed (scheduleChords a s ts) * reading unsigned (CentralSchedule.momentum s).toRat -
      coarseFan unsigned (coordinates s.1) blocks).abs ≤ mesh * cost (scheduleChords a s ts) := by
  rw [← grouping]
  apply coarse_fan_bound unsigned _ _ _ small
  rw [grouping]
  exact schedule_rate a hc s ts

end NewtonLimitDynamics.Polygon.ChordAction
