import ModernLib.Diagnostic.UnitOfAction

/-!
# Kinetic action on a finite rational polygon

Modern reconstruction for research/KeplerMatchedArea.md. The statements
and proofs here are the project's own derivation (OpenAI Codex, 1 January
2027). The finite Cauchy–Schwarz inequality and the reduced mass identity
are standard. No priority or historical attestation is claimed.

The two components of variation count all reversals separately. Their
squares control coordinate covers and fan errors without square roots.
All velocities are chord velocities, with no law for the kicks.
-/

namespace NewtonLimitDynamics.Polygon.ChordAction
open NewtonLimitDynamics.Diagnostic.UnitOfAction

abbrev Vec := Rat × Rat

def add (p q : Vec) : Vec := (p.1 + q.1, p.2 + q.2)
def sub (p q : Vec) : Vec := (p.1 - q.1, p.2 - q.2)
def scale (a : Rat) (p : Vec) : Vec := (a * p.1, a * p.2)
def sq (p : Vec) : Rat := p.1 ^ 2 + p.2 ^ 2

structure Chord where
  dt : Rat
  d : Vec
  positive : 0 < dt

def elapsed (cs : List Chord) : Rat := total Chord.dt cs
def net (cs : List Chord) : Vec :=
  (total (fun c => c.d.1) cs, total (fun c => c.d.2) cs)
def finish (p : Vec) (cs : List Chord) : Vec := add p (net cs)
def variation (cs : List Chord) : Vec :=
  (total (fun c => c.d.1.abs) cs, total (fun c => c.d.2.abs) cs)

/-- Twice the kinetic action per unit mass. -/
def cost (cs : List Chord) : Rat := total (fun c => sq c.d / c.dt) cs

-- Modern dependency score: 1/1 (M=1, H=0; transitive project theorems/axioms).
theorem sq_nonneg (x : Rat) : 0 ≤ x ^ 2 := by
  have := mul_self_nonneg x
  grind

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem abs_sq (x : Rat) : x.abs ^ 2 = x ^ 2 := by
  unfold Rat.abs
  split <;> grind

-- Modern dependency score: 1/1 (M=1, H=0; transitive project theorems/axioms).
theorem sq_le_of_abs_le {x a : Rat} (h : x.abs ≤ a) : x ^ 2 ≤ a ^ 2 := by
  have hp := Rat.abs_nonneg (x := x)
  have := Rat.mul_nonneg (show 0 ≤ a - x.abs by grind) (show 0 ≤ a + x.abs by grind)
  rw [← abs_sq x]
  grind

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem triangle (x y : Rat) : (x+y).abs ≤ x.abs+y.abs := by
  unfold Rat.abs
  split <;> split <;> split <;> grind

-- Modern dependency score: 1/1 (M=1, H=0; transitive project theorems/axioms).
theorem elapsed_nonneg (cs : List Chord) : 0 ≤ elapsed cs :=
  total_nonneg fun c _ => Rat.le_of_lt c.positive

-- Modern dependency score: 3/3 (M=3, H=0; transitive project theorems/axioms).
theorem cost_nonneg (cs : List Chord) : 0 ≤ cost cs := by
  apply total_nonneg
  intro c _
  have := Rat.inv_pos.mpr c.positive
  rw [Rat.div_def]
  exact Rat.mul_nonneg (Rat.add_nonneg (sq_nonneg _) (sq_nonneg _)) (Rat.le_of_lt this)

-- Modern dependency score: 1/1 (M=1, H=0; transitive project theorems/axioms).
theorem variation_nonneg (cs : List Chord) :
    0 ≤ (variation cs).1 ∧ 0 ≤ (variation cs).2 :=
  ⟨total_nonneg fun _ _ => Rat.abs_nonneg, total_nonneg fun _ _ => Rat.abs_nonneg⟩

-- Modern dependency score: 9/9 (M=9, H=0; transitive project theorems/axioms).
private theorem coordinate_bound (f : Chord → Rat) (cs : List Chord) :
    total (fun c => (f c).abs) cs ^ 2 ≤
      elapsed cs * total (fun c => f c ^ 2 / c.dt) cs := by
  apply total_sq_le
  intro c _
  have hp := c.positive
  have hdiv : f c ^ 2 / c.dt * c.dt = f c ^ 2 :=
    Rat.div_mul_cancel (Rat.ne_of_gt hp)
  apply nonnegForm_of_sq_le (Rat.le_of_lt hp)
  · apply Rat.le_of_mul_le_mul_right _ hp
    rw [Rat.zero_mul, hdiv]
    exact sq_nonneg _
  · rw [abs_sq, Rat.mul_comm, hdiv]
    exact Rat.le_refl

/-- On any block, squared coordinate variations sum to at most the elapsed
time times twice the specific kinetic action. This includes the empty block. -/
-- Modern dependency score: 11/11 (M=11, H=0; transitive project theorems/axioms).
theorem chord_variation_sq_le (cs : List Chord) :
    sq (variation cs) ≤ elapsed cs * cost cs := by
  have hx := coordinate_bound (fun c => c.d.1) cs
  have hy := coordinate_bound (fun c => c.d.2) cs
  unfold sq variation cost
  simp only [sq, Rat.div_def, Rat.add_mul, total_add] at *
  grind

-- Modern dependency score: 1/1 (M=1, H=0; transitive project theorems/axioms).
private theorem total_abs_le (f : Chord → Rat) (cs : List Chord) :
    (total f cs).abs ≤ total (fun c => (f c).abs) cs := by
  induction cs with
  | nil => simp [total]
  | cons c cs ih =>
    simp only [total]
    have := triangle (f c) (total f cs)
    grind

-- Modern dependency score: 2/2 (M=2, H=0; transitive project theorems/axioms).
theorem net_bounds (cs : List Chord) :
    (net cs).1.abs ≤ (variation cs).1 ∧ (net cs).2.abs ≤ (variation cs).2 :=
  ⟨total_abs_le (fun c => c.d.1) cs, total_abs_le (fun c => c.d.2) cs⟩

-- Modern dependency score: 16/16 (M=16, H=0; transitive project theorems/axioms).
theorem net_sq_le (cs : List Chord) : sq (net cs) ≤ elapsed cs * cost cs := by
  have ⟨x,y⟩ := net_bounds cs
  have hx := sq_le_of_abs_le x
  have hy := sq_le_of_abs_le y
  apply Rat.le_trans _ (chord_variation_sq_le cs)
  unfold sq
  grind

/-- A cut of a constant-velocity chord, e.g. at a common observation time. -/
def drift (v : Vec) (t : Rat) (ht : 0 < t) : Chord := ⟨t, scale t v, ht⟩

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
private theorem drift_cost (v : Vec) (t : Rat) (ht : 0 < t) :
    sq (drift v t ht).d / t = t * sq v := by
  have h : sq (drift v t ht).d / t * t = sq (drift v t ht).d :=
    Rat.div_mul_cancel (Rat.ne_of_gt ht)
  simp only [drift, scale, sq] at *
  grind

-- Modern dependency score: 1/1 (M=1, H=0; transitive project theorems/axioms).
theorem cut_cost (v : Vec) (a b : Rat) (ha : 0 < a) (hb : 0 < b) (cs : List Chord) :
    cost (drift v (a+b) (by grind) :: cs) =
      cost (drift v a ha :: drift v b hb :: cs) := by
  simp only [cost, total, show ∀ t ht, (drift v t ht).dt = t from fun _ _ => rfl, drift_cost]
  grind

/-! ## Pair separation

Only the two observation times need to match. The bodies may have used
different subdivisions between them. The mass-weighted sum includes the
usual factor one half. -/

variable {ι : Type}

def kinetic (bodies : List ι) (m : ι → Rat) (paths : ι → List Chord) : Rat :=
  total (fun i => m i * cost (paths i)) bodies / 2

-- Modern dependency score: 1/1 (M=1, H=0; transitive project theorems/axioms).
private theorem single_le_total {f : ι → Rat} (hf : ∀ i, 0 ≤ f i)
    {i : ι} {l : List ι} (hi : i ∈ l) : f i ≤ total f l := by
  induction l with
  | nil => simp at hi
  | cons a l ih =>
    rw [total]
    have := hf a
    rcases List.mem_cons.mp hi with rfl | h
    · have h₀ := total_nonneg (l := l) (f := f) fun j _ => hf j
      grind
    · exact Rat.le_trans (ih h) (by grind)

-- Modern dependency score: 2/2 (M=2, H=0; transitive project theorems/axioms).
private theorem pair_le_total {f : ι → Rat} (hf : ∀ i, 0 ≤ f i)
    {i j : ι} {l : List ι} (hne : i ≠ j) (hi : i ∈ l) (hj : j ∈ l) :
    f i + f j ≤ total f l := by
  induction l with
  | nil => simp at hi
  | cons a l ih =>
    rw [total]
    rcases List.mem_cons.mp hi with rfl | hleft
    · have h := single_le_total hf (show j ∈ l by grind)
      grind
    rcases List.mem_cons.mp hj with rfl | hright
    · have h := single_le_total hf hleft
      grind
    have h := ih hleft hright
    have := hf a
    grind

def reduced (a b : Rat) : Rat := a*b / (a+b)

-- Modern dependency score: 2/2 (M=2, H=0; transitive project theorems/axioms).
theorem reduced_bound (x y : Vec) {a b : Rat} (ha : 0 < a) (hb : 0 < b) :
    reduced a b * sq (sub x y) ≤ a * sq x + b * sq y := by
  have hp : 0 < a+b := by grind
  have h : (a+b) * reduced a b = a*b := by
    rw [Rat.mul_comm]
    exact Rat.div_mul_cancel (Rat.ne_of_gt hp)
  apply Rat.le_of_mul_le_mul_left _ hp
  rw [← Rat.mul_assoc, h]
  have hx := sq_nonneg (a*x.1+b*y.1)
  have hy := sq_nonneg (a*x.2+b*y.2)
  simp only [sq, sub]
  grind

/-- Squared change of the separation vector on any finite time block.
In particular this bounds the squared increase of the distance. -/
-- Modern dependency score: 23/23 (M=23, H=0; transitive project theorems/axioms).
theorem pair_separation (bodies : List ι) (m : ι → Rat) (paths : ι → List Chord)
    (p : ι → Vec) (hm : ∀ i, 0 < m i) {i j : ι} (hne : i ≠ j)
    (hi : i ∈ bodies) (hj : j ∈ bodies)
    (clock : elapsed (paths i) = elapsed (paths j)) :
    reduced (m i) (m j) *
        sq (sub (sub (finish (p i) (paths i)) (finish (p j) (paths j))) (sub (p i) (p j)))
      ≤ 2 * elapsed (paths i) * kinetic bodies m paths := by
  have cancel (x y : Vec) (cs ds : List Chord) :
      sub (sub (finish x cs) (finish y ds)) (sub x y) = sub (net cs) (net ds) := by
    simp only [sub, finish, add, Prod.mk.injEq]
    grind
  rw [cancel]
  apply Rat.le_trans (reduced_bound _ _ (hm i) (hm j))
  have left := Rat.mul_le_mul_of_nonneg_left (net_sq_le (paths i)) (Rat.le_of_lt (hm i))
  have right := Rat.mul_le_mul_of_nonneg_left (net_sq_le (paths j)) (Rat.le_of_lt (hm j))
  rw [← clock] at right
  have both := pair_le_total (f := fun k => m k * cost (paths k))
    (fun k => Rat.mul_nonneg (Rat.le_of_lt (hm k)) (cost_nonneg _)) hne hi hj
  have bound := Rat.mul_le_mul_of_nonneg_left both (elapsed_nonneg (paths i))
  unfold kinetic
  grind

/-- A separation starting inside radius r and ending outside radius r+g
must have moved by at least g. Both observations are squared comparisons
with rational thresholds, even when the actual lengths are irrational. -/
-- Modern dependency score: 2/2 (M=2, H=0; transitive project theorems/axioms).
theorem growth_le_change {x y : Vec} {r g : Rat} (hr : 0 ≤ r) (hg : 0 ≤ g)
    (start : sq x ≤ r^2) (stop : (r+g)^2 ≤ sq y) : g^2 ≤ sq (sub y x) := by
  let d := sub y x
  let dot := x.1*d.1 + x.2*d.2
  have expand : sq y = sq x + sq d + 2*dot := by
    simp only [sq, dot, d, sub]
    grind
  have cs : dot^2 ≤ sq x * sq d := by
    have := sq_nonneg (x.1*d.2 - x.2*d.1)
    unfold dot sq
    grind
  apply Classical.byContradiction
  intro h
  have small : sq d < g^2 := by change ¬ g^2 ≤ sq d at h; grind
  have large : r*g < dot := by grind
  have pos := Rat.mul_nonneg hr hg
  have strict := Rat.mul_pos (show 0 < dot-r*g by grind) (show 0 < dot+r*g by grind)
  have a := Rat.mul_le_mul_of_nonneg_right start
    (show 0 ≤ sq d from Rat.add_nonneg (sq_nonneg _) (sq_nonneg _))
  have b := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt small) (sq_nonneg r)
  grind

/-- An observed increase by g forces a kinetic-action cost. -/
-- Modern dependency score: 25/25 (M=25, H=0; transitive project theorems/axioms).
theorem pair_growth (bodies : List ι) (m : ι → Rat) (paths : ι → List Chord)
    (p : ι → Vec) (hm : ∀ i, 0 < m i) {i j : ι} (hne : i ≠ j)
    (hi : i ∈ bodies) (hj : j ∈ bodies)
    (clock : elapsed (paths i) = elapsed (paths j))
    {r g : Rat} (hr : 0 ≤ r) (hg : 0 ≤ g)
    (start : sq (sub (p i) (p j)) ≤ r^2)
    (stop : (r+g)^2 ≤ sq (sub (finish (p i) (paths i)) (finish (p j) (paths j)))) :
    reduced (m i) (m j) * g^2 ≤ 2 * elapsed (paths i) * kinetic bodies m paths := by
  have pos : 0 ≤ reduced (m i) (m j) := by
    rw [reduced, Rat.div_def]
    exact Rat.le_of_lt (Rat.mul_pos (Rat.mul_pos (hm i) (hm j))
      (Rat.inv_pos.mpr (by have a := hm i; have b := hm j; grind)))
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (growth_le_change hr hg start stop) pos)
    (pair_separation bodies m paths p hm hne hi hj clock)

end NewtonLimitDynamics.Polygon.ChordAction
