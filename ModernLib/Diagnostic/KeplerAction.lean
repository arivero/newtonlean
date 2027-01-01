import ModernLib.Diagnostic.KeplerEscape
import ModernLib.Polygon.ChordAction

/-!
# Kinetic cost after the two radial exits

Modern project derivation (OpenAI Codex, 1 January 2027). See
research/KeplerEscape.md, §§2–3. Starting from the two rational boxes,
use the existing scaled recurrence. For a positive scale s the physical
step is s³ and the position scale is s². No incoming real comparison or
continuation of an ordinary Kepler orbit through collision is assumed.
-/

namespace NewtonLimitDynamics.Diagnostic.KeplerEscape
open NewtonLimitDynamics.Polygon.ChordAction
open NewtonLimitDynamics.Diagnostic.UnitOfAction

-- Modern dependency score: 2/2 (M=2, H=0; transitive project theorems/axioms).
private theorem next_displacement {p : Pair} {n : Nat} {w : Rat} {neg : Bool}
    (hw : 0 < w) (h : Escaping p n w neg) :
    w^2 ≤ ((path p (n+1)).x - (path p n).x)^2 := by
  obtain ⟨_,out⟩ := h
  have large (d : Rat) (hd : w < d) : w^2 ≤ d^2 := by
    have := Rat.mul_pos (show 0 < d-w by grind) (show 0 < d+w by grind)
    grind
  cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte] at out
  · have stepBound := large _ (out_next hw out).1
    simp only [path, step, kick, out.1, ↓reduceIte]
    grind
  · have stepBound := large _ (out_next hw out).1
    have hp : ¬ 0 < (path p n).x := by have := out.1; grind
    rw [show -(path p n).x * -(path p n).x = (path p n).x * (path p n).x by grind] at stepBound
    simp only [path, step, kick, hp, ↓reduceIte]
    grind

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
private theorem cube_positive {s : Rat} (hs : 0 < s) : 0 < s^3 := by
  have := Rat.mul_pos (Rat.mul_pos hs hs) hs
  grind

/-- The actual next k displacements, starting at exit index n. -/
def outgoing (p : Pair) (s : Rat) (hs : 0 < s) (n : Nat) : Nat → List Chord
  | 0 => []
  | k+1 =>
    ⟨s^3, (s^2 * ((path p (n+1)).x - (path p n).x), 0), cube_positive hs⟩ ::
      outgoing p s hs (n+1) k

-- Modern dependency score: 1/1 (M=1, H=0; transitive project theorems/axioms).
private theorem rescaled_cost {s : Rat} (hs : 0 < s) (d : Rat) :
    sq (s^2*d,0) / s^3 = s * d^2 := by
  have eq : sq (s^2*d,0) / s^3 * s^3 = sq (s^2*d,0) :=
    Rat.div_mul_cancel (Rat.ne_of_gt (cube_positive hs))
  unfold sq at *
  grind

/-- A fixed positive time after exit costs at least a constant times 1/s²
in twice the physical kinetic action per unit mass. -/
-- Modern dependency score: 6/6 (M=6, H=0; transitive project theorems/axioms).
theorem outgoing_cost {p : Pair} {n : Nat} {w : Rat} {neg : Bool}
    (hw : 0 < w) (h : Escaping p n w neg) (s : Rat) (hs : 0 < s) (k : Nat) :
    elapsed (outgoing p s hs n k) = (k : Rat)*s^3 ∧
    (k : Rat)*s^3*w^2 ≤ s^2 * cost (outgoing p s hs n k) := by
  induction k generalizing n with
  | zero => simp [outgoing, elapsed, cost, total]
  | succ k ih =>
    obtain ⟨time,prev⟩ := ih (outward hw h)
    have thisStep := Rat.mul_le_mul_of_nonneg_left (next_displacement hw h)
      (Rat.le_of_lt (cube_positive hs))
    simp only [outgoing, elapsed, cost, total, rescaled_cost hs,
      Rat.natCast_add, Rat.natCast_ofNat] at *
    grind

-- Modern dependency score: 14/14 (M=14, H=0; transitive project theorems/axioms).
theorem even_cost {p : Pair} (h : Between evenLow p evenHigh) (s : Rat) (hs : 0 < s) (k : Nat) :
    16 * elapsed (outgoing p s hs 21 k) ≤ s^2 * cost (outgoing p s hs 21 k) := by
  obtain ⟨time,bound⟩ := outgoing_cost (by decide) (even_escape h 0) s hs k
  change elapsed (outgoing p s hs 21 k) = _ at time
  change _ ≤ s^2 * cost (outgoing p s hs 21 k) at bound
  grind

-- Modern dependency score: 14/14 (M=14, H=0; transitive project theorems/axioms).
theorem odd_cost {p : Pair} (h : Between oddLow p oddHigh) (s : Rat) (hs : 0 < s) (k : Nat) :
    elapsed (outgoing p s hs 22 k) ≤ s^2 * cost (outgoing p s hs 22 k) := by
  obtain ⟨time,bound⟩ := outgoing_cost (by decide) (odd_escape h 0) s hs k
  change elapsed (outgoing p s hs 22 k) = _ at time
  change _ ≤ s^2 * cost (outgoing p s hs 22 k) at bound
  grind

end NewtonLimitDynamics.Diagnostic.KeplerEscape
