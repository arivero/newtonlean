import ModernLib.Polygon.ChordCover
import ModernLib.Polygon.ChordFan

/-! Scope and normalization checks for the kinetic-action estimates. -/
namespace NewtonLimitDynamics.Polygon.ChordControls
open NewtonLimitDynamics ChordAction PositionValues CompletionGeometry BinaryTime

-- Masses 2 and 1 moving at +1 and -2. The two grids differ.
private def mass (i : Bool) : Rat := if i then 2 else 1
private def start (i : Bool) : Vec := if i then (1,0) else (-1,0)
private def paths (i : Bool) : List Chord :=
  if i then [⟨1,(1,0),by decide⟩]
  else [⟨1/3,(-2/3,0),by decide +kernel⟩, ⟨2/3,(-4/3,0),by decide +kernel⟩]

example : reduced (mass true) (mass false) * 3^2 ≤
    2 * elapsed (paths true) * kinetic [true,false] mass paths :=
  pair_growth [true,false] mass paths start (by intro i; cases i <;> decide)
    (i := true) (j := false) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (r := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

example : kinetic [true,false] mass paths = 3 ∧
    reduced (mass true) (mass false) * 3^2 =
      2 * elapsed (paths true) * kinetic [true,false] mass paths := by decide +kernel

-- A fast reversal has zero net displacement but positive variation and cost.
private def reversal : List Chord :=
  [⟨1/64,(1/8,0),by decide +kernel⟩, ⟨1/64,(-1/8,0),by decide +kernel⟩]

example : net reversal = (0,0) ∧ variation reversal = (1/4,0) ∧
    cost reversal = 2 ∧ sq (variation reversal) = elapsed reversal * cost reversal := by decide +kernel

-- Three anticlockwise quarter turns. Coarsening reverses orientation.
private def turn : List Chord :=
  [⟨1,(-1,1),by decide⟩, ⟨1,(-1,-1),by decide⟩, ⟨1,(1,-1),by decide⟩]

example : fan (1,0) turn = 3 ∧ coarseFan false (1,0) [turn] = -1 ∧
    coarseFan true (1,0) [turn] = 1 := by decide +kernel

example : 2 * (elapsed turn * 1 - coarseFan true (1,0) [turn]).abs ≤ 3 * cost turn := by
  apply coarse_fan_bound true (ell := 1) (1,0) [turn]
  · simp only [turn, List.flatten_cons, List.flatten_nil, List.append_nil, HasRate]
    decide +kernel
  · intro l hl
    have e : l = turn := by simpa using hl
    subst l
    decide +kernel

-- The constant return chord cannot cover the reversal by its endpoints alone.
private def back : Block := ⟨(0,0),(0,0),reversal,[]⟩

example : back.Inscribed := by unfold Block.Inscribed; decide +kernel
example : back.square.area.toRat = 4 * (1/32) * cost reversal := by decide +kernel

-- Nonzero start gap, zero action. Exercise a coarse cover of a finer
-- matched region on the actual binary-time domain.
private def offset : Block := ⟨(0,0),(1,2),[],[]⟩
private def fixed (p : Vec) : BinaryTime (Fraction.ofInt 1) (by decide) → PositionValue :=
  fun _ => embedPosition (point p)

private theorem located (p : Vec) : Trace p [] (embedPosition (point p)) :=
  closure_contains _ _ ⟨p,rfl,rfl⟩

private theorem fixed_tracks : Tracks (fixed offset.p) (fixed offset.q) 0 (fun _ => offset) :=
  fun _ => ⟨located _,located _⟩

example : (matchedCover (n := 4) (by decide) fixed_tracks).budget.toRat = 16 ∧
    offset.gapSq = 5 ∧ offset.combinedCost = 0 := by decide +kernel

end NewtonLimitDynamics.Polygon.ChordControls
