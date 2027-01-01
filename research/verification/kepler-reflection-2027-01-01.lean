import ModernLib.Diagnostic.KeplerParabola
import ModernLib.Diagnostic.KeplerReturn

/-! Scope tests for the modern reading of the descent construction. -/
namespace NewtonLimitDynamics.Diagnostic.Kepler.Controls
open Polygon.ChordAction Parabola

-- A common two-cell partition. The two doubled signed fans differ,
-- and the two normalized time readings have the same error.
example :
    let ds : List Rat := [1/2,1/2]
    fanSum (pos (1/2)) 0 ds = 1/2 ∧ fanSum (arc 0 2) 0 ds = 1 ∧
      clock (1/2) 1 - fanSum (pos (1/2)) 0 ds / (1/2) = 1/6 ∧
      clock 0 1 - fanSum (arc 0 2) 0 ds / 2 = 1/6 := by decide +kernel

-- One positive elapsed time bracketed on the regular parabola and
-- represented exactly by the limiting cubic. Test both time signs.
example : Bracket (1/2) (2/3) 2 (1/20) (3/4) :=
  ⟨by decide +kernel, by decide +kernel, 4/5, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

example : clock 0 (-1) = -2/3 ∧ clock 0 1 = 2/3 ∧
    pos 0 (-1) = (-1,0) ∧ pos 0 1 = (-1,0) := by decide +kernel

-- At the vertex of a regular parabola the ray is the opposite of the
-- limiting radial ray. Only the lifted invariant is read at the collision.
example :
    ((lift (1/2) 0).state (by decide +kernel)).ray = (1,0) ∧
    ((lift 0 1).state (by decide +kernel)).ray = (-1,0) ∧
    Lift.invariant 0 (lift 0 0) = (1,0) := by decide +kernel

-- A common collision with a choice of two radial axes. Both continuations
-- conserve energy and angular momentum. Only one preserves the vector.
private def inward : State := ⟨(1,0),(-1,0),1,by decide,by decide +kernel⟩
private def bounce : State := ⟨(1,0),(1,0),1,by decide,by decide +kernel⟩
private def through : State := ⟨(-1,0),(-1,0),1,by decide,by decide +kernel⟩

example : inward.ecc gravity = bounce.ecc gravity :=
  (radial_reflection_iff (g := gravity) (x := inward) (y := bounce)
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)).mpr (by decide +kernel)

example : inward.h = through.h ∧ inward.energy gravity = through.energy gravity ∧
    sq (inward.ecc gravity) = sq (through.ecc gravity) ∧
    inward.ecc gravity ≠ through.ecc gravity := by decide +kernel

example : (Lift.collision (1,0)).Shell gravity 0 ∧ (Lift.collision (0,1)).Shell gravity 0 ∧
    Lift.invariant 0 (Lift.collision (1,0)) ≠ Lift.invariant 0 (Lift.collision (0,1)) := by
  unfold Lift.Shell
  decide +kernel

-- Both signs of nonzero energy admit actual rational transfers from z = 0.
private def boundStep : Lift.Transfer (-1/2) := ⟨3/5,4/5,by decide +kernel⟩
private def freeStep : Lift.Transfer (1/2) := ⟨5/3,4/3,by decide +kernel⟩

example :
    let a := (Lift.advance boundStep.reverse (Lift.collision (1,0))).state (by decide +kernel)
    let b := (Lift.advance boundStep (Lift.collision (1,0))).state (by decide +kernel)
    a.q = b.q ∧ a.v = scale (-1) b.v ∧ a.ecc gravity = b.ecc gravity :=
  Lift.reflected boundStep (w := (1,0)) (by decide +kernel) (by decide +kernel)

example : ((Lift.advance boundStep (Lift.collision (1,0))).state
    (by decide +kernel)).ecc gravity =
    ((Lift.advance freeStep (Lift.collision (-1,0))).state (by decide +kernel)).ecc gravity :=
  (Lift.collision_match_iff boundStep freeStep (g := gravity) (u := (1,0)) (v := (-1,0))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).mpr
      (Or.inr (by decide +kernel))

-- Rotated parabolic returns at R = 4, with a nonzero signed area.
private def x : State := ⟨(4,0),(3/10,2/5),4,by decide,by decide +kernel⟩
private def y : State := ⟨(0,4),(-2/5,3/10),4,by decide,by decide +kernel⟩
private def incoming : State := ⟨(4,0),(-3/10,2/5),4,by decide,by decide +kernel⟩

example : sq (sub x.q y.q) = x.r^2 * sq (sub (x.ecc gravity) (y.ecc gravity)) ∧
    det x.q y.q = x.r^2 * det (x.ecc gravity) (y.ecc gravity) :=
  return_triangle rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

-- Dropping the common radial sign would incorrectly identify these vectors.
example : x.energy gravity = 0 ∧ incoming.energy gravity = 0 ∧ x.h = incoming.h ∧
    x.q = incoming.q ∧ x.ecc gravity ≠ incoming.ecc gravity := by decide +kernel

end NewtonLimitDynamics.Diagnostic.Kepler.Controls
