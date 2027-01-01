import ModernLib.Diagnostic.KeplerEccentricity
import BarrowLib.Polygon.GeometricTail

/-!
# Both halves of a shrinking Kepler parabola

Modern comparison of the two regular arcs of Book I, Proposition XXX
with the descent of XXXII, Case 3. See research/KeplerReflection.md for
the separate witnesses and limits of the attribution. The vertex-area
formula is in the 1687 text, NATP00077 par246. The signed clock is
Barker's equation in a regular parameter (compare equation 235 at
https://orbital-mechanics.space/time-since-periapsis-and-keplers-equation/parabolic-trajectories/).
The rational bounds and bisection proofs are derived here, OpenAI Codex,
1 January 2027. Neither a real ODE library nor an inverse cubic over Rat
is assumed.

Choose units with 2μ = 1. S is the origin. The periapsis is (h²,0).
On a single conic u runs from negative to positive through zero.
-/

namespace NewtonLimitDynamics.Diagnostic.Kepler.Parabola
open Polygon.ChordAction

def gravity : Gravity := ⟨1/2, by decide +kernel⟩
def lift (h u : Rat) : Lift := ⟨(h,u),(0,1)⟩
def pos (h u : Rat) : Vec := square (h,u)
def clock (h u : Rat) : Rat := 2 * (u^3 + 3*h^2*u) / 3

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem position (h u : Rat) : pos h u = (h^2-u^2, 2*h*u) := by
  simp only [pos, square, mul, Prod.mk.injEq]
  grind

/-- In the printed 1713 Proposition XXX, p. 97, AG = AS/2 and
PO² = 4 AS · AO. The intermediate coefficient is 3/4. The 1/4
in the archived NATP00082 par277 would work only at zero ordinate.
Facsimile https://www.e-rara.ch/zut/content/zoom/338749 -/
-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem vertex_coefficient (a d y : Rat) (parabola : y^2 = 4*a*d) :
    d^2 + y^2 - 2*(a/2)*d = d^2 + 3*y^2/4 ∧
    (d^2 + y^2 - 2*(a/2)*d = d^2 + y^2/4 ↔ y = 0) := by
  have zero : y*y = 0 → y = 0 := fun h => (Rat.mul_eq_zero.mp h).elim id id
  grind

/-- AO = u², AS = h², signed PO = 2hu in the notation of Proposition XXX.
The parabola has latus rectum 4h². The sector formula is signed here. -/
-- Modern dependency score: 1/1 (M=1, H=0; transitive project theorems/axioms).
theorem vertex_area (h u : Rat) :
    (pos h u).2^2 = 4*h^2*(h^2-(pos h u).1) ∧
    ((h^2-(pos h u).1) + 3*h^2) * (pos h u).2 / 6 = h * clock h u / 2 := by
  rw [position]
  simp only [clock]
  grind

-- Modern dependency score: 1/1 (M=1, H=0; transitive project theorems/axioms).
theorem halves (h u : Rat) :
    clock h (-u) = -clock h u ∧
    pos h (-u) = ((pos h u).1, -(pos h u).2) := by
  simp only [clock, position, Prod.mk.injEq]
  grind

-- Modern dependency score: 1/1 (M=1, H=0; transitive project theorems/axioms).
theorem radial (u : Rat) :
    pos 0 u = (-u^2, 0) ∧ pos 0 (-u) = pos 0 u ∧
    4 * (u^2)^3 = 9 * (clock 0 u)^2 := by
  simp only [clock, position, Prod.mk.injEq]
  grind

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem shell (h u : Rat) : (lift h u).Shell gravity 0 := by
  simp only [Lift.Shell, lift, gravity, sq]
  grind

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem translation (h u d : Rat) :
    Lift.advance (E := 0) ⟨1,d,by grind⟩ (lift h u) = lift h (u+d) := by
  simp only [Lift.advance, lift, scale, add, Lift.mk.injEq, Prod.mk.injEq]
  grind

/-- In the regularized coordinates no direction is lost at u = h = 0.
The physical velocity is undefined there. -/
-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem extended_vector (h u : Rat) : Lift.invariant 0 (lift h u) = (1,0) := by
  simp only [Lift.invariant, lift, sub, square, mul, scale, Prod.mk.injEq]
  grind

/-- The state is defined on the entire nondegenerate parabola and on
both radial half-orbits. The pair (0,0) is excluded. -/
-- Modern dependency score: 9/9 (M=9, H=0; transitive project theorems/axioms).
theorem readout (h u : Rat) (reg : 0 < sq (h,u)) :
    let x := (lift h u).state reg
    x.q = pos h u ∧ x.h = h ∧ x.energy gravity = 0 ∧ x.ecc gravity = (1,0) := by
  refine ⟨rfl, ?_, Lift.physical_energy (shell h u) reg, ?_⟩
  · apply Eq.trans (Lift.angular (lift h u) reg)
    simp only [lift, det]
    grind
  · have eq := Lift.physical_ecc (shell h u) reg
    rw [extended_vector, show 2*gravity.μ = 1 by decide +kernel] at eq
    simpa only [scale, Rat.one_mul] using eq

/-- The position increment and elapsed time over a finite parameter
interval. Their linear terms give the physical velocity away from zero. -/
-- Modern dependency score: 1/1 (M=1, H=0; transitive project theorems/axioms).
theorem increments (h u d : Rat) :
    sub (pos h (u+d)) (pos h u) = add (scale (2*d) (-u,h)) (-d^2,0) ∧
    clock h (u+d) - clock h u = 2*sq (h,u)*d + 2*u*d^2 + 2*d^3/3 := by
  simp only [position, sub, scale, add, clock, sq, Prod.mk.injEq]
  grind

/-- Exact velocity difference. The linear coefficient in d is −q/r²
after cancelling both radii at d = 0. The clock coefficient is 2r,
so the acceleration in physical time is −q/(2r³). -/
-- Modern dependency score: 3/3 (M=3, H=0; transitive project theorems/axioms).
theorem velocity_increment (h u d : Rat)
    (a : 0 < sq (h,u)) (b : 0 < sq (h,u+d)) :
    scale (sq (h,u)*sq (h,u+d))
      (sub ((lift h (u+d)).state b).v ((lift h u).state a).v) =
    sub (scale (d^2) (u,-h)) (scale d (pos h u)) := by
  have inv₁ := Rat.inv_mul_cancel _ (Rat.ne_of_gt a)
  have inv₂ := Rat.inv_mul_cancel _ (Rat.ne_of_gt b)
  simp only [Lift.state, lift, position, mul, scale, sub, Prod.mk.injEq, sq] at *
  grind

/-! ## The fixed auxiliary parabola of XXXII, Case 3

Use the axial coordinate a − u² and ordinate 2bu. The focus-centred
orbit uses a = h², b = h. The fixed auxiliary parabola uses a = 0
with its vertex at the origin and a constant b > 0. Its closing chord
to the origin contributes zero. The lists subdivide u, not physical time.
All sums here are doubled signed areas. -/

open Diagnostic.UnitOfAction

def arc (a b u : Rat) : Vec := (a-u^2, 2*b*u)

def fanSum (f : Rat → Vec) (u : Rat) : List Rat → Rat
  | [] => 0
  | d :: ds => det (f u) (f (u+d)) + fanSum f (u+d) ds

def cubics (ds : List Rat) := total (fun d => d^3) ds

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem fan_formula (a b u : Rat) (ds : List Rat) :
    fanSum (arc a b) u ds =
      b * (2*a*total id ds + 2*((u + total id ds)^3 - u^3 - cubics ds)/3) := by
  induction ds generalizing u with
  | nil => simp only [fanSum, total, cubics]; grind
  | cons d ds ih =>
    rw [fanSum, ih]
    simp only [cubics, total, arc, det, id_eq]
    grind

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem cubic_budget {δ : Rat} {ds : List Rat} (mesh : ∀ d ∈ ds, 0 ≤ d ∧ d ≤ δ) :
    0 ≤ cubics ds ∧ cubics ds ≤ δ^2 * total id ds := by
  induction ds with
  | nil => simp only [cubics, total]; grind
  | cons d ds ih =>
    have ⟨lo,hi⟩ := mesh d (by simp)
    have ⟨a,b⟩ := ih (fun x hx => mesh x (List.mem_cons_of_mem _ hx))
    have nonneg := Rat.pow_nonneg (n := 3) lo
    have diff := Rat.mul_nonneg (show 0 ≤ δ-d by grind) (show 0 ≤ δ+d by grind)
    have := Rat.mul_nonneg lo diff
    simp only [cubics, total, id_eq] at *
    grind

/-- Compare the two area clocks before taking any limit. The cubic
error is identical on a common partition, independently of h and b. -/
-- Modern dependency score: 2/2 (M=2, H=0; transitive project theorems/axioms).
theorem area_clocks (h b : Rat) (hh : h ≠ 0) (hb : b ≠ 0) (ds : List Rat) :
    let u := total id ds
    fanSum (pos h) 0 ds / h = clock h u - 2*cubics ds/3 ∧
    fanSum (arc 0 b) 0 ds / b = clock 0 u - 2*cubics ds/3 ∧
    fanSum (pos h) 0 ds / h - fanSum (arc 0 b) 0 ds / b = 2*h^2*u := by
  have f : pos h = arc (h^2) h := funext (position h)
  have a := Rat.inv_mul_cancel _ hh
  have c := Rat.inv_mul_cancel _ hb
  simp only [f, fan_formula, clock, Rat.div_def]
  grind

/-- A strictly ordered physical clock even in the degenerate case. -/
-- Modern dependency score: 2/2 (M=2, H=0; transitive project theorems/axioms).
theorem increasing (h : Rat) {u v : Rat} (lt : u < v) : clock h u < clock h v := by
  have pos : 0 < v-u := by grind
  have a := Rat.pow_pos (n := 2) pos
  have b := sq_nonneg (u+v)
  have c := sq_nonneg h
  have d : 0 < v^2 + v*u + u^2 + 3*h^2 := by grind
  have := Rat.mul_pos pos d
  unfold clock
  grind

/-! ## Comparison at a common elapsed time on either side of the vertex

The inverse clock need not be rational. A bracket supplies its lower
endpoint and an upper endpoint at most δ away. Width zero also handles
exact rational inverse values. -/

open Polygon.HarmonicDyadic Polygon.HarmonicTimeRealization

def Bracket (h t B δ u : Rat) : Prop :=
  0 ≤ u ∧ clock h u ≤ t ∧
    ∃ v, u ≤ v ∧ v ≤ B ∧ v-u ≤ δ ∧ t ≤ clock h v

-- Modern dependency score: 2/6 (M=2, H=4; transitive project theorems/axioms).
private theorem bisect (h : Rat) {B t : Rat} (hB : 0 ≤ B)
    (ht : 0 ≤ t) (top : t ≤ clock 0 B) (n : Nat) :
    ∃ u, Bracket h t B (duration (Fraction.ofRat B) n).toRat u := by
  induction n with
  | zero =>
    have eq : (duration (Fraction.ofRat B) 0).toRat = B := by
      simp only [duration, Int.pow_zero, Int.mul_one]
      exact Fraction.toRat_ofRat _
    have := Rat.mul_nonneg (sq_nonneg h) hB
    refine ⟨0, Rat.le_refl, ?_, B, hB, Rat.le_refl, ?_, ?_⟩ <;> unfold clock at * <;> grind
  | succ n ih =>
    obtain ⟨u,hu,low,v,uv,hv,width,high⟩ := ih
    have half := (Fraction.equiv_iff_toRat _ _).mp (duration_halving (Fraction.ofRat B) n)
    rw [Fraction.toRat_add] at half
    rcases Rat.le_total (a := t) (b := clock h ((u+v)/2)) with left | right
    · exact ⟨u,hu,low,(u+v)/2,by grind,by grind,by grind,left⟩
    · exact ⟨(u+v)/2,by grind,right,v,by grind,hv,by grind,high⟩

-- Modern dependency score: 3/14 (M=3, H=11; transitive project theorems/axioms).
theorem bracket_exists (h : Rat) {B t δ : Rat} (hB : 0 ≤ B)
    (ht : 0 ≤ t) (top : t ≤ clock 0 B) (small : 0 < δ) :
    ∃ u, Bracket h t B δ u := by
  obtain ⟨n,hn⟩ := duration_eventually_small (Fraction.ofRat B) (Fraction.ofRat δ)
    ((Fraction.nonnegative_iff_toRat _).mpr (by rwa [Fraction.toRat_ofRat]))
    ((Fraction.positive_iff_toRat _).mpr (by rwa [Fraction.toRat_ofRat]))
  have size := (Fraction.lt_iff_toRat _ _).mp (hn n (Nat.le_refl n))
  rw [Fraction.toRat_ofRat] at size
  obtain ⟨u,a,b,v,c,d,e,f⟩ := bisect h hB ht top n
  exact ⟨u,a,b,v,c,d,by grind,f⟩

-- Modern dependency score: 2/2 (M=2, H=0; transitive project theorems/axioms).
private theorem compare_square {s u h : Rat} (hs : 0 ≤ s) (hu : 0 ≤ u)
    (le : clock 0 s ≤ clock h u) : s^2 ≤ u^2 + 2*h^2 := by
  have hh := sq_nonneg h
  by_cases lt : u < s
  · have hs' : 0 < s := by grind
    have a := Rat.pow_pos (n := 2) hs'
    have b := Rat.mul_nonneg hs hu
    have c := sq_nonneg u
    have pos : 0 < s^2 + s*u + u^2 := by grind
    have diff := Rat.mul_nonneg (show 0 ≤ s-u by grind) (show 0 ≤ 2*s+u by grind)
    have diff' := Rat.mul_nonneg hh diff
    have cube : s^3 ≤ u^3 + 3*h^2*u := by unfold clock at le; grind
    have := Rat.mul_le_mul_of_nonneg_right cube (Rat.add_nonneg hs hu)
    apply Rat.le_of_mul_le_mul_right _ pos
    grind
  · have := Rat.mul_nonneg (show 0 ≤ u-s by grind) (Rat.add_nonneg hu hs)
    grind

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
private theorem spread {a b B δ : Rat} (ha : 0 ≤ a) (ab : a ≤ b) (hb : b ≤ B)
    (gap : b-a ≤ δ) : b^2 ≤ a^2 + 2*B*δ := by
  have x := Rat.mul_le_mul_of_nonneg_left gap (show 0 ≤ 2*B by grind)
  have y := Rat.mul_nonneg (show 0 ≤ b-a by grind) (show 0 ≤ 2*B-b-a by grind)
  grind

/-- Quantitative comparison of simultaneous positions. In the exact
case δ = 0 the axial error is at most 3h² and the transverse error
at most 2B|h|, uniformly all the way to periapsis. -/
-- Modern dependency score: 5/5 (M=5, H=0; transitive project theorems/axioms).
theorem same_time_bound {h t B δ u s : Rat} (a : Bracket h t B δ u)
    (b : Bracket 0 t B δ s) :
    ((pos h u).1 - (pos 0 s).1).abs ≤ 3*h^2 + 2*B*δ ∧
    ((pos h u).2 - (pos 0 s).2).abs ≤ 2*B*h.abs := by
  obtain ⟨hu,lo,v,uv,hv,du,hi⟩ := a
  obtain ⟨hs,left,r,sr,hr,ds,right⟩ := b
  have up := compare_square hs (Rat.le_trans hu uv) (Rat.le_trans left hi)
  have hh := sq_nonneg h
  have hu' : clock 0 u ≤ clock h u := by
    have := Rat.mul_nonneg hh hu
    unfold clock
    grind
  have down := compare_square (h := 0) hu (Rat.le_trans hs sr)
    (Rat.le_trans hu' (Rat.le_trans lo right))
  have dv := spread hu uv hv du
  have dr := spread hs sr hr ds
  rw [position, position]
  constructor
  · simp only [Rat.abs]
    split <;> grind
  · have y := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans uv hv) (Rat.abs_nonneg (x := h))
    have m : -h.abs ≤ h ∧ h ≤ h.abs := by unfold Rat.abs; split <;> grind
    have y₁ := Rat.mul_le_mul_of_nonneg_right m.1 hu
    have y₂ := Rat.mul_le_mul_of_nonneg_right m.2 hu
    simp only [Rat.abs]
    unfold Rat.abs at y y₁ y₂
    grind

def Close (ε : Rat) (p q : Vec) : Prop :=
  (p.1-q.1).abs < ε ∧ (p.2-q.2).abs < ε

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
private theorem tolerance {B ε : Rat} (hB : 0 ≤ B) (he : 0 < ε) :
    ∃ δ : Rat, 0 < δ ∧ δ < 1 ∧ (3+2*B)*δ < ε := by
  let d := 3+2*B+ε
  have pos : 0 < d := by unfold d; grind
  have eq : ε/d*d = ε := Rat.div_mul_cancel (Rat.ne_of_gt pos)
  have hz : 0 < ε/d := by rw [← Rat.mul_lt_mul_right pos, Rat.zero_mul, eq]; exact he
  refine ⟨ε/d, hz, ?_, ?_⟩
  · rw [Rat.div_lt_iff pos]
    unfold d
    grind
  · have := Rat.mul_lt_mul_of_pos_right (show 3+2*B < d by unfold d; grind) hz
    grind

/-- For every time t in the stated observation window the brackets
exist. One tolerance works simultaneously for the incoming position
at −t and outgoing position at t, both compared with the same radial
point. It works for either sign of angular momentum. -/
-- Modern dependency score: 13/24 (M=13, H=11; transitive project theorems/axioms).
theorem reflected_limit (B ε : Rat) (hB : 0 ≤ B) (he : 0 < ε) :
    ∃ δ : Rat, 0 < δ ∧ ∀ h : Rat, h.abs ≤ δ → ∀ t : Rat, 0 ≤ t → t ≤ clock 0 B →
      (∃ u, Bracket h t B δ u) ∧ (∃ s, Bracket 0 t B δ s) ∧
      ∀ u s, Bracket h t B δ u → Bracket 0 t B δ s →
        Close ε (pos h (-u)) (pos 0 s) ∧ Close ε (pos h u) (pos 0 s) := by
  obtain ⟨δ,hδ,small,budget⟩ := tolerance hB he
  refine ⟨δ,hδ,fun h hh t ht top => ⟨bracket_exists _ hB ht top hδ,
    bracket_exists _ hB ht top hδ,?_⟩⟩
  intro u s a b
  obtain ⟨x,y⟩ := same_time_bound a b
  have z := sq_le_of_abs_le hh
  have w := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt small) (Rat.le_of_lt hδ)
  have m := Rat.mul_le_mul_of_nonneg_left hh hB
  have c : Close ε (pos h u) (pos 0 s) := ⟨by grind,by grind⟩
  refine ⟨?_,c⟩
  rw [(halves h u).2, (radial s).1]
  rw [(radial s).1] at c
  simpa only [Close, show ∀ a : Rat, a-0 = a from fun a => by grind, Rat.abs_neg] using c

end NewtonLimitDynamics.Diagnostic.Kepler.Parabola
