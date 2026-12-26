import ModernLib.Diagnostic.PolygonHalf

/-!
Sampled energy on the critical circle, modern diagnostic only.
The question, identities and convention for the outgoing chord are in
https://github.com/arivero/newtonlean/issues/11 . The calculations below
derive them over Rat, including the sign for every central equal part.
The final family and estimate are project derivations for this question.
See research/PolygonEnergy.md for the real-variable conclusions and domains.
No historical attribution or priority is claimed.
-/

namespace NewtonLimitDynamics.Diagnostic.PolygonEnergy
open PolygonHalf Place

def chord (u : State Rat) : Place Rat :=
  ⟨u.next.x - u.here.x, u.next.y - u.here.y⟩

def energy (m k t : Rat) (u : State Rat) : Rat :=
  m * (chord u).square / (2*t*t) - k / (2*u.here.square)

def momentum (m t : Rat) (u : State Rat) : Rat := m * area u / t
def scale (m t s : Rat) : Rat := m * s / t
def cosine (u : State Rat) : Rat := u.here.dot u.next / u.here.square
def sine (u : State Rat) : Rat := area u / u.here.square

/-- Attraction of magnitude k/r³, with s denoting the critical squared radius. -/
def factor (m k t : Rat) (p : Place Rat) := 2 - k*t*t/(m*p.square*p.square)

structure Circle (m k t s : Rat) : Prop where
  mass : 0 < m
  pull : 0 < k
  time : 0 < t
  radius : 0 < s
  critical : 2*m*s*s = k*t*t

variable {m k t s : Rat} {u : State Rat}

-- Modern dependency score: 2/2 (M=2, H=0; transitive project theorems/axioms).
theorem factor_iff (c : Circle m k t s) (p : Place Rat) :
    factor m k t p = 0 ↔ p.square = s := by
  obtain ⟨hm, _, _, hs, hc⟩ := c
  have hp := square_nonneg p
  unfold factor
  generalize p.square = r at *
  constructor
  · intro h
    by_cases hr : r = 0
    · subst r
      simp [Rat.div_def, Rat.inv_zero] at h
      grind
    have hh : (r-s)*(r+s) = 0 := by grind
    rcases factor_zero hh with h | h <;> grind
  · intro h
    subst r
    have := Rat.mul_pos (Rat.mul_pos hm hs) hs
    grind

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem scale_threshold (c : Circle m k t s) :
    0 < scale m t s ∧ 2 * scale m t s * scale m t s = m*k ∧
    scale m t s * scale m t s < m*k := by
  obtain ⟨hm, hk, ht, hs, hc⟩ := c
  unfold scale
  have h : 0 < m*s/t := (Rat.lt_div_iff ht).2 (by simpa using Rat.mul_pos hm hs)
  have hh : 2*(m*s/t)*(m*s/t) = m*k := by grind
  have := Rat.mul_pos hm hk
  grind

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem chord_square (u : State Rat) :
    (chord u).square = u.here.square + u.next.square - 2*u.here.dot u.next := by
  simp only [chord, square, dot]
  grind

-- Modern dependency score: 1/1 (M=1, H=0; transitive project theorems/axioms).
theorem sampled (c : Circle m k t s) (p : u.here.square = s) (q : u.next.square = s) :
    momentum m t u = scale m t s * sine u ∧
    t * energy m k t u = -(scale m t s) * cosine u := by
  have hs := c.radius
  have hc := c.critical
  have ht := c.time
  simp only [momentum, energy, scale, sine, cosine, chord_square, p, q]
  constructor <;> grind

-- Modern dependency score: 2/2 (M=2, H=0; transitive project theorems/axioms).
theorem pythagoras (c : Circle m k t s) (p : u.here.square = s) (q : u.next.square = s) :
    momentum m t u * momentum m t u + (t * energy m k t u) * (t * energy m k t u) =
      scale m t s * scale m t s := by
  have h : area u * area u + u.here.dot u.next * u.here.dot u.next =
      u.here.square * u.next.square := by
    simp only [area, det, square, dot]
    grind
  rw [p, q] at h
  have hs := c.radius
  rw [(sampled c p q).1, (sampled c p q).2]
  unfold sine cosine
  rw [p]
  grind

-- Modern dependency score: 3/3 (M=3, H=0; transitive project theorems/axioms).
theorem square_iff (c : Circle m k t s) (p : u.here.square = s) (q : u.next.square = s) :
    energy m k t u = 0 ↔ u.here.dot u.next = 0 := by
  have h := (sampled c p q).2
  have hs := c.radius
  have ht := c.time
  have hl := (scale_threshold c).1
  unfold cosine at h
  rw [p] at h
  constructor <;> intro he <;> grind

-- Modern dependency score: 7/7 (M=7, H=0; transitive project theorems/axioms).
theorem sample_exchanged (c : Circle m k t s) (p : u.here.square = s) (q : u.next.square = s)
    {v : State Rat} (same : SameShape v (step (factor m k t) u)) :
    energy m k t v = -energy m k t u := by
  have z := (factor_iff c _).2 q
  have a : v.here.square = s := same.here.trans q
  have b := same.next.trans ((step_next_square _ z).trans p)
  have d := same.dot.trans (step_dot _ z)
  have h := (sampled c a b).2
  have j := (sampled c p q).2
  have ht := c.time
  simp only [cosine, a, p, d] at h j
  grind

-- Modern dependency score: 23/23 (M=23, H=0; transitive project theorems/axioms).
theorem energy_jump (c : Circle m k t s) (p : u.here.square = s) (q : u.next.square = s)
    (ha : area u ≠ 0) {N : Nat} {R : State Rat → State Rat}
    (root : CentralPart (factor m k t) (area u) N R)
    {b : Rat} (hb : 0 < b) (away : energy m k t u ≤ -b ∨ b ≤ energy m k t u) :
    N % 2 = 1 ∧ energy m k t (R u) = -energy m k t u ∧
    (energy m k t (R u) - energy m k t u ≤ -(2*b) ∨
     2*b ≤ energy m k t (R u) - energy m k t u) := by
  have even : ∀ x, factor m k t x.opposite = factor m k t x := by
    intro x
    have h : x.opposite.square = x.square := by simp only [opposite, square, dot]; grind
    simp only [factor, h]
  have one : ∀ x y, factor m k t x = 0 → factor m k t y = 0 → x.square = y.square :=
    fun x y a b => ((factor_iff c x).1 a).trans ((factor_iff c y).1 b).symm
  have nz : u.here.dot u.next ≠ 0 := by
    intro hz
    have := (square_iff c p q).2 hz
    grind
  obtain ⟨same, odd⟩ := part_exchanges_sides even one ha root rfl
    ((factor_iff c _).2 p) ((factor_iff c _).2 q) nz
  have h := sample_exchanged c p q same
  exact ⟨odd, h, by grind⟩

/-- Rational radii with t = r², m = 1, k = 2. -/
def moving (r t : Rat) : State Rat :=
  ⟨⟨r,0⟩, ⟨r*(2*t/(1+t*t)), r*((1-t*t)/(1+t*t))⟩⟩

-- Modern dependency score: 2/2 (M=2, H=0; transitive project theorems/axioms).
theorem bounded_example {r : Rat} (rt : r*r = t) (ht : 0 < t) (small : t < 1) :
    Circle 1 2 t t ∧ (moving r t).here.square = t ∧ (moving r t).next.square = t ∧
    0 < area (moving r t) ∧ energy 1 2 t (moving r t) = -2/(1+t*t) ∧
    -2 < energy 1 2 t (moving r t) ∧ energy 1 2 t (moving r t) < -1 := by
  have c : Circle 1 2 t t := ⟨by decide, by decide, ht, ht, by grind⟩
  have lo := Rat.mul_pos ht ht
  have hi := Rat.mul_lt_mul_of_pos_right small ht
  have den : 0 < 1+t*t := by grind
  have a : (moving r t).here.square = t := by simp only [moving, square, dot]; grind
  have b : (moving r t).next.square = t := by
    have trig : 2*t/(1+t*t)*(2*t/(1+t*t)) +
        (1-t*t)/(1+t*t)*((1-t*t)/(1+t*t)) = 1 := by grind
    simp only [moving, square, dot]
    grind
  have pos : 0 < (1-t*t)/(1+t*t) := (Rat.lt_div_iff den).2 (by grind)
  have orient : 0 < area (moving r t) := by
    have aux := Rat.mul_pos ht pos
    simp only [area, moving, det]
    rw [← Rat.mul_assoc, rt, Rat.zero_mul]
    rw [show ∀ x : Rat, x - 0 = x from by intro x; grind]
    exact aux
  have e : energy 1 2 t (moving r t) = -2/(1+t*t) := by
    have h := (sampled c a b).2
    simp only [cosine, a, scale] at h
    have prod : (moving r t).here.dot (moving r t).next = t*(2*t/(1+t*t)) := by
      simp only [moving, dot]
      grind
    rw [prod] at h
    grind
  refine ⟨c, a, b, orient, e, ?_, ?_⟩
  · rw [e, Rat.lt_div_iff den]
    grind
  · rw [e, Rat.div_lt_iff den]
    grind

end NewtonLimitDynamics.Diagnostic.PolygonEnergy
