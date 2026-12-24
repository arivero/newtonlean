/-!
Modern diagnostic layer.  Newton's polygon cannot be halved.  In Proposition I of
the *Principia* a body moves freely and is pushed towards a centre at equal
intervals.  This file asks whether one such step consists of equal parts, and
proves that it has no half among the motions that keep the area and respect turns.
No limit is taken and no historical proof uses these theorems.

Checked here, over every field of characteristic zero unless stated otherwise.  Two
successive places `p` and `q` are followed by `g(q) q - p`, where
`g = 2 - τ² f(r)/r` for the attraction `f` per mass and the interval `τ`.  The theorems use only that `g` has the same
value at opposite places and that all its zeros lie at one distance.  For
`f = k/r²` this is the distance with `r³ = k τ²/2`.
1. The rectangle.  Where `g` vanishes the push sends the body to the point opposite
   to its previous place.  So every rectangle in this circle is a closed path with
   four pushes.  Every path that closes after four pushes, and does not run on a line
   through the centre, is such a rectangle.
2. Equal parts.  The step carries a short side to a long side and a long side to a
   short side.  If `N` equal parts make the step, each part does the same, and `N`
   is odd.  An example with whole numbers is the attraction `k/r³` with `τ² k = 1250`
   and the rectangle with the corners `(5,0)`, `(3,4)`, `(-5,0)`, `(-3,-4)`.
3. Uniform fields.  A uniform field `x` with the potential `½ m x² + ¼ l x⁴` and pushes
   at equal intervals has exactly one pair of states that the step exchanges.  Every
   equal part of the step that keeps uniform fields uniform exchanges them too, and the
   number of parts is odd.  This part is checked over the rational numbers.
4. Possibilities.  A part that only says which states are possible is a motion, if the
   parts together give an invertible step with certainty.
5. Amplitudes.  With amplitudes the exchange of two sides has a half, and this half
   keeps the total weight.

Provenance.  The statements follow "Newton's polygon cannot be halved"
(https://github.com/arivero/navstokgap/blob/main/notes/newton-polygon-cannot-be-halved.md),
unreviewed by persons.  The method of item 2 is known.  An odd number of cycles of an
even length excludes a square root (Milnor, in the form given by Albers and
Frauenfelder, arXiv:1304.4067, section 2).  Rice, Schweizer and Sklar use the same
argument for quadratic polynomials (doi 10.2307/2321556, Lemma 6).  Item 5 is the
known square root of the logical NOT (Deutsch, Ekert and Lupacchini,
arXiv:math/9911150).  The Lean statements and proofs are new to this repository and
carry no priority claim.

Scope.  The theorem of the note on continuous parts that change the area, and its
statements on quantities and on small units, need topology and analysis and are
outside this file.
-/

namespace NewtonLimitDynamics.Diagnostic.PolygonHalf

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem factor_zero {K : Type} [Lean.Grind.Field K] {a b : K} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    grind

variable {K : Type}

/-! ### The step -/

/-- A place in the plane, seen from the centre. -/
structure Place (K : Type) where
  x : K
  y : K
deriving DecidableEq

namespace Place

def opposite [Lean.Grind.Field K] (p : Place K) : Place K := ⟨-p.x, -p.y⟩
def dot [Lean.Grind.Field K] (p q : Place K) : K := p.x * q.x + p.y * q.y
def det [Lean.Grind.Field K] (p q : Place K) : K := p.x * q.y - p.y * q.x
def square [Lean.Grind.Field K] (p : Place K) : K := p.dot p

end Place

open Place

/-- The places of two successive pushes. -/
structure State (K : Type) where
  here : Place K
  next : Place K
deriving DecidableEq

/-- One step of Newton's polygon.  The push at `next` displaces the body along the
line to the centre.  `g` is `2 - τ² f(r)/r`, as a function of the place. -/
def step [Lean.Grind.Field K] (g : Place K → K) (u : State K) : State K :=
  ⟨u.next, ⟨g u.next * u.next.x - u.here.x, g u.next * u.next.y - u.here.y⟩⟩

/-- Twice the area swept in one interval. -/
def area [Lean.Grind.Field K] (u : State K) : K := u.here.det u.next

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem State.ext' {u v : State K} (h1 : u.here.x = v.here.x) (h2 : u.here.y = v.here.y)
    (h3 : u.next.x = v.next.x) (h4 : u.next.y = v.next.y) : u = v := by
  rcases u with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  rcases v with ⟨⟨a', b'⟩, ⟨c', d'⟩⟩
  simp_all

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem step_area [Lean.Grind.Field K] (g : Place K → K) (u : State K) :
    area (step g u) = area u := by
  simp only [area, step, det]
  grind

-- Modern dependency score: 1/1 (M=1, H=0; transitive project theorems/axioms).
theorem step_injective [Lean.Grind.Field K] (g : Place K → K) {u v : State K}
    (h : step g u = step g v) : u = v := by
  have h1 : u.next = v.next := congrArg State.here h
  have h2 : (step g u).next = (step g v).next := congrArg State.next h
  have h3 := congrArg Place.x h2
  have h4 := congrArg Place.y h2
  simp only [step] at h3 h4
  rw [h1] at h3 h4
  apply State.ext'
  · grind
  · grind
  · rw [h1]
  · rw [h1]

/-! ### The rectangle -/

/-- The four corners of a rectangle around the centre, with a push at each. -/
-- Modern dependency score: 1/1 (M=1, H=0; transitive project theorems/axioms).
theorem rectangle_two [Lean.Grind.Field K] (g : Place K → K)
    (even : ∀ p, g p.opposite = g p) {u : State K}
    (h0 : g u.here = 0) (h1 : g u.next = 0) :
    step g (step g u) = ⟨u.here.opposite, u.next.opposite⟩ := by
  have e : g ⟨0 * u.next.x - u.here.x, 0 * u.next.y - u.here.y⟩ = 0 := by
    have : (⟨0 * u.next.x - u.here.x, 0 * u.next.y - u.here.y⟩ : Place K) = u.here.opposite := by
      simp only [opposite]
      congr 1 <;> grind
    rw [this, even, h0]
  apply State.ext' <;> simp only [step, opposite, h1, e] <;> grind

-- Modern dependency score: 2/2 (M=2, H=0; transitive project theorems/axioms).
theorem rectangle_closes [Lean.Grind.Field K] (g : Place K → K)
    (even : ∀ p, g p.opposite = g p) {u : State K}
    (h0 : g u.here = 0) (h1 : g u.next = 0) :
    step g (step g (step g (step g u))) = u := by
  rw [rectangle_two g even h0 h1]
  rw [rectangle_two g even (u := ⟨u.here.opposite, u.next.opposite⟩)
    (by simpa [even] using h0) (by simpa [even] using h1)]
  apply State.ext' <;> simp only [opposite] <;> grind

/-- Three places and the pushes between them.  If the pushes at `q` and at `s` displace
the body by the same vector `p + r`, and `q + s` is a multiple of `p`, then the push
factor at `q` vanishes. -/
-- Modern dependency score: 1/1 (M=1, H=0; transitive project theorems/axioms).
theorem factor_vanishes [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] (g : Place K → K)
    (even : ∀ p, g p.opposite = g p) (p q r s : Place K)
    (h1x : p.x + r.x = g q * q.x) (h1y : p.y + r.y = g q * q.y)
    (h2x : p.x + r.x = g s * s.x) (h2y : p.y + r.y = g s * s.y)
    (h3x : q.x + s.x = g p * p.x) (h3y : q.y + s.y = g p * p.y)
    (h : p.det q ≠ 0) : g q = 0 := by
  simp only [det] at h
  by_cases hq : g q = 0
  · exact hq
  exfalso
  have q0 : ¬ (q.x = 0 ∧ q.y = 0) := by
    rintro ⟨hx, hy⟩
    apply h
    rw [hx, hy]
    grind
  have hs : g s ≠ 0 := by
    intro hs
    have hx : g q * q.x = 0 := by rw [← h1x, h2x, hs]; grind
    have hy : g q * q.y = 0 := by rw [← h1y, h2y, hs]; grind
    exact q0 ⟨(factor_zero hx).resolve_left hq, (factor_zero hy).resolve_left hq⟩
  have hqs : q.x * s.y - q.y * s.x = 0 := by
    have : g s * (q.x * s.y - q.y * s.x) = 0 := by grind
    exact (factor_zero this).resolve_left hs
  have hp : g p = 0 := by
    have : g p * (p.x * q.y - p.y * q.x) = 0 := by grind
    exact (factor_zero this).resolve_right h
  have so : s = q.opposite := by
    rcases s with ⟨sx, sy⟩
    simp only [opposite, Place.mk.injEq]
    constructor <;> grind
  have e : g s = g q := by rw [so, even]
  have hx : g q * q.x = 0 := by
    have : s.x = -q.x := by rw [so]; rfl
    grind
  have hy : g q * q.y = 0 := by
    have : s.y = -q.y := by rw [so]; rfl
    grind
  exact q0 ⟨(factor_zero hx).resolve_left hq, (factor_zero hy).resolve_left hq⟩

/-- A path that closes after four pushes and does not
run on a line through the centre is a rectangle on the circle with `g = 0`. -/
-- Modern dependency score: 2/2 (M=2, H=0; transitive project theorems/axioms).
theorem closed_is_rectangle [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] (g : Place K → K)
    (even : ∀ p, g p.opposite = g p) {u : State K}
    (ha : area u ≠ 0) (hc : step g (step g (step g (step g u))) = u) :
    g u.here = 0 ∧ g u.next = 0 := by
  generalize hv : step g u = v at hc
  generalize hw : step g v = w at hc
  generalize hz : step g w = z at hc
  have hv0 : v.here = u.next := by rw [← hv]; rfl
  have hw0 : w.here = v.next := by rw [← hw]; rfl
  have hz0 : z.here = w.next := by rw [← hz]; rfl
  have hc0 : u.here = z.next := by rw [← hc]; rfl
  have hv1 : v.next = ⟨g u.next * u.next.x - u.here.x, g u.next * u.next.y - u.here.y⟩ := by
    rw [← hv]; rfl
  have hw1 : w.next = ⟨g v.next * v.next.x - v.here.x, g v.next * v.next.y - v.here.y⟩ := by
    rw [← hw]; rfl
  have hz1 : z.next = ⟨g w.next * w.next.x - w.here.x, g w.next * w.next.y - w.here.y⟩ := by
    rw [← hz]; rfl
  have hc1 : u.next = ⟨g z.next * z.next.x - z.here.x, g z.next * z.next.y - z.here.y⟩ := by
    rw [← hc]; rfl
  rw [← hc0, hz0] at hc1
  rw [← hc0, hw0] at hz1
  rw [hv0] at hw1
  have hv1x := congrArg Place.x hv1
  have hv1y := congrArg Place.y hv1
  have hw1x := congrArg Place.x hw1
  have hw1y := congrArg Place.y hw1
  have hz1x := congrArg Place.x hz1
  have hz1y := congrArg Place.y hz1
  have hc1x := congrArg Place.x hc1
  have hc1y := congrArg Place.y hc1
  simp only at hv1x hv1y hw1x hw1y hz1x hz1y hc1x hc1y
  simp only [area] at ha
  constructor
  · refine factor_vanishes g even u.next u.here w.next v.next ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first | grind | skip
    intro h
    apply ha
    simp only [det] at h ⊢
    grind
  · refine factor_vanishes g even u.here u.next v.next w.next ?_ ?_ ?_ ?_ ?_ ?_ ha
    all_goals grind

/-! ### Equal parts of the step -/

/-- `n` equal parts, one after the other. -/
def parts {α : Type} (R : α → α) : Nat → α → α
  | 0, u => u
  | n + 1, u => parts R n (R u)

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem parts_comm {α : Type} (R : α → α) : ∀ (n : Nat) (u : α), parts R n (R u) = R (parts R n u)
  | 0, _ => rfl
  | n + 1, u => parts_comm R n (R u)

/-- Two states that differ by a turn of the whole figure have the same distances,
the same scalar product and the same area. -/
structure SameShape [Lean.Grind.Field K] (u v : State K) : Prop where
  here : u.here.square = v.here.square
  next : u.next.square = v.next.square
  dot : u.here.dot u.next = v.here.dot v.next
  area : area u = area v

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem SameShape.refl [Lean.Grind.Field K] (u : State K) : SameShape u u := ⟨rfl, rfl, rfl, rfl⟩

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem SameShape.symm [Lean.Grind.Field K] {u v : State K} (h : SameShape u v) : SameShape v u :=
  ⟨h.here.symm, h.next.symm, h.dot.symm, h.area.symm⟩

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem SameShape.trans [Lean.Grind.Field K] {u v w : State K} (h : SameShape u v)
    (k : SameShape v w) : SameShape u w :=
  ⟨h.here.trans k.here, h.next.trans k.next, h.dot.trans k.dot, h.area.trans k.area⟩

/-- `R` is an equal part of the step on the states that sweep the area `l`: it keeps the
area, respects turns, and `N` such parts make the step. -/
structure CentralPart [Lean.Grind.Field K] (g : Place K → K) (l : K) (N : Nat)
    (R : State K → State K) : Prop where
  keeps : ∀ u, area u = l → area (R u) = l
  turns : ∀ u v, area u = l → area v = l → SameShape u v → SameShape (R u) (R v)
  makes : ∀ u, area u = l → parts R N u = step g u

-- Modern dependency score: 1/1 (M=1, H=0; transitive project theorems/axioms).
theorem CentralPart.commutes [Lean.Grind.Field K] {g : Place K → K} {l : K} {N : Nat}
    {R : State K → State K}
    (h : CentralPart g l N R) {u : State K} (hu : area u = l) : R (step g u) = step g (R u) := by
  rw [← h.makes u hu, ← h.makes (R u) (h.keeps u hu), parts_comm]

/-- A part carries closed paths of four pushes into closed paths of four pushes. -/
-- Modern dependency score: 9/9 (M=9, H=0; transitive project theorems/axioms).
theorem CentralPart.keeps_rectangles [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
    {g : Place K → K} (even : ∀ p, g p.opposite = g p)
    {l : K} (hl : l ≠ 0) {N : Nat} {R : State K → State K} (h : CentralPart g l N R)
    {u : State K} (hu : area u = l) (h0 : g u.here = 0) (h1 : g u.next = 0) :
    g (R u).here = 0 ∧ g (R u).next = 0 := by
  have a1 : area (step g u) = l := (step_area g u).trans hu
  have a2 : area (step g (step g u)) = l := (step_area g _).trans a1
  have a3 : area (step g (step g (step g u))) = l := (step_area g _).trans a2
  apply closed_is_rectangle g even
  · rw [h.keeps u hu]; exact hl
  · rw [← h.commutes hu, ← h.commutes a1, ← h.commutes a2, ← h.commutes a3,
      rectangle_closes g even h0 h1]

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem step_dot [Lean.Grind.Field K] (g : Place K → K) {u : State K} (h1 : g u.next = 0) :
    (step g u).here.dot (step g u).next = -(u.here.dot u.next) := by
  simp only [step, dot, h1]
  grind

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem step_next_square [Lean.Grind.Field K] (g : Place K → K) {u : State K} (h1 : g u.next = 0) :
    (step g u).next.square = u.here.square := by
  simp only [step, square, dot, h1]
  grind

/-- On the circle there are, up to turns, two states with a given area. -/
-- Modern dependency score: 4/4 (M=4, H=0; transitive project theorems/axioms).
theorem two_states [Lean.Grind.Field K] (g : Place K → K)
    (one : ∀ p q, g p = 0 → g q = 0 → p.square = q.square) {u v : State K}
    (ha : area v = area u) (h0 : g u.here = 0) (h1 : g u.next = 0)
    (k0 : g v.here = 0) (k1 : g v.next = 0) : SameShape v u ∨ SameShape v (step g u) := by
  have e0 : v.here.square = u.here.square := one _ _ k0 h0
  have e1 : v.next.square = u.next.square := one _ _ k1 h1
  have e2 : u.next.square = u.here.square := one _ _ h1 h0
  have hd : (v.here.dot v.next - u.here.dot u.next)
      * (v.here.dot v.next + u.here.dot u.next) = 0 := by
    have i1 : v.here.dot v.next * v.here.dot v.next + area v * area v
        = v.here.square * v.next.square := by
      simp only [area, dot, det, square]; grind
    have i2 : u.here.dot u.next * u.here.dot u.next + area u * area u
        = u.here.square * u.next.square := by
      simp only [area, dot, det, square]; grind
    rw [ha] at i1
    rw [e0, e1] at i1
    grind
  rcases factor_zero hd with hd | hd
  · left
    exact ⟨e0, e1, by grind, ha⟩
  · right
    refine ⟨?_, ?_, ?_, ?_⟩
    · show v.here.square = u.next.square
      rw [e0, e2]
    · rw [step_next_square g h1, e1, e2]
    · rw [step_dot g h1]; grind
    · rw [step_area]; exact ha

/-- On a rectangle that is no square every equal part of the
step does the same as the whole step, up to a turn, and the number of parts is odd. -/
-- Modern dependency score: 15/15 (M=15, H=0; transitive project theorems/axioms).
theorem part_exchanges_sides [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] {g : Place K → K}
    (even : ∀ p, g p.opposite = g p)
    (one : ∀ p q, g p = 0 → g q = 0 → p.square = q.square)
    {l : K} (hl : l ≠ 0) {N : Nat} {R : State K → State K} (h : CentralPart g l N R)
    {u : State K} (hu : area u = l) (h0 : g u.here = 0) (h1 : g u.next = 0)
    (hd : u.here.dot u.next ≠ 0) : SameShape (R u) (step g u) ∧ N % 2 = 1 := by
  have hs : area (step g u) = l := (step_area g u).trans hu
  have hR : area (R u) = l := h.keeps u hu
  have differ : ¬ SameShape (step g u) u := by
    intro k
    have := k.dot
    rw [step_dot g h1] at this
    apply hd
    grind
  have areas : ∀ n v, area v = l → area (parts R n v) = l := by
    intro n
    induction n with
    | zero => intro v hv; exact hv
    | succ n ih => intro v hv; exact ih (R v) (h.keeps v hv)
  have alike : ∀ n v w, area v = l → area w = l → SameShape v w →
      SameShape (parts R n v) (parts R n w) := by
    intro n
    induction n with
    | zero => intro v w _ _ k; exact k
    | succ n ih =>
        intro v w hv hw k
        exact ih (R v) (R w) (h.keeps v hv) (h.keeps w hw) (h.turns v w hv hw k)
  obtain ⟨k0, k1⟩ := h.keeps_rectangles even hl hu h0 h1
  have first : SameShape (R u) (step g u) := by
    rcases two_states g one (hR.trans hu.symm) h0 h1 k0 k1 with k | k
    · exfalso
      have stay : ∀ n, SameShape (parts R n u) u := by
        intro n
        induction n with
        | zero => exact SameShape.refl u
        | succ n ih => exact (alike n (R u) u hR hu k).trans ih
      have := stay N
      rw [h.makes u hu] at this
      exact differ this
    · exact k
  have second : SameShape (R (R u)) u := by
    have k := h.turns (R u) (step g u) hR hs first
    rw [h.commutes hu] at k
    have k' : SameShape (step g (R u)) (step g (step g u)) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact first.next
      · rw [step_next_square g k1, step_next_square g (u := step g u) ?_]
        · exact first.here
        · have := (rectangle_two g even h0 h1)
          have e : (step g u).next = u.here.opposite := congrArg State.here this
          rw [e, even, h0]
      · rw [step_dot g k1, step_dot g (u := step g u) ?_, first.dot]
        have := (rectangle_two g even h0 h1)
        have e : (step g u).next = u.here.opposite := congrArg State.here this
        rw [e, even, h0]
      · rw [step_area, step_area, first.area]
    refine k.trans (k'.trans ?_)
    rw [rectangle_two g even h0 h1]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [square, dot, opposite, area, det] <;> grind
  refine ⟨first, ?_⟩
  have pairs : ∀ m, SameShape (parts R (2 * m) u) u := by
    intro m
    induction m with
    | zero => exact SameShape.refl u
    | succ m ih =>
        have e : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
        rw [e]
        show SameShape (parts R (2 * m) (R (R u))) u
        exact (alike (2 * m) (R (R u)) u (h.keeps _ hR) hu second).trans ih
  rcases Nat.mod_two_eq_zero_or_one N with hN | hN
  · exfalso
    have e : N = 2 * (N / 2) := by omega
    have := pairs (N / 2)
    rw [← e, h.makes u hu] at this
    exact differ this
  · exact hN

/-- Newton's step is not the double of a motion that keeps the areas and respects turns. -/
-- Modern dependency score: 16/16 (M=16, H=0; transitive project theorems/axioms).
theorem no_half [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
    {g : Place K → K} (even : ∀ p, g p.opposite = g p)
    (one : ∀ p q, g p = 0 → g q = 0 → p.square = q.square) {u : State K}
    (ha : area u ≠ 0) (h0 : g u.here = 0) (h1 : g u.next = 0)
    (hd : u.here.dot u.next ≠ 0) (R : State K → State K) : ¬ CentralPart g (area u) 2 R := by
  intro h
  have := (part_exchanges_sides even one ha h rfl h0 h1 hd).2
  omega

/-! ### An example with whole numbers -/

/-- The push factor `2 - τ² f(r)/r` for the attraction `f = k/r³` with `τ² k = 1250`. -/
def cubeFactor (p : Place Rat) : Rat := 2 - 1250 / (p.square * p.square)

/-- From `(5,0)` to `(3,4)`: the short side of a rectangle in the circle of radius five. -/
def shortSide : State Rat := ⟨⟨5, 0⟩, ⟨3, 4⟩⟩

example : (step cubeFactor shortSide).next = ⟨-5, 0⟩ := by decide +kernel
example : step cubeFactor (step cubeFactor (step cubeFactor (step cubeFactor shortSide)))
    = shortSide := by
  apply State.ext' <;> decide +kernel

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem square_nonneg (p : Place Rat) : 0 ≤ p.square := by
  have sq : ∀ a : Rat, 0 ≤ a * a := by
    intro a
    rcases Rat.le_total (a := 0) (b := a) with h | h
    · exact Rat.mul_nonneg h h
    · have h1 : 0 ≤ -a := by grind
      have h2 := Rat.mul_nonneg h1 h1
      grind
  exact Rat.add_nonneg (sq p.x) (sq p.y)

-- Modern dependency score: 2/2 (M=2, H=0; transitive project theorems/axioms).
theorem cubeFactor_zero {p : Place Rat} (h : cubeFactor p = 0) : p.square = 25 := by
  have hp := square_nonneg p
  unfold cubeFactor at h
  generalize p.square = s at h hp
  by_cases hs : s = 0
  · subst hs
    revert h
    decide +kernel
  · have h1 : (s - 25) * (s + 25) = 0 := by grind
    rcases factor_zero h1 with h2 | h2
    · grind
    · grind

-- Modern dependency score: 19/19 (M=19, H=0; transitive project theorems/axioms).
theorem no_half_of_the_cube (R : State Rat → State Rat) : ¬ CentralPart cubeFactor 20 2 R := by
  have e : area shortSide = 20 := by decide +kernel
  rw [← e]
  apply no_half
  · intro p
    have : p.opposite.square = p.square := by
      simp only [Place.opposite, Place.square, Place.dot]; grind
    simp only [cubeFactor, this]
  · intro p q hp hq
    rw [cubeFactor_zero hp, cubeFactor_zero hq]
  all_goals decide +kernel

/-! ### Uniform fields -/

/-- One step of a uniform field `x` with the potential `½ m x² + ¼ l x⁴`, pushed at equal
intervals with the square `t`.  A state consists of two successive values. -/
def fieldStep (t m l : Rat) (u : Rat × Rat) : Rat × Rat :=
  (u.2, 2 * u.2 - t * (m * u.2 + l * (u.2 * u.2 * u.2)) - u.1)

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem fieldStep_injective (t m l : Rat) {u v : Rat × Rat}
    (h : fieldStep t m l u = fieldStep t m l v) : u = v := by
  have h1 : u.2 = v.2 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [fieldStep] at h2
  rw [h1] at h2
  exact Prod.ext (by grind) h1

/-- The uniform states that return after two steps are rest and one pair `x`, `-x`. -/
-- Modern dependency score: 1/1 (M=1, H=0; transitive project theorems/axioms).
theorem field_returns {t m l : Rat} (ht : 0 < t) (hm : 0 ≤ m) (hl : 0 < l) {u : Rat × Rat}
    (h : fieldStep t m l (fieldStep t m l u) = u) :
    u = (0, 0) ∨ (u.2 = -u.1 ∧ t * (m + l * (u.1 * u.1)) = 4) := by
  rcases u with ⟨x, y⟩
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [fieldStep] at h1 h2
  rw [h1] at h2
  have sum : t * ((x + y) * (m + l * (x * x - x * y + y * y))) = 0 := by grind
  have sq : ∀ a : Rat, 0 ≤ a * a := by
    intro a
    rcases Rat.le_total (a := 0) (b := a) with h | h
    · exact Rat.mul_nonneg h h
    · have h1 : 0 ≤ -a := by grind
      have h2 := Rat.mul_nonneg h1 h1
      grind
  rcases factor_zero sum with ht0 | hs
  · exact absurd ht0 (by grind)
  · by_cases hxy : x + y = 0
    · have hy : y = -x := by grind
      subst hy
      by_cases hx : x = 0
      · left
        subst hx
        simp
      · right
        refine ⟨rfl, ?_⟩
        have : x * (4 - t * (m + l * (x * x))) = 0 := by grind
        rcases factor_zero this with h0 | h0
        · exact absurd h0 hx
        · show t * (m + l * (x * x)) = 4
          grind
    · exfalso
      have h3 := (factor_zero hs).resolve_left hxy
      have q1 := sq (x - y)
      have q2 := sq x
      have q3 := sq y
      have q4 : 0 ≤ x * x - x * y + y * y := by grind
      have q5 := Rat.mul_nonneg (Rat.le_of_lt hl) q4
      have q6 : l * (x * x - x * y + y * y) = 0 := by grind
      have q7 := (factor_zero q6).resolve_left (by grind)
      have q8 : x * x = 0 := by grind
      have q9 : y * y = 0 := by grind
      have x0 : x = 0 := by rcases factor_zero q8 with h | h <;> exact h
      have y0 : y = 0 := by rcases factor_zero q9 with h | h <;> exact h
      apply hxy
      rw [x0, y0]
      grind

/-- Every equal part of the step that keeps uniform fields uniform exchanges the pair, and
the number of parts is odd.  So the step has no half of this kind. -/
-- Modern dependency score: 4/4 (M=4, H=0; transitive project theorems/axioms).
theorem field_part_exchanges {t m l : Rat} (ht : 0 < t) (hm : 0 ≤ m) (hl : 0 < l)
    {R : Rat × Rat → Rat × Rat} {N : Nat} (h : ∀ u, parts R N u = fieldStep t m l u)
    {x : Rat} (hx : x ≠ 0) (h4 : t * (m + l * (x * x)) = 4) :
    R (x, -x) = (-x, x) ∧ R (-x, x) = (x, -x) ∧ N % 2 = 1 := by
  have s1 : fieldStep t m l (x, -x) = (-x, x) := by
    simp only [fieldStep, Prod.mk.injEq, true_and]
    grind
  have s2 : fieldStep t m l (-x, x) = (x, -x) := by
    simp only [fieldStep, Prod.mk.injEq, true_and]
    grind
  have s0 : fieldStep t m l (0, 0) = (0, 0) := by
    simp only [fieldStep, Prod.mk.injEq, true_and]
    grind
  have differ : ((x, -x) : Rat × Rat) ≠ (-x, x) := by
    intro e
    have := congrArg Prod.fst e
    simp only at this
    apply hx
    grind
  have comm : ∀ u, R (fieldStep t m l u) = fieldStep t m l (R u) := by
    intro u
    rw [← h u, ← h (R u), parts_comm]
  have pos : N ≠ 0 := by
    intro e
    have := h (x, -x)
    rw [e, s1] at this
    exact differ this
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero pos
  have inj : ∀ u v, R u = R v → u = v := by
    intro u v e
    apply fieldStep_injective t m l
    rw [← h u, ← h v, hn]
    show parts R n (R u) = parts R n (R v)
    rw [e]
  have keeps : ∀ k u, R u = u → parts R k u = u := by
    intro k u e
    induction k with
    | zero => rfl
    | succ k ih =>
        show parts R k (R u) = u
        rw [e]; exact ih
  have back : fieldStep t m l (fieldStep t m l (R (x, -x))) = R (x, -x) := by
    rw [← comm, ← comm, s1, s2]
  have first : R (x, -x) = (-x, x) := by
    rcases field_returns ht hm hl back with e | ⟨e1, e2⟩
    · exfalso
      have e' : R (-x, x) = (0, 0) := by rw [← s1, comm, e, s0]
      exact differ (inj _ _ (e.trans e'.symm))
    · have e3 : (t * l) * (((R (x, -x)).1 - x) * ((R (x, -x)).1 + x)) = 0 := by grind
      have tl : t * l ≠ 0 := by
        intro e
        rcases factor_zero e with e | e <;> grind
      rcases factor_zero ((factor_zero e3).resolve_left tl) with e4 | e4
      · exfalso
        have : R (x, -x) = (x, -x) := Prod.ext (by grind) (by rw [e1]; grind)
        have := keeps N _ this
        rw [h, s1] at this
        exact differ this.symm
      · refine Prod.ext (by show (R (x, -x)).1 = -x; grind) ?_
        rw [e1]
        show -(R (x, -x)).1 = x
        grind
  have second : R (-x, x) = (x, -x) := by
    rw [← s1, comm, first, s2]
  refine ⟨first, second, ?_⟩
  have even : ∀ k, parts R (2 * k) (x, -x) = (x, -x) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        have e : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
        rw [e]
        show parts R (2 * k) (R (R (x, -x))) = (x, -x)
        rw [first, second, ih]
  rcases Nat.mod_two_eq_zero_or_one N with hN | hN
  · exfalso
    have e : N = 2 * (N / 2) := by omega
    have := even (N / 2)
    rw [← e, h, s1] at this
    exact differ this.symm
  · exact hN

/-- The potential `¼ x⁴` with the interval two has the pair `1`, `-1`. -/
example (R : Rat × Rat → Rat × Rat) : ¬ ∀ u, parts R 2 u = fieldStep 4 0 1 u := by
  intro h
  have := (field_part_exchanges (by decide +kernel) (by decide +kernel) (by decide +kernel) h
    (x := 1) (by decide +kernel) (by decide +kernel)).2.2
  omega

/-! ### Possibilities -/

/-- What can be reached from a state by `n` parts, if a part only says what is possible. -/
inductive Leads {α : Type} (r : α → α → Prop) : Nat → α → α → Prop
  | rest (u : α) : Leads r 0 u u
  | part {n : Nat} {u v w : α} : r u v → Leads r n v w → Leads r (n + 1) u w

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem Leads.one_more {α : Type} {r : α → α → Prop} {n : Nat} {u v w : α}
    (h : Leads r n u v) (k : r v w) : Leads r (n + 1) u w := by
  induction h with
  | rest u => exact .part k (.rest w)
  | part h1 _ ih => exact .part h1 (ih k)

/-- If a part leaves several states possible, and the parts together give an invertible
step with certainty, then a part leaves only one state possible. -/
-- Modern dependency score: 1/1 (M=1, H=0; transitive project theorems/axioms).
theorem possibilities_are_motions {α : Type} {r : α → α → Prop} {S : α → α}
    (injective : ∀ u v, S u = S v → u = v) (goes_on : ∀ u, ∃ v, r u v) {n : Nat}
    (certain : ∀ u w, Leads r (n + 1) u w → w = S u) {u v w : α} (h : r u v) (k : r u w) :
    v = w := by
  have reach : ∀ (m : Nat) (a : α), ∃ b, Leads r m a b := by
    intro m
    induction m with
    | zero => exact fun a => ⟨a, .rest a⟩
    | succ m ih =>
        intro a
        obtain ⟨b, hb⟩ := goes_on a
        obtain ⟨c, hc⟩ := ih b
        exact ⟨c, .part hb hc⟩
  obtain ⟨a, ha⟩ := reach n v
  obtain ⟨b, hb⟩ := reach n w
  have ea : a = S u := certain u a (.part h ha)
  have eb : b = S u := certain u b (.part k hb)
  obtain ⟨z, hz⟩ := goes_on (S u)
  have e1 : z = S v := certain v z (ha.one_more (by rw [ea]; exact hz))
  have e2 : z = S w := certain w z (hb.one_more (by rw [eb]; exact hz))
  exact injective v w (e1.symm.trans e2)

/-! ### Amplitudes -/

/-- Amplitudes for the two sides, `a₁ + i a₂` and `b₁ + i b₂`. -/
structure Amplitudes (K : Type) where
  a₁ : K
  a₂ : K
  b₁ : K
  b₂ : K

/-- `a ↦ ½[(1+i)a + (1-i)b]`, `b ↦ ½[(1-i)a + (1+i)b]`. -/
def halfExchange [Lean.Grind.Field K] (z : Amplitudes K) : Amplitudes K :=
  ⟨(z.a₁ - z.a₂ + z.b₁ + z.b₂) / 2, (z.a₁ + z.a₂ - z.b₁ + z.b₂) / 2,
   (z.a₁ + z.a₂ + z.b₁ - z.b₂) / 2, (z.a₂ - z.a₁ + z.b₁ + z.b₂) / 2⟩

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem halfExchange_twice [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0] (z : Amplitudes K) :
    halfExchange (halfExchange z) = ⟨z.b₁, z.b₂, z.a₁, z.a₂⟩ := by
  simp only [halfExchange, Amplitudes.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem halfExchange_keeps_weight [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
    (z : Amplitudes K) :
    (halfExchange z).a₁ * (halfExchange z).a₁ + (halfExchange z).a₂ * (halfExchange z).a₂
      + (halfExchange z).b₁ * (halfExchange z).b₁ + (halfExchange z).b₂ * (halfExchange z).b₂
      = z.a₁ * z.a₁ + z.a₂ * z.a₂ + z.b₁ * z.b₁ + z.b₂ * z.b₂ := by
  simp only [halfExchange]
  grind

end NewtonLimitDynamics.Diagnostic.PolygonHalf
