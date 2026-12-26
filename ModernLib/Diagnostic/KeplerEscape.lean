/-!
Modern diagnostic for https://github.com/arivero/newtonlean/issues/10 .
The starting intervals and sign targets come from that question. This is
a rational replay with outward rounding, a proof of enclosure for every
rational start in either box, and an invariant for the remaining kicks.
See research/KeplerEscape.md for the real incoming comparison and the
limits. Those parts are separate mathematical arguments. No historical
source or priority is claimed.
-/

namespace NewtonLimitDynamics.Diagnostic.KeplerEscape

structure Pair where
  x : Rat
  d : Rat

def kick (x : Rat) : Rat := if 0 < x then -(x*x)⁻¹ else (x*x)⁻¹

def step (p : Pair) : Pair :=
  let v := p.d + kick p.x
  ⟨p.x + v, v⟩

def Between (a p b : Pair) : Prop :=
  a.x ≤ p.x ∧ p.x ≤ b.x ∧ a.d ≤ p.d ∧ p.d ≤ b.d

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem reciprocal {x y : Rat} (h : 0 < x) (le : x ≤ y) : y⁻¹ ≤ x⁻¹ := by
  have g : 0 < y := by grind
  have a := Rat.inv_pos.mpr h
  have b := Rat.inv_pos.mpr g
  have s := Rat.mul_le_mul_of_nonneg_right le (Rat.le_of_lt (Rat.mul_pos a b))
  have i := Rat.mul_inv_cancel x (by grind)
  have j := Rat.mul_inv_cancel y (by grind)
  rw [← Rat.mul_assoc, i, Rat.one_mul, Rat.mul_comm x⁻¹ y⁻¹, ← Rat.mul_assoc, j, Rat.one_mul] at s
  exact s

-- Modern dependency score: 1/1 (M=1, H=0; transitive project theorems/axioms).
theorem kick_mono {x y : Rat} (le : x ≤ y) (sign : 0 < x ∨ y < 0) : kick x ≤ kick y := by
  unfold kick
  rcases sign with a | b
  · have c : 0 < y := by grind
    have d := Rat.mul_le_mul_of_nonneg_left le (Rat.le_of_lt a)
    have e := Rat.mul_le_mul_of_nonneg_right le (Rat.le_of_lt c)
    have f := reciprocal (Rat.mul_pos a a) (Rat.le_trans d e)
    grind
  · have c : 0 < -y := by grind
    have d : 0 < -x := by grind
    have h := Rat.neg_le_neg le
    have u := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt c)
    have v := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt d)
    have eq : (-y)*(-y) = y*y := by grind
    have eq' : (-x)*(-x) = x*x := by grind
    have f := reciprocal (Rat.mul_pos c c) (Rat.le_trans u v)
    rw [eq, eq'] at f
    grind

def down (v : Rat) : Rat := ((10000000000*v).floor : Rat)/10000000000
def up (v : Rat) : Rat := ((10000000000*v).ceil : Rat)/10000000000

def advance (round : Rat → Rat) (p : Pair) : Pair :=
  let v := round (p.d + kick p.x)
  ⟨p.x + v, v⟩

-- Modern dependency score: 2/2 (M=2, H=0; transitive project theorems/axioms).
theorem encloses {p a b : Pair} (h : Between a p b) (sign : 0 < a.x ∨ b.x < 0) :
    p.x ≠ 0 ∧ Between (advance down a) (step p) (advance up b) := by
  obtain ⟨al, bu, dl, du⟩ := h
  have lo := kick_mono al (by grind)
  have hi := kick_mono bu (by grind)
  have left := Rat.floor_le (10000000000*(a.d + kick a.x))
  have right := Rat.le_ceil (x := 10000000000*(b.d + kick b.x))
  simp only [Between, advance, down, up, step]
  grind

def path (p : Pair) : Nat → Pair
  | 0 => p
  | n+1 => step (path p n)

def Safe (p : Pair) (n : Nat) := ∀ j, j ≤ n → (path p j).x ≠ 0

def check (done : Pair → Pair → Bool) : Nat → Pair → Pair → Bool
  | 0, a, b => done a b
  | n+1, a, b => decide (0 < a.x ∨ b.x < 0) &&
      check done n (advance down a) (advance up b)

-- Modern dependency score: 3/3 (M=3, H=0; transitive project theorems/axioms).
theorem replay {done : Pair → Pair → Bool} {n : Nat} {p a b : Pair}
    (pass : check done n a b = true) (h : Between a p b) :
    (∀ j, j < n → (path p j).x ≠ 0) ∧
    ∃ lo hi, Between lo (path p n) hi ∧ done lo hi = true := by
  induction n generalizing p a b with
  | zero => exact ⟨by intros; omega, a, b, h, pass⟩
  | succ n ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at pass
    obtain ⟨nz, box⟩ := encloses h pass.1
    obtain ⟨safe, last⟩ := ih pass.2 box
    have shift : ∀ i, path p (i+1) = path (step p) i := by
      intro i
      induction i with
      | zero => rfl
      | succ i hyp => rw [path, hyp]; rfl
    refine ⟨?_, by rw [shift]; exact last⟩
    intro j hj
    cases j with
    | zero => exact nz
    | succ i => rw [shift]; exact safe i (by omega)

def evenLow : Pair := ⟨12204930/1000000, -401520/1000000⟩
def evenHigh : Pair := ⟨12206795/1000000, -401402/1000000⟩
def oddLow : Pair := ⟨12406501/1000000, -398323/1000000⟩
def oddHigh : Pair := ⟨12408307/1000000, -398211/1000000⟩

/-- Lower numerators for three cube roots at s, with a common denominator 10¹². -/
structure Row where
  a : Rat
  b : Rat
  c : Rat

def unit : Rat := 1/1000000000000

def brackets (m z : Rat) : Bool :=
  let v := m*unit
  let w := v+unit
  decide (0 < v ∧ v*v*v < z ∧ z < w*w*w)

def rowOK (s : Rat) (r : Row) : Bool :=
  let s4 := s*s*s*s
  brackets r.a (9/(2*s)) && brackets r.b (1/s4) &&
    brackets r.c (9*s4/(2*15*15*15*2000*2000*2000*2000*2000))

/-- Bounds for F(s)-λ B(s) and its difference, with 0 ≤ λ ≤ 1.
The upper barrier adds W(s)/10. The difference of B is taken before
maximizing over λ. -/
def entry (s : Rat) (r q : Row) (lo hi : Pair) : Bool :=
  let f := (s+1/15)*r.a*unit
  let g := (s+1/15)*(r.a+1)*unit
  let nextF := (s+1+1/15)*q.a*unit
  let nextG := (s+1+1/15)*(q.a+1)*unit
  rowOK s r && rowOK (s+1) q &&
    decide (lo.x ≤ f - (r.c+1)*unit ∧ g + (r.b+1)*unit/10 ≤ hi.x ∧
      lo.d ≤ f-nextG ∧
      g-nextF + (r.b+1-q.b)*unit/10 + (q.c+1-r.c)*unit ≤ hi.d)

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem even_entry : entry 20
    ⟨608220199557,18420157493,18820720⟩ ⟨598408480588,17260005920,20085777⟩
    evenLow evenHigh = true := by decide +kernel

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem odd_entry : entry (41/2)
    ⟨603234563846,17823576394,19450677⟩ ⟨593733223344,16726897159,20725938⟩
    oddLow oddHigh = true := by decide +kernel

def evenEnd (a b : Pair) : Bool := decide (b.x < -4 ∧ b.d < -9/2 ∧ -5 < a.d)
def oddEnd (a b : Pair) : Bool := decide (19/10 < a.x ∧ 12/5 < a.d ∧ b.d < 29/10)

set_option maxHeartbeats 4000000 in
-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem even_certificate : check evenEnd 21 evenLow evenHigh = true := by decide +kernel

set_option maxHeartbeats 4000000 in
-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem odd_certificate : check oddEnd 22 oddLow oddHigh = true := by decide +kernel

/-- Reserve enough speed to pay for every future kick. -/
def Out (w r d : Rat) : Prop := 0 < r ∧ w + (r*r)⁻¹ + (r*w)⁻¹ < d

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem loss {r y w : Rat} (hr : 0 < r) (hw : 0 < w) (hy : r+w ≤ y) :
    (y*y)⁻¹ + (y*w)⁻¹ ≤ (r*w)⁻¹ := by
  have yp : 0 < y := by grind
  have rr := Rat.mul_pos hr hw
  have yy := Rat.mul_pos yp yp
  have yw := Rat.mul_pos yp hw
  have g : 0 ≤ y-r-w := by grind
  have a := Rat.mul_nonneg g (Rat.le_of_lt yp)
  have b := Rat.mul_pos (show 0 < y-r by grind) hw
  have pos : 0 ≤ (y-r-w)*y+(y-r)*w := by grind
  have den := Rat.mul_pos rr yy
  have nonneg := Rat.mul_nonneg pos (Rat.le_of_lt (Rat.inv_pos.mpr den))
  have eq : ((y-r-w)*y+(y-r)*w)*((r*w)*(y*y))⁻¹ =
      (r*w)⁻¹ - (y*y)⁻¹ - (y*w)⁻¹ := by grind
  rw [eq] at nonneg
  grind

-- Modern dependency score: 1/1 (M=1, H=0; transitive project theorems/axioms).
theorem out_next {r d w : Rat} (hw : 0 < w) (h : Out w r d) :
    w < d - (r*r)⁻¹ ∧ Out w (r + (d - (r*r)⁻¹)) (d - (r*r)⁻¹) := by
  obtain ⟨hr, hd⟩ := h
  have a := Rat.inv_pos.mpr (Rat.mul_pos hr hw)
  have lo : w < d - (r*r)⁻¹ := by grind
  have tail := loss hr hw (show r+w ≤ r + (d - (r*r)⁻¹) by grind)
  exact ⟨lo, by unfold Out; grind⟩

-- Modern dependency score: 1/1 (M=1, H=0; transitive project theorems/axioms).
theorem start {a w v r d : Rat} (ha : 0 < a) (hw : 0 < w)
    (test : w + (a*a)⁻¹ + (a*w)⁻¹ ≤ v) (hr : a < r) (hd : v < d) :
    Out w r d := by
  have hp : 0 < r := by grind
  have l : a ≤ r := by grind
  have i := Rat.mul_le_mul_of_nonneg_left l (Rat.le_of_lt ha)
  have j := Rat.mul_le_mul_of_nonneg_right l (Rat.le_of_lt hp)
  have k := reciprocal (Rat.mul_pos ha ha) (Rat.le_trans i j)
  have z := reciprocal (Rat.mul_pos ha hw) (Rat.mul_le_mul_of_nonneg_right l (Rat.le_of_lt hw))
  exact ⟨hp, by grind⟩

def Escaping (p : Pair) (n : Nat) (w : Rat) (neg : Bool) : Prop :=
  let q := path p n
  Safe p n ∧ if neg then Out w (-q.x) (-q.d) else Out w q.x q.d

-- Modern dependency score: 2/2 (M=2, H=0; transitive project theorems/axioms).
theorem outward {p : Pair} {n : Nat} {w : Rat} {neg : Bool}
    (hw : 0 < w) (h : Escaping p n w neg) : Escaping p (n+1) w neg := by
  obtain ⟨safe, out⟩ := h
  have nxt : let q := path p (n+1)
             if neg then Out w (-q.x) (-q.d) else Out w q.x q.d := by
    cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte] at out ⊢
    · have hp := out.1
      have hh := (out_next hw out).2
      simp only [path, step, kick, hp, ↓reduceIte]
      have e1 : ∀ a b : Rat, a + -b = a - b := by intro a b; grind
      rw [e1]
      exact hh
    · have hp : ¬ 0 < (path p n).x := by have := out.1; grind
      have hh := (out_next hw out).2
      simp only [path, step, kick, hp, ↓reduceIte]
      rw [show -(path p n).x * -(path p n).x = (path p n).x * (path p n).x by grind] at hh
      rw [show ∀ x d a : Rat, -(x + (d + a)) = -x + (-d - a) by intro x d a; grind,
        show ∀ d a : Rat, -(d + a) = -d - a by intro d a; grind]
      exact hh
  refine ⟨?_, nxt⟩
  intro j hj
  by_cases e : j = n+1
  · subst j
    cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte, Out] at nxt <;> grind
  · exact safe j (by omega)

-- Modern dependency score: 9/9 (M=9, H=0; transitive project theorems/axioms).
theorem even_escape {p : Pair} (h : Between evenLow p evenHigh) (i : Nat) :
    Escaping p (21+i) 4 true := by
  induction i with
  | succ i ih => exact outward (by decide) ih
  | zero =>
    obtain ⟨safe, a, b, box, pass⟩ := replay even_certificate h
    simp only [evenEnd, decide_eq_true_eq] at pass
    unfold Between at box
    have r : 4 < -(path p 21).x := by grind
    have d : 9/2 < -(path p 21).d := by grind
    refine ⟨?_, start (by decide) (by decide) (by decide +kernel) r d⟩
    intro j hj
    by_cases e : j = 21
    · subst j; grind
    · exact safe j (by omega)

-- Modern dependency score: 9/9 (M=9, H=0; transitive project theorems/axioms).
theorem odd_escape {p : Pair} (h : Between oddLow p oddHigh) (i : Nat) :
    Escaping p (22+i) 1 false := by
  induction i with
  | succ i ih => exact outward (by decide) ih
  | zero =>
    obtain ⟨safe, a, b, box, pass⟩ := replay odd_certificate h
    simp only [oddEnd, decide_eq_true_eq] at pass
    unfold Between at box
    have r : 19/10 < (path p 22).x := by grind
    have d : 12/5 < (path p 22).d := by grind
    refine ⟨?_, start (by decide +kernel) (by decide) (by decide +kernel) r d⟩
    intro j hj
    by_cases e : j = 22
    · subst j; grind
    · exact safe j (by omega)

end NewtonLimitDynamics.Diagnostic.KeplerEscape
