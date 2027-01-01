import ModernLib.Polygon.ChordAction
import ModernLib.Foundation.Polygon.MatchedRegion
import ModernLib.Foundation.Polygon.SquareContentValues

/-!
# Kinetic-action covers of simultaneous connectors

Modern project derivation (OpenAI Codex, 1 January 2027). This is the
finite polygon version of the estimate in research/KeplerMatchedArea.md,
“How much uniformity is needed?”. Each cell may use two different lists
of chords. The membership premise locates the two paths on their closed
polygonal traces. The coordinate bounds, cover and budget are conclusions.
No force law, comparison between velocities or global speed cap is used.
-/

namespace NewtonLimitDynamics.Polygon.ChordAction
open NewtonLimitDynamics
open TimeSubdivision PositionValues CompletionGeometry SquareOuterContent

/-- All rational points of all chords, including their endpoints. -/
def OnPath (p : Vec) : List Chord → Vec → Prop
  | [], x => x = p
  | c :: cs, x =>
    (∃ t : Rat, 0 ≤ t ∧ t ≤ 1 ∧ x = add p (scale t c.d)) ∨ OnPath (add p c.d) cs x

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
private theorem partial_bound {t : Rat} (h : 0 ≤ t) (u : t ≤ 1) (x : Rat) :
    (t*x).abs ≤ x.abs := by
  have up := Rat.mul_le_mul_of_nonneg_right u (Rat.abs_nonneg (x := x))
  have a : -x.abs ≤ x ∧ x ≤ x.abs := by unfold Rat.abs; split <;> grind
  have l := Rat.mul_le_mul_of_nonneg_left a.1 h
  have r := Rat.mul_le_mul_of_nonneg_left a.2 h
  unfold Rat.abs at *
  grind

-- Modern dependency score: 1/1 (M=1, H=0; transitive project theorems/axioms).
private theorem via_vertex (x p d v : Rat) (h : (x-(p+d)).abs ≤ v) :
    (x-p).abs ≤ d.abs + v := by
  have := triangle d (x-(p+d))
  rw [show d+(x-(p+d)) = x-p by grind] at this
  grind

-- Modern dependency score: 5/5 (M=5, H=0; transitive project theorems/axioms).
theorem onPath_bounds {p x : Vec} {cs : List Chord} (hx : OnPath p cs x) :
    (x.1-p.1).abs ≤ (variation cs).1 ∧ (x.2-p.2).abs ≤ (variation cs).2 := by
  induction cs generalizing p with
  | nil =>
    change x = p at hx
    subst x
    simp only [variation, Diagnostic.UnitOfAction.total]
    grind
  | cons c cs ih =>
    rw [OnPath] at hx
    change _ ≤ c.d.1.abs + (variation cs).1 ∧ _ ≤ c.d.2.abs + (variation cs).2
    rcases hx with ⟨t,ht,hu,rfl⟩ | rest
    · have h₁ := partial_bound ht hu c.d.1
      have h₂ := partial_bound ht hu c.d.2
      have h := variation_nonneg cs
      simp only [add, scale]
      rw [show p.1 + t*c.d.1 - p.1 = t*c.d.1 by grind,
          show p.2 + t*c.d.2 - p.2 = t*c.d.2 by grind]
      grind
    · have ⟨a,b⟩ := ih rest
      exact ⟨via_vertex _ _ _ _ a, via_vertex _ _ _ _ b⟩

def point (p : Vec) : Point := (Fraction.ofRat p.1, Fraction.ofRat p.2)

def Trace (p : Vec) (cs : List Chord) : PositionValue → Prop :=
  Closure (fun x => ∃ y, OnPath p cs y ∧ x = embedPosition (point y))

/-- The two start points need not agree. -/
structure Block where
  p : Vec
  q : Vec
  left : List Chord
  right : List Chord

namespace Block

def gapSq (b : Block) : Rat := sq (sub b.q b.p)
def combinedCost (b : Block) : Rat := cost b.left + cost b.right

def Fits (b : Block) (δ : Rat) : Prop := elapsed b.left ≤ δ ∧ elapsed b.right ≤ δ

def Contains (b : Block) (x y : PositionValue) : Prop :=
  Trace b.p b.left x ∧ Trace b.q b.right y

/-- Centre the square at the first start. Take the larger of the two
coordinate excursions on each path, including the actual start offset. -/
def radius (b : Block) : Rat :=
  max (max (variation b.left).1 (variation b.left).2)
      (max ((b.q.1-b.p.1).abs + (variation b.right).1)
           ((b.q.2-b.p.2).abs + (variation b.right).2))

-- Modern dependency score: 2/2 (M=2, H=0; transitive project theorems/axioms).
theorem radius_nonneg (b : Block) : 0 ≤ b.radius := by
  have := variation_nonneg b.left
  unfold radius
  grind

def square (b : Block) : Square :=
  ⟨point b.p, ⟨Fraction.ofRat b.radius, (Fraction.nonnegative_iff_toRat _).mpr
    (by rw [Fraction.toRat_ofRat]; exact radius_nonneg b)⟩⟩

-- Modern dependency score: 34/84 (M=34, H=50; transitive project theorems/axioms).
private theorem embed_square (b : Block) (x : Vec)
    (hx : (x.1-b.p.1).abs ≤ b.radius) (hy : (x.2-b.p.2).abs ≤ b.radius) :
    b.square.Contains (embedPosition (point x)) := by
  apply square_of_rational_coordinate_bounds
  all_goals
    apply (Fraction.le_iff_toRat _ _).mpr
    change (Fraction.add (Fraction.add
      (HarmonicTimeComparison.durationDifference _ _).abs
      (HarmonicTimeComparison.durationDifference _ _).abs)
      (Fraction.add (HarmonicTimeComparison.durationDifference _ _).abs
        (HarmonicTimeComparison.durationDifference _ _).abs)).toRat ≤ _
    simp only [Fraction.toRat_add, Fraction.toRat_abs, Fraction.toRat_durationDifference,
      firstState, secondState, point, square, Fraction.toRat_ofRat]
    grind

-- Modern dependency score: 51/101 (M=51, H=50; transitive project theorems/axioms).
theorem contains_square (b : Block) {x y : PositionValue} (h : b.Contains x y) :
    b.square.Contains x ∧ b.square.Contains y := by
  constructor
  · apply closure_square _ x h.1
    rintro _ ⟨z,hz,rfl⟩
    have := onPath_bounds hz
    apply embed_square <;> unfold radius <;> grind
  · apply closure_square _ y h.2
    rintro _ ⟨z,hz,rfl⟩
    have ⟨a,c⟩ := onPath_bounds hz
    have xgap := triangle (b.q.1-b.p.1) (z.1-b.q.1)
    have ygap := triangle (b.q.2-b.p.2) (z.2-b.q.2)
    rw [show b.q.1-b.p.1+(z.1-b.q.1) = z.1-b.p.1 by grind] at xgap
    rw [show b.q.2-b.p.2+(z.2-b.q.2) = z.2-b.p.2 by grind] at ygap
    apply embed_square <;> unfold radius <;> grind

-- Modern dependency score: 2/2 (M=2, H=0; transitive project theorems/axioms).
private theorem left_square (v : Vec) :
    (max v.1 v.2) ^ 2 ≤ sq v := by
  have hx := sq_nonneg v.1
  have hy := sq_nonneg v.2
  unfold sq
  grind

-- Modern dependency score: 3/3 (M=3, H=0; transitive project theorems/axioms).
private theorem offset_bound (d v : Rat) : (d.abs+v)^2 ≤ 2*(d^2+v^2) := by
  have h := sq_nonneg (d.abs-v)
  rw [← abs_sq d]
  grind

-- Modern dependency score: 5/5 (M=5, H=0; transitive project theorems/axioms).
private theorem shifted_square (d v : Vec) :
    (max (d.1.abs + v.1) (d.2.abs + v.2)) ^ 2 ≤ 2 * (sq d + sq v) := by
  apply Rat.le_trans (left_square (d.1.abs + v.1, d.2.abs + v.2))
  have x := offset_bound d.1 v.1
  have y := offset_bound d.2 v.2
  unfold sq
  grind

-- Modern dependency score: 14/14 (M=14, H=0; transitive project theorems/axioms).
private theorem variation_le {cs : List Chord} {δ : Rat} (h : elapsed cs ≤ δ) :
    sq (variation cs) ≤ δ * cost cs :=
  Rat.le_trans (chord_variation_sq_le cs) (Rat.mul_le_mul_of_nonneg_right h (cost_nonneg cs))

-- Modern dependency score: 21/27 (M=21, H=6; transitive project theorems/axioms).
theorem budget (b : Block) {δ : Rat} (h : b.Fits δ) :
    b.square.area.toRat ≤ 8 * b.gapSq + 8 * δ * b.combinedCost := by
  have a := variation_le h.1
  have c := variation_le h.2
  have left := left_square (variation b.left)
  have right := shifted_square (sub b.q b.p) (variation b.right)
  have hδ := Rat.le_trans (elapsed_nonneg b.left) h.1
  have hl := Rat.mul_nonneg hδ (cost_nonneg b.left)
  have hr := Rat.mul_nonneg hδ (cost_nonneg b.right)
  have hg : 0 ≤ sq (sub b.q b.p) := Rat.add_nonneg (sq_nonneg _) (sq_nonneg _)
  simp only [Square.area, squareArea, square, Fraction.toRat_mul, Fraction.toRat_ofInt,
    Fraction.toRat_ofRat, Rat.intCast_ofNat, combinedCost, gapSq]
  unfold radius
  simp only [sub] at *
  grind

/-- In the inscribed case the second trace is just the chord joining
the first trace's endpoints. A constant trace may have no chords. -/
def Inscribed (b : Block) : Prop :=
  b.q = b.p ∧ net b.right = net b.left ∧ b.right.length ≤ 1

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
private theorem single_variation (cs : List Chord) (h : cs.length ≤ 1) :
    variation cs = ((net cs).1.abs, (net cs).2.abs) := by
  match cs with
  | [] => simp [variation, net, Diagnostic.UnitOfAction.total]
  | [_] => simp [variation, net, Diagnostic.UnitOfAction.total, Rat.add_zero]
  | _ :: _ :: _ => simp at h

-- Modern dependency score: 22/28 (M=22, H=6; transitive project theorems/axioms).
theorem inscribed_budget (b : Block) (ins : b.Inscribed) {δ : Rat} (h : elapsed b.left ≤ δ) :
    b.square.area.toRat ≤ 4 * δ * cost b.left := by
  obtain ⟨start,disp,one⟩ := ins
  have hr : b.radius = max (variation b.left).1 (variation b.left).2 := by
    rw [radius, single_variation b.right one, disp, start]
    have := net_bounds b.left
    grind
  have bound := Rat.le_trans (left_square (variation b.left)) (variation_le h)
  simp only [Square.area, squareArea, square, Fraction.toRat_mul, Fraction.toRat_ofInt,
    Fraction.toRat_ofRat, Rat.intCast_ofNat, hr]
  grind

end Block

/-! ## One square per coarse cell, even for regions at a finer level -/

open HarmonicDyadic HarmonicBinaryPrefix BinaryTime CauchyValues
open ConvexValues SquareContentValues

variable {T : Fraction} {hT : 0 ≤ T.num}
variable {P Q : BinaryTime T hT → PositionValue}

/-- Every addressed pair lies on the indicated polygonal traces.
Membership is needed also for the last connector and at shared endpoints. -/
def Tracks (P Q : BinaryTime T hT → PositionValue) (m : Nat) (bs : Nat → Block) : Prop :=
  ∀ b : Nat → Bool, (bs (ticks b m)).Contains (P (Quotient.mk _ b)) (Q (Quotient.mk _ b))

-- Modern dependency score: 0/1 (M=0, H=1; transitive project theorems/axioms).
private theorem same_coarse_tick {b c : Nat → Bool} {m n : Nat} (mn : m ≤ n)
    (same : ticks b n = ticks c n) : ticks b m = ticks c m := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    simp [this, ticks]
  | succ n ih =>
    by_cases h : m = n+1
    · exact h ▸ same
    rw [ticks, ticks] at same
    have hb := bit_le_one b n
    have hc := bit_le_one c n
    exact ih (by omega) (by omega)

/-- Construct the variable-radius cover of the existing matched region.
Choose a witness address in each nonempty fine patch. All its other
addresses have the same coarse cell, so taking closure preserves the box. -/
def variableCover {m n : Nat} (mn : m ≤ n) (boxes : Nat → Square)
    (h : ∀ b : Nat → Bool, (boxes (ticks b m)).Contains (P (Quotient.mk _ b)) ∧
      (boxes (ticks b m)).Contains (Q (Quotient.mk _ b))) :
    Cover (MatchedRegion.Region T hT P Q n) where
  count := blocks m
  squares := boxes
  covers := by
    rintro x ⟨k,_,hx⟩
    obtain ⟨_,⟨b,hb,_⟩,_⟩ := hx (Fraction.ofInt 1) (by decide)
    refine ⟨ticks b m, ticks_lt_blocks b m, ?_⟩
    apply closure_square _ x hx
    rintro _ ⟨c,hc,a,ha,rfl⟩
    rw [same_coarse_tick mn (hb.trans hc.symm)]
    have ⟨hp,hq⟩ := h c
    exact convexPosition_square a ha _ _ _ _ hp hq

def matchedCover {m n : Nat} {bs : Nat → Block} (mn : m ≤ n) (h : Tracks P Q m bs) :
    Cover (MatchedRegion.Region T hT P Q n) :=
  variableCover mn (fun k => (bs k).square) fun b => (bs (ticks b m)).contains_square (h b)

def sumCells (bs : Nat → Block) (f : Block → Rat) : Nat → Rat
  | 0 => 0
  | k+1 => sumCells bs f k + f (bs k)

-- Modern dependency score: 22/29 (M=22, H=7; transitive project theorems/axioms).
private theorem sum_bound {bs : Nat → Block} {δ : Rat} (n : Nat)
    (fits : ∀ k, k < n → (bs k).Fits δ) :
    (sumBudget (fun k => (bs k).square) n).toRat ≤
      8 * sumCells bs Block.gapSq n + 8 * δ * sumCells bs Block.combinedCost n := by
  induction n with
  | zero => simp [sumBudget, Fraction.toRat_ofInt, sumCells]; grind
  | succ k ih =>
    have prev := ih fun i hi => fits i (by omega)
    have last := (bs k).budget (fits k (by omega))
    rw [sumBudget, Fraction.toRat_add, sumCells, sumCells]
    grind

/-- The two sums play different roles. Only the combined kinetic cost
is multiplied by the coarse mesh. -/
-- Modern dependency score: 95/181 (M=95, H=86; transitive project theorems/axioms).
theorem matched_budget {m n : Nat} {bs : Nat → Block} (mn : m ≤ n)
    (h : Tracks P Q m bs) {δ : Rat} (fits : ∀ k, k < blocks m → (bs k).Fits δ) :
    (matchedCover mn h).budget.toRat ≤
      8 * sumCells bs Block.gapSq (blocks m) +
      8 * δ * sumCells bs Block.combinedCost (blocks m) :=
  sum_bound (blocks m) fits

/-- Comparing a path to its own chords costs only the first path's
kinetic budget. In particular no start-gap estimate is needed. -/
-- Modern dependency score: 94/180 (M=94, H=86; transitive project theorems/axioms).
theorem inscribed_budget {m n : Nat} {bs : Nat → Block} (mn : m ≤ n)
    (h : Tracks P Q m bs) {δ : Rat}
    (ins : ∀ k, k < blocks m → (bs k).Inscribed ∧ elapsed (bs k).left ≤ δ) :
    (matchedCover mn h).budget.toRat ≤
      4 * δ * sumCells bs (fun b => cost b.left) (blocks m) := by
  suffices bound : ∀ r, r ≤ blocks m →
      (sumBudget (fun k => (bs k).square) r).toRat ≤
        4 * δ * sumCells bs (fun b => cost b.left) r from bound _ (Nat.le_refl _)
  intro r
  induction r with
  | zero => intro; simp [sumBudget, Fraction.toRat_ofInt, sumCells]
  | succ k ih =>
    intro hk
    obtain ⟨a,b⟩ := ins k hk
    have last := (bs k).inscribed_budget a b
    have prev := ih (by omega)
    rw [sumBudget, Fraction.toRat_add, sumCells]
    grind

/-! ## Passing from finite traces to supplied curves

Allow a uniform error η for each path relative to its own polygonal trace.
The finite approximants may depend on η. We exhaust the added square area
at a fixed number of cells before refining the time partition. -/

def NearTracks (P Q : BinaryTime T hT → PositionValue) (m : Nat) (bs : Nat → Block)
    (η : Fraction) : Prop :=
  ∀ b : Nat → Bool, ∃ x y, (bs (ticks b m)).Contains x y ∧
    Within (P (Quotient.mk _ b)).val x.val η ∧ Within (Q (Quotient.mk _ b)).val y.val η

private def enlarge (η : Fraction) (hη : 0 ≤ η.num) (s : Square) : Square :=
  ⟨s.centre, ⟨Fraction.add η s.radius.val, Fraction.nonnegative_add _ _ hη s.radius.property⟩⟩

-- Modern dependency score: 30/70 (M=30, H=40; transitive project theorems/axioms).
private theorem enlarged_contains {x y : PositionValue} {η : Fraction} (hη : 0 ≤ η.num)
    {s : Square} (hy : s.Contains y) (near : Within x.val y.val η) :
    (enlarge η hη s).Contains x :=
  ⟨within_triangle _ _ _ _ _ (firstValue_within _ _ _ near) hy.1,
   within_triangle _ _ _ _ _ (secondValue_within _ _ _ near) hy.2⟩

private def nearCover {m n : Nat} (mn : m ≤ n) {bs : Nat → Block} {η : Fraction}
    (hη : 0 ≤ η.num) (h : NearTracks P Q m bs η) :
    Cover (MatchedRegion.Region T hT P Q n) :=
  variableCover mn (fun k => enlarge η hη (bs k).square) fun b => by
    obtain ⟨x,y,hxy,hp,hq⟩ := h b
    have ⟨a,c⟩ := (bs (ticks b m)).contains_square hxy
    exact ⟨enlarged_contains hη a hp, enlarged_contains hη c hq⟩

-- Modern dependency score: 2/9 (M=2, H=7; transitive project theorems/axioms).
private theorem enlarged_area {η : Fraction} (hη : 0 ≤ η.num) (small : η.toRat ≤ 1)
    (s : Square) :
    (enlarge η hη s).area.toRat ≤ s.area.toRat + η.toRat * (s.area.toRat + 8) := by
  have pos := (Fraction.nonnegative_iff_toRat η).mp hη
  have a := Rat.mul_nonneg pos (sq_nonneg (s.radius.val.toRat - 1))
  have b := Rat.mul_le_mul_of_nonneg_left small pos
  simp only [Square.area, squareArea, enlarge, Fraction.toRat_add, Fraction.toRat_mul,
    Fraction.toRat_ofInt, Rat.intCast_ofNat]
  grind

-- Modern dependency score: 3/10 (M=3, H=7; transitive project theorems/axioms).
private theorem enlarged_budget {η : Fraction} (hη : 0 ≤ η.num) (small : η.toRat ≤ 1)
    (s : Nat → Square) (n : Nat) :
    (sumBudget (fun k => enlarge η hη (s k)) n).toRat ≤
      (sumBudget s n).toRat + η.toRat * ((sumBudget s n).toRat + 8 * (n : Rat)) := by
  induction n with
  | zero => simp [sumBudget, Fraction.toRat_ofInt]; grind
  | succ n ih =>
    have last := enlarged_area hη small (s n)
    simp only [sumBudget, Fraction.toRat_add, Rat.natCast_add, Rat.natCast_ofNat]
    grind

/-- Uniform bounds across arbitrarily accurate approximations at fixed m.
G bounds the sum of squared start gaps, C the sum of both specific costs. -/
def Approximable (P Q : BinaryTime T hT → PositionValue) (m : Nat) (δ G C : Rat) : Prop :=
  ∀ η : Fraction, 0 < η.num → ∃ bs : Nat → Block,
    NearTracks P Q m bs η ∧ (∀ k, k < blocks m → (bs k).Fits δ) ∧
    sumCells bs Block.gapSq (blocks m) ≤ G ∧ sumCells bs Block.combinedCost (blocks m) ≤ C

-- Modern dependency score: 0/3 (M=0, H=3; transitive project theorems/axioms).
private theorem choose_margin (a e : Rat) (he : 0 < e) :
    ∃ η : Fraction, 0 < η.num ∧ η.toRat ≤ 1 ∧ η.toRat * a < e := by
  let d := a.abs + e + 1
  have ha : a ≤ a.abs := by unfold Rat.abs; split <;> grind
  have hd : 0 < d := by have := Rat.abs_nonneg (x := a); unfold d; grind
  have eq : e/d * d = e := Rat.div_mul_cancel (Rat.ne_of_gt hd)
  have pos : 0 < e/d := by rw [← Rat.mul_lt_mul_right hd, eq, Rat.zero_mul]; exact he
  refine ⟨Fraction.ofRat (e/d), (Fraction.positive_iff_toRat _).mpr ?_, ?_, ?_⟩
  · rwa [Fraction.toRat_ofRat]
  · rw [Fraction.toRat_ofRat]
    apply Rat.le_of_mul_le_mul_right _ hd
    rw [eq, Rat.one_mul]
    have := Rat.abs_nonneg (x := a)
    unfold d
    grind
  · rw [Fraction.toRat_ofRat]
    have := Rat.mul_lt_mul_of_pos_left (show a < d by unfold d; grind) pos
    rwa [eq] at this

-- Modern dependency score: 99/187 (M=99, H=88; transitive project theorems/axioms).
theorem cover_with_margin {m n : Nat} (mn : m ≤ n) {δ G C : Rat} (hδ : 0 ≤ δ)
    (h : Approximable P Q m δ G C) (e : Rat) (he : 0 < e) :
    ∃ c : Cover (MatchedRegion.Region T hT P Q n), c.budget.toRat < 8*G + 8*δ*C + e := by
  obtain ⟨η,pos,small,extra⟩ := choose_margin (8*G + 8*δ*C + 8*(blocks m : Rat)) e he
  have hη := Int.le_of_lt pos
  obtain ⟨bs,near,fits,gaps,costs⟩ := h η pos
  have hcost := Rat.mul_le_mul_of_nonneg_left costs hδ
  have base : (sumBudget (fun k => (bs k).square) (blocks m)).toRat ≤ 8*G + 8*δ*C := by
    have := sum_bound (blocks m) fits
    grind
  have enlarged := enlarged_budget hη small (fun k => (bs k).square) (blocks m)
  have mono := Rat.mul_le_mul_of_nonneg_left base ((Fraction.nonnegative_iff_toRat η).mp hη)
  refine ⟨nearCover mn hη near, ?_⟩
  change (sumBudget (fun k => enlarge η hη (bs k).square) (blocks m)).toRat < _
  grind

/-- No loss in the constants for the actual all-cover lower cut. -/
-- Modern dependency score: 100/189 (M=100, H=89; transitive project theorems/axioms).
theorem matched_content_bound {m n : Nat} (mn : m ≤ n) {δ G C : Rat} (hδ : 0 ≤ δ)
    (h : Approximable P Q m δ G C) {q : Fraction}
    (hq : LowerContent (MatchedRegion.Region T hT P Q n) q) :
    q.toRat ≤ 8*G + 8*δ*C := by
  apply Rational.le_of_enlargements
  intro e he
  obtain ⟨c,hc⟩ := cover_with_margin mn hδ h e he
  exact Rat.le_trans ((Fraction.le_iff_toRat _ _).mp (hq c)) (Rat.le_of_lt hc)

/-! ## Fixed coarse samples, then refinement

The start gaps are required to tend to zero only at each fixed coarse
index. No decay rate as the number of cells increases is assumed. -/

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
private theorem gaps_small (bs : Nat → Nat → Block) (r : Nat)
    (agree : ∀ k, k < r → ∀ e : Rat, 0 < e → ∃ N, ∀ n, N ≤ n → (bs n k).gapSq < e)
    (e : Rat) (he : 0 < e) :
    ∃ N, ∀ n, N ≤ n → sumCells (bs n) Block.gapSq r < e := by
  induction r generalizing e with
  | zero => exact ⟨0,fun _ _ => he⟩
  | succ k ih =>
    have pos : 0 < e/2 := by grind
    obtain ⟨N,hN⟩ := ih (fun i hi => agree i (by omega)) (e/2) pos
    obtain ⟨M,hM⟩ := agree k (by omega) (e/2) pos
    refine ⟨N+M, fun n hn => ?_⟩
    have a := hN n (by omega)
    have b := hM n (by omega)
    rw [sumCells]
    grind

-- Modern dependency score: 0/8 (M=0, H=8; transitive project theorems/axioms).
private theorem mesh_small (T : Fraction) (hT : 0 ≤ T.num) (C e : Rat)
    (hc : 0 ≤ C) (he : 0 < e) : ∃ m, (duration T m).toRat * C < e := by
  have pos : 0 < C+1 := by grind
  have heq : e/(C+1) * (C+1) = e := Rat.div_mul_cancel (Rat.ne_of_gt pos)
  have hg : 0 < (Fraction.ofRat (e/(C+1))).num := by
    apply (Fraction.positive_iff_toRat _).mpr
    rw [Fraction.toRat_ofRat, ← Rat.mul_lt_mul_right pos, heq, Rat.zero_mul]
    exact he
  obtain ⟨m,hm⟩ := HarmonicTimeRealization.duration_eventually_small T _ hT hg
  have h := (Fraction.lt_iff_toRat _ _).mp (hm m (Nat.le_refl m))
  rw [Fraction.toRat_ofRat] at h
  have bound := Rat.mul_lt_mul_of_pos_right h pos
  have nonneg := (Fraction.nonnegative_iff_toRat (duration T m)).mp hT
  exact ⟨m, by grind⟩

/-- On each fixed coarse level require arbitrarily small total start error
eventually. The polygonal descriptions of the two curves can be changed
as the tolerance for the traces shrinks. -/
-- Modern dependency score: 116/209 (M=116, H=93; transitive project theorems/axioms).
theorem matched_content_of_approximations
    (p q : Nat → BinaryTime T hT → PositionValue) (C : Rat) (hc : 0 ≤ C)
    (paths : ∀ m, ∀ G : Rat, 0 < G → ∃ N, ∀ n, N ≤ n →
      Approximable (p n) (q n) m (duration T m).toRat G C)
    (eps : Fraction) (heps : 0 < eps.num) :
    ∃ N, ∀ n, N ≤ n →
      ∃ c : Cover (MatchedRegion.Region T hT (p n) (q n) n),
        Fraction.lt c.budget eps ∧
        Within (contentValue _ c).val (embed (scalarState (Fraction.ofInt 0))) eps := by
  have hp := (Fraction.positive_iff_toRat eps).mp heps
  have pos : 0 < eps.toRat / 24 := by grind
  obtain ⟨m,hm⟩ := mesh_small T hT C _ hc pos
  obtain ⟨N,hN⟩ := paths m _ pos
  refine ⟨m+N, fun n hn => ?_⟩
  obtain ⟨c,budget⟩ := cover_with_margin (show m ≤ n by omega)
    ((Fraction.nonnegative_iff_toRat (duration T m)).mp hT) (hN n (by omega))
    (eps.toRat / 3) (by grind)
  have small : Fraction.lt c.budget eps := (Fraction.lt_iff_toRat _ _).mpr (by grind)
  exact ⟨c, small,
    HarmonicTimeRealization.within_mono _ _ _ _ (Fraction.magnitudes.lt_implies_le small)
      (contentValue_within_zero _ _)⟩

/-- Every fixed level admits a bounded-action description on sufficiently
late paths. The two paths, clocks within a cell, and chord counts may all
depend on the refinement index. Start agreement is a separate hypothesis. -/
-- Modern dependency score: 120/214 (M=120, H=94; transitive project theorems/axioms).
theorem matched_content_tends_zero
    (p q : Nat → BinaryTime T hT → PositionValue) (bs : Nat → Nat → Nat → Block)
    (C : Rat) (hc : 0 ≤ C)
    (paths : ∀ m, ∃ N, ∀ n, N ≤ n →
      Tracks (p n) (q n) m (bs m n) ∧
      (∀ k, k < blocks m → (bs m n k).Fits (duration T m).toRat) ∧
      sumCells (bs m n) Block.combinedCost (blocks m) ≤ C)
    (agree : ∀ m k, k < blocks m → ∀ e : Rat, 0 < e →
      ∃ N, ∀ n, N ≤ n → (bs m n k).gapSq < e)
    (eps : Fraction) (heps : 0 < eps.num) :
    ∃ N, ∀ n, N ≤ n →
      ∃ c : Cover (MatchedRegion.Region T hT (p n) (q n) n),
        Fraction.lt c.budget eps ∧
        Within (contentValue _ c).val (embed (scalarState (Fraction.ofInt 0))) eps := by
  apply matched_content_of_approximations p q C hc _ eps heps
  intro m G pos
  obtain ⟨N,hN⟩ := paths m
  obtain ⟨M,hM⟩ := gaps_small (bs m) (blocks m) (agree m) _ pos
  refine ⟨N+M, fun n hn η hη => ?_⟩
  obtain ⟨tracks,fits,costBound⟩ := hN n (by omega)
  refine ⟨bs m n, ?_, fits, Rat.le_of_lt (hM n (by omega)), costBound⟩
  intro b
  have self (x : PositionValue) : Within x.val x.val η :=
    HarmonicTimeRealization.within_mono _ _ _ _
      (Fraction.magnitudes.lt_implies_le ((Fraction.positive_iff_zero_lt η).mp hη))
      ((within_zero_iff _ _).mpr rfl)
  exact ⟨_,_,tracks b,self _,self _⟩

end NewtonLimitDynamics.Polygon.ChordAction
