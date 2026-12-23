/-!
Modern diagnostic layer (newtonlean issue 9).  The short algebraic steps of the
argument that leads from impulses, heat and recoil to one positive unit of
action, over core `Rat` and finite lists.  The physical premises enter as
hypotheses of the theorems; no historical proof uses them and no limit is taken.

Checked here.
1. Conservation in single cases.  If the reading after a contact has the mean of
   the earlier reading for every earlier record, the mean square of the
   violation is the growth of the mean square of the reading.  So a lasting
   equilibrium leaves no violation in any case of positive weight.
2. Recoil and place.  A quadratic form of two amplitudes that is never negative
   has `g² ≤ u v`.  Summed over the momenta of a body this bounds the
   interference of a quantum on two paths, which reads the place, by the overlap
   of two shifted momentum laws.  Sharp momentum removes the interference, a
   sharp place makes the shifted laws equal, and in between
   `visibility² + distinguishability² ≤ 1`.
3. Planck's law.  The finite sums of the geometric law, and Einstein's relation
   between the fluctuation of the energy and its mean.
4. Weyl's phase.  An impulse shifts a linear quantity by the symplectic form, the
   phases of three contacts obey the cocycle identity, and two orders of the same
   two contacts differ by the symplectic form.

Provenance.  The statements follow "Newton or equal quanta"
(https://github.com/arivero/navstokgap/blob/main/notes/newton-or-equal-quanta.md)
and "Every body that scatters quanta shares their unit of action"
(https://github.com/arivero/navstokgap/blob/main/notes/recoil-shares-the-unit.md),
both unreviewed by persons.  The mathematics is standard.  Item 1 says that a
martingale with a constant second moment is constant.  Item 2 is the inequality of
Cauchy and Schwarz, and its last form is the relation between fringe visibility
and path knowledge of Jaeger, Shimony and Vaidman (doi 10.1103/PhysRevA.51.54) and
of Englert (doi 10.1103/PhysRevLett.77.2154), both cited from metadata.  Item 3 is
Einstein's formula of 1909, and item 4 is the cocycle of the Heisenberg group.
The Lean statements and proofs are new to this repository and carry no priority
claim.

Scope.  The step from premises on a body to these hypotheses, the inequality
with integrals and the converse of the third item need real analysis or physics
and are outside this file.  The value of the unit stays free.
-/

namespace NewtonLimitDynamics.Diagnostic.UnitOfAction

/-! ### Finite sums -/

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem mul_self_nonneg (a : Rat) : 0 ≤ a * a := by
  rcases Rat.le_total (a := 0) (b := a) with h | h
  · exact Rat.mul_nonneg h h
  · have h1 : 0 ≤ -a := by grind
    have h2 := Rat.mul_nonneg h1 h1
    grind

-- Modern dependency score: 1/1 (M=1, H=0; transitive project theorems/axioms).
theorem eq_zero_of_mul_self {a : Rat} (h : a * a ≤ 0) : a = 0 := by
  have h1 := mul_self_nonneg a
  have h2 : a * a = 0 := by grind
  rcases Rat.mul_eq_zero.mp h2 with h | h <;> exact h

/-- Sum of `f` over a finite list of cases. -/
def total {α : Type} (f : α → Rat) : List α → Rat
  | [] => 0
  | a :: l => f a + total f l

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem total_congr {α : Type} {f g : α → Rat} :
    ∀ {l : List α}, (∀ i ∈ l, f i = g i) → total f l = total g l
  | [], _ => rfl
  | a :: l, h => by
      have ha := h a (by simp)
      have hl := total_congr (l := l) fun i hi => h i (by simp [hi])
      simp only [total, ha, hl]

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem total_add {α : Type} (f g : α → Rat) (l : List α) :
    total (fun i => f i + g i) l = total f l + total g l := by
  induction l with
  | nil => simp only [total]; grind
  | cons a l ih => simp only [total, ih]; grind

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem total_mul {α : Type} (c : Rat) (f : α → Rat) (l : List α) :
    total (fun i => c * f i) l = c * total f l := by
  induction l with
  | nil => simp only [total]; grind
  | cons a l ih => simp only [total, ih]; grind

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem total_nonneg {α : Type} {f : α → Rat} :
    ∀ {l : List α}, (∀ i ∈ l, 0 ≤ f i) → 0 ≤ total f l
  | [], _ => by simp only [total]; grind
  | a :: l, h => by
      have ha := h a (by simp)
      have hl := total_nonneg (l := l) fun i hi => h i (by simp [hi])
      simp only [total]; grind

/-- Terms that are never negative and have the sum zero vanish one by one. -/
-- Modern dependency score: 1/1 (M=1, H=0; transitive project theorems/axioms).
theorem term_eq_zero {α : Type} {f : α → Rat} :
    ∀ {l : List α}, (∀ i ∈ l, 0 ≤ f i) → total f l = 0 → ∀ i ∈ l, f i = 0
  | [], _, _ => by simp
  | a :: l, h, h0 => by
      have ha := h a (by simp)
      have hr : ∀ i ∈ l, 0 ≤ f i := fun i hi => h i (by simp [hi])
      have hl := total_nonneg hr
      simp only [total] at h0
      have h1 : f a = 0 := by grind
      have h2 : total f l = 0 := by grind
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact h1
      · exact term_eq_zero hr h2 i hi

/-- Split a sum by a property of the cases. -/
-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem total_split {α : Type} (p : α → Bool) (f : α → Rat) (l : List α) :
    total f l = total f (l.filter p) + total f (l.filter fun i => !p i) := by
  induction l with
  | nil => simp only [List.filter_nil, total]; grind
  | cons a l ih =>
      cases hp : p a <;> simp only [List.filter_cons, hp, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ite_true, ite_false, total, ih] <;> grind

/-! ### 1. Conservation in single cases -/

/-- A quantity whose sum vanishes over the cases with each record still sums to
    zero after multiplication by any number that the record determines. -/
-- Modern dependency score: 3/3 (M=3, H=0; transitive project theorems/axioms).
theorem total_by_record {α κ : Type} [DecidableEq κ] (record : α → κ) (value : κ → Rat)
    (u : α → Rat) : ∀ (n : Nat) (l : List α), l.length ≤ n →
      (∀ c, total u (l.filter fun i => record i = c) = 0) →
      total (fun i => value (record i) * u i) l = 0
  | _, [], _, _ => rfl
  | 0, _ :: _, hn, _ => by simp at hn
  | n + 1, a :: l, hn, h => by
      let p : α → Bool := fun i => record i = record a
      have hsame : total (fun i => value (record i) * u i) ((a :: l).filter p) = 0 := by
        have h1 : total (fun i => value (record i) * u i) ((a :: l).filter p)
            = total (fun i => value (record a) * u i) ((a :: l).filter p) := by
          apply total_congr
          intro i hi
          have : record i = record a := by simpa [p] using (List.mem_filter.mp hi).2
          simp only [this]
        rw [h1, total_mul, h (record a)]
        grind
      have hshort : ((a :: l).filter fun i => !p i).length ≤ n := by
        have hpa : p a = true := by simp [p]
        have : (l.filter fun i => !p i).length ≤ l.length := List.length_filter_le _ _
        simp only [List.filter_cons, hpa, Bool.not_true, Bool.false_eq_true, ite_false]
        simp only [List.length_cons] at hn
        omega
      have hrest := total_by_record record value u n ((a :: l).filter fun i => !p i) hshort
        (by
          intro c
          rw [List.filter_filter]
          by_cases hc : c = record a
          · have : ((a :: l).filter fun i => decide (record i = c) && !p i) = [] := by
              apply List.filter_eq_nil_iff.mpr
              intro i _
              simp [p, hc]
            rw [this]; rfl
          · have : ((a :: l).filter fun i => decide (record i = c) && !p i)
                = ((a :: l).filter fun i => record i = c) := by
              apply List.filter_congr
              intro i _
              by_cases hi : record i = c
              · have : record i ≠ record a := fun h' => hc (hi ▸ h')
                simp [p, hi, hc]
              · simp [hi]
            rw [this]; exact h c)
      rw [total_split p, hsame, hrest]
      grind

/-- The mean square of a reading grows by the mean square of the violation, if the
    later reading has the mean of the earlier one for every earlier record.  `w` are
    the weights of the cases, `record` is what was read before the contact, and
    `before` is the value that this record gives to the conserved quantity. -/
-- Modern dependency score: 5/5 (M=5, H=0; transitive project theorems/axioms).
theorem mean_square_growth {α κ : Type} [DecidableEq κ] (w after : α → Rat)
    (record : α → κ) (before : κ → Rat) (l : List α)
    (mean : ∀ c, total (fun i => w i * after i) (l.filter fun i => record i = c)
      = before c * total w (l.filter fun i => record i = c)) :
    total (fun i => w i * (after i - before (record i)) ^ 2) l
      = total (fun i => w i * after i ^ 2) l
        - total (fun i => w i * before (record i) ^ 2) l := by
  have hu : ∀ c, total (fun i => w i * (after i - before (record i)))
      (l.filter fun i => record i = c) = 0 := by
    intro c
    have h1 : total (fun i => w i * (after i - before (record i)))
          (l.filter fun i => record i = c)
        = total (fun i => w i * after i + -before c * w i)
          (l.filter fun i => record i = c) := by
      apply total_congr
      intro i hi
      have : record i = c := by simpa using (List.mem_filter.mp hi).2
      simp only [this]; grind
    rw [h1, total_add, total_mul, mean c]
    grind
  have h0 := total_by_record record before
    (fun i => w i * (after i - before (record i))) l.length l (Nat.le_refl _) hu
  have hsplit : total (fun i => w i * after i ^ 2) l
      = total (fun i => w i * (after i - before (record i)) ^ 2) l
        + (total (fun i => w i * before (record i) ^ 2) l
          + 2 * total (fun i => before (record i) * (w i * (after i - before (record i)))) l) := by
    rw [← total_mul, ← total_add, ← total_add]
    apply total_congr
    intro i _
    grind
  rw [hsplit, h0]
  grind

/-- Conservation in single cases.  Conservation of the means, for every record read
    before the contact, and an unchanged mean square of the conserved quantity
    exclude a violation in every case of positive weight. -/
-- Modern dependency score: 9/9 (M=9, H=0; transitive project theorems/axioms).
theorem single_cases {α κ : Type} [DecidableEq κ] (w after : α → Rat)
    (record : α → κ) (before : κ → Rat) (l : List α) (hw : ∀ i ∈ l, 0 ≤ w i)
    (mean : ∀ c, total (fun i => w i * after i) (l.filter fun i => record i = c)
      = before c * total w (l.filter fun i => record i = c))
    (lasting : total (fun i => w i * after i ^ 2) l
      = total (fun i => w i * before (record i) ^ 2) l) :
    ∀ i ∈ l, w i * (after i - before (record i)) ^ 2 = 0 := by
  have h := mean_square_growth w after record before l mean
  apply term_eq_zero
  · intro i hi
    have h1 := hw i hi
    have h2 : 0 ≤ (after i - before (record i)) ^ 2 := by
      have : (after i - before (record i)) ^ 2
          = (after i - before (record i)) * (after i - before (record i)) := by grind
      rw [this]; exact mul_self_nonneg _
    exact Rat.mul_nonneg h1 h2
  · rw [h, lasting]; grind

/-- The same for one reading before and one after: `a` and `b` agree in every case
    of positive weight. -/
-- Modern dependency score: 10/10 (M=10, H=0; transitive project theorems/axioms).
theorem single_cases_reading {α : Type} (w a b : α → Rat) (l : List α)
    (hw : ∀ i ∈ l, 0 ≤ w i)
    (mean : ∀ c, total (fun i => w i * b i) (l.filter fun i => a i = c)
      = c * total w (l.filter fun i => a i = c))
    (lasting : total (fun i => w i * b i ^ 2) l = total (fun i => w i * a i ^ 2) l) :
    ∀ i ∈ l, 0 < w i → b i = a i := by
  intro i hi hpos
  have h := single_cases w b a (fun c => c) l hw mean lasting i hi
  grind

/-! ### 2. Recoil and place -/

/-- The form of two amplitudes `x, y` with the entries `u, g, v` is never negative. -/
def NonnegForm (u g v : Rat) : Prop :=
  ∀ x y : Rat, 0 ≤ u * x ^ 2 + 2 * g * x * y + v * y ^ 2

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem NonnegForm.left_nonneg {u g v : Rat} (h : NonnegForm u g v) : 0 ≤ u := by
  have := h 1 0; grind

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem NonnegForm.right_nonneg {u g v : Rat} (h : NonnegForm u g v) : 0 ≤ v := by
  have := h 0 1; grind

/-- The interference is bounded by the two diagonal entries. -/
-- Modern dependency score: 3/3 (M=3, H=0; transitive project theorems/axioms).
theorem NonnegForm.sq_le {u g v : Rat} (h : NonnegForm u g v) : g ^ 2 ≤ u * v := by
  have hu := h.left_nonneg
  by_cases h0 : u = 0
  · subst h0
    have h1 := h (-(v + 1)) (2 * g)
    have h2 : g * g ≤ 0 := by grind
    have h3 := eq_zero_of_mul_self h2
    subst h3; grind
  · have hpos : 0 < u := by grind
    have h1 := h (-g) u
    have h2 : 0 ≤ u * (u * v - g ^ 2) := by grind
    apply Classical.byContradiction
    intro hn
    have h3 : 0 < g ^ 2 - u * v := by grind
    have h4 := Rat.mul_pos hpos h3
    grind

/-- The converse: with diagonal entries that are not negative, `g² ≤ u v` makes the
    form nonnegative. -/
-- Modern dependency score: 2/2 (M=2, H=0; transitive project theorems/axioms).
theorem nonnegForm_of_sq_le {u g v : Rat} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : g ^ 2 ≤ u * v) :
    NonnegForm u g v := by
  intro x y
  by_cases h0 : u = 0
  · subst h0
    have hg : g = 0 := eq_zero_of_mul_self (by grind)
    subst hg
    have h1 : 0 ≤ v * (y * y) := Rat.mul_nonneg hv (mul_self_nonneg y)
    grind
  · have hpos : 0 < u := by grind
    have h1 : 0 ≤ (u * x + g * y) * (u * x + g * y) := mul_self_nonneg _
    have h2 : 0 ≤ (u * v - g ^ 2) * (y * y) :=
      Rat.mul_nonneg (by grind) (mul_self_nonneg y)
    have h3 : 0 ≤ u * (u * x ^ 2 + 2 * g * x * y + v * y ^ 2) := by grind
    apply Classical.byContradiction
    intro hn
    have h4 : 0 < -(u * x ^ 2 + 2 * g * x * y + v * y ^ 2) := by grind
    have h5 := Rat.mul_pos hpos h4
    grind

/-- Nonnegative forms add. -/
-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem nonnegForm_total {α : Type} {u g v : α → Rat} :
    ∀ {l : List α}, (∀ p ∈ l, NonnegForm (u p) (g p) (v p)) →
      NonnegForm (total u l) (total g l) (total v l)
  | [], _ => by intro x y; simp only [total]; grind
  | a :: l, h => by
      have ha := h a (by simp)
      have hl := nonnegForm_total (l := l) fun p hp => h p (by simp [hp])
      intro x y
      have h1 := ha x y
      have h2 := hl x y
      simp only [total]; grind

/-- The inequality of Cauchy and Schwarz for finite sums, without square roots. -/
-- Modern dependency score: 5/5 (M=5, H=0; transitive project theorems/axioms).
theorem total_sq_le {α : Type} {u g v : α → Rat} {l : List α}
    (h : ∀ p ∈ l, NonnegForm (u p) (g p) (v p)) :
    total g l ^ 2 ≤ total u l * total v l :=
  (nonnegForm_total h).sq_le

/-- One momentum, free of square roots. -/
-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem NonnegForm.weighted {u g v : Rat} (h : NonnegForm u g v) {c : Rat} (hc : 0 < c) :
    2 * g ≤ c * u + v / c ∧ -(2 * g) ≤ c * u + v / c := by
  have hc0 : c ≠ 0 := by grind
  have e1 : c * (u * 1 ^ 2 + 2 * g * 1 * -(1 / c) + v * (-(1 / c)) ^ 2)
      = c * u + v / c - 2 * g := by grind
  have e2 : c * (u * 1 ^ 2 + 2 * g * 1 * (1 / c) + v * (1 / c) ^ 2)
      = c * u + v / c + 2 * g := by grind
  have h1 := Rat.mul_nonneg (Rat.le_of_lt hc) (h 1 (-(1 / c)))
  have h2 := Rat.mul_nonneg (Rat.le_of_lt hc) (h 1 (1 / c))
  rw [e1] at h1
  rw [e2] at h2
  constructor <;> grind

/-- Recoil and place.  `u p` and `v p` are the weights of the momentum `p` after the
    recoil on two paths, `g p` is their interference, and its sum reads the place.
    The bound holds for every choice of the positive numbers `c p`. -/
-- Modern dependency score: 1/1 (M=1, H=0; transitive project theorems/axioms).
theorem recoil_and_place {α : Type} {u g v c : α → Rat} {l : List α}
    (h : ∀ p ∈ l, NonnegForm (u p) (g p) (v p)) (hc : ∀ p ∈ l, 0 < c p) :
    2 * (total g l).abs ≤ total (fun p => c p * u p + v p / c p) l := by
  have key : 2 * total g l ≤ total (fun p => c p * u p + v p / c p) l ∧
      -(2 * total g l) ≤ total (fun p => c p * u p + v p / c p) l := by
    induction l with
    | nil => simp only [total]; constructor <;> grind
    | cons a l ih =>
        have ha := (h a (by simp)).weighted (hc a (by simp))
        have hl := ih (fun p hp => h p (by simp [hp])) (fun p hp => hc p (by simp [hp]))
        simp only [total]
        constructor <;> grind
  unfold Rat.abs
  split <;> grind

/-- Sharp momentum: if the two shifted laws never overlap, the interference is lost,
    and the quantum tells nothing about the place. -/
-- Modern dependency score: 6/6 (M=6, H=0; transitive project theorems/axioms).
theorem sharp_momentum {α : Type} {u g v : α → Rat} {l : List α}
    (h : ∀ p ∈ l, NonnegForm (u p) (g p) (v p))
    (apart : ∀ p ∈ l, u p = 0 ∨ v p = 0) : total g l = 0 := by
  have h0 : ∀ p ∈ l, g p = (fun _ => (0 : Rat)) p := by
    intro p hp
    have h1 := (h p hp).sq_le
    have h2 : g p * g p ≤ 0 := by
      rcases apart p hp with h' | h' <;> rw [h'] at h1 <;> grind
    exact eq_zero_of_mul_self h2
  rw [total_congr h0]
  have := total_mul 0 (fun _ : α => (0 : Rat)) l
  have h5 : total (fun _ : α => (0 : Rat) * 0) l = total (fun _ : α => (0 : Rat)) l :=
    total_congr fun _ _ => by grind
  grind

/-- Sharp place: full interference makes the two shifted laws equal. -/
-- Modern dependency score: 8/8 (M=8, H=0; transitive project theorems/axioms).
theorem sharp_place {α : Type} {u g v : α → Rat} {l : List α}
    (h : ∀ p ∈ l, NonnegForm (u p) (g p) (v p))
    (hu : total u l = 1) (hv : total v l = 1) (full : total g l = 1) :
    ∀ p ∈ l, u p = v p := by
  have hsum : total (fun p => (u p + v p) + -2 * g p) l = 0 := by
    rw [total_add, total_add, total_mul, hu, hv, full]; grind
  have hterm := term_eq_zero (f := fun p => (u p + v p) + -2 * g p)
    (fun p hp => by have := h p hp 1 (-1); grind) hsum
  intro p hp
  have h1 := hterm p hp
  have h2 := (h p hp).sq_le
  have h3 : g p = (u p + v p) / 2 := by grind
  rw [h3] at h2
  have h4 : (u p - v p) * (u p - v p) ≤ 0 := by grind
  have h5 := eq_zero_of_mul_self h4
  grind

/-- Visibility and distinguishability.  `V = Σ g` is the visibility of the
    interference, and `D = ½ Σ s (u - v)` with signs `s p = ±1` is the part of the
    cases in which the recoil tells the path.  Then `V² + D² ≤ 1`. -/
-- Modern dependency score: 9/9 (M=9, H=0; transitive project theorems/axioms).
theorem visibility_distinguishability {α : Type} {u g v s : α → Rat} {l : List α}
    (h : ∀ p ∈ l, NonnegForm (u p) (g p) (v p)) (hs : ∀ p ∈ l, s p ^ 2 = 1)
    (hu : total u l = 1) (hv : total v l = 1) :
    total g l ^ 2 + (total (fun p => s p * (u p - v p)) l / 2) ^ 2 ≤ 1 := by
  have hform : ∀ p ∈ l, NonnegForm ((u p + v p) + 2 * g p) (s p * (u p - v p))
      ((u p + v p) + -2 * g p) := by
    intro p hp
    have h1 := h p hp 1 1
    have h2 := h p hp 1 (-1)
    have h3 := (h p hp).sq_le
    have h4 := hs p hp
    apply nonnegForm_of_sq_le
    · grind
    · grind
    · have : (s p * (u p - v p)) ^ 2 = s p ^ 2 * (u p - v p) ^ 2 := by grind
      rw [this, h4]; grind
  have hle := total_sq_le hform
  rw [total_add, total_add, total_add, total_add, total_mul, total_mul, hu, hv] at hle
  grind

/-- The momenta are counted in a fixed step, and the law `π` of the momentum vanishes
    outside `-B … B`.  If two different recoils `j` and `k` lead to the same law, the law
    vanishes everywhere. -/
-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem law_vanishes_of_equal_recoil (π : Int → Rat) (B : Nat) (j k : Int)
    (support : ∀ p : Int, B < p.natAbs → π p = 0) (same : ∀ p : Int, π (p - j) = π (p - k))
    (hjk : j ≠ k) : ∀ p, π p = 0 := by
  have step : ∀ p : Int, π (p + (j - k)) = π p := by
    intro p
    have := same (p + j)
    have e1 : p + j - j = p := by omega
    have e2 : p + j - k = p + (j - k) := by omega
    rw [e1, e2] at this
    exact this.symm
  have many : ∀ (n : Nat) (p : Int), π (p + n * (j - k)) = π p := by
    intro n
    induction n with
    | zero => intro p; simp
    | succ n ih =>
        intro p
        have e : p + ((n + 1 : Nat) : Int) * (j - k) = (p + n * (j - k)) + (j - k) := by
          rw [Int.natCast_add, Int.add_mul]; omega
        rw [e, step, ih]
  intro p
  rw [← many (B + p.natAbs + 1) p]
  apply support
  generalize hd : j - k = d
  have hd0 : d ≠ 0 := by omega
  have hN : (B + p.natAbs + 1) ≤ (((B + p.natAbs + 1 : Nat) : Int) * d).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_right _ (by omega)
  omega

/-- A body with one sharp momentum.  Two different recoils `j` and `k` leave no
    interference. -/
-- Modern dependency score: 7/7 (M=7, H=0; transitive project theorems/axioms).
theorem no_interference_at_sharp_momentum (π : Int → Rat) (p0 : Int)
    (sharp : ∀ p, p ≠ p0 → π p = 0) (j k : Int) (hjk : j ≠ k) (g : Int → Rat) (l : List Int)
    (h : ∀ p ∈ l, NonnegForm (π (p - j)) (g p) (π (p - k))) : total g l = 0 := by
  apply sharp_momentum h
  intro p _
  by_cases hp : p - j = p0
  · exact Or.inr (sharp _ (by omega))
  · exact Or.inl (sharp _ hp)

/-- A body whose momentum is bounded.  Two different recoils `j` and `k` never leave the
    full interference, so its place is not sharp.  The list `l` contains all momenta that
    occur after the recoil. -/
-- Modern dependency score: 11/11 (M=11, H=0; transitive project theorems/axioms).
theorem no_sharp_place_at_bounded_momentum (π : Int → Rat) (B : Nat)
    (support : ∀ p : Int, B < p.natAbs → π p = 0) (j k : Int) (hjk : j ≠ k) (g : Int → Rat)
    (l : List Int) (cover : ∀ p, p ∉ l → π (p - j) = 0 ∧ π (p - k) = 0)
    (h : ∀ p ∈ l, NonnegForm (π (p - j)) (g p) (π (p - k)))
    (hu : total (fun p => π (p - j)) l = 1) (hv : total (fun p => π (p - k)) l = 1) :
    total g l ≠ 1 := by
  intro full
  have heq := sharp_place h hu hv full
  have same : ∀ p : Int, π (p - j) = π (p - k) := by
    intro p
    by_cases hp : p ∈ l
    · exact heq p hp
    · rw [(cover p hp).1, (cover p hp).2]
  have h0 := law_vanishes_of_equal_recoil π B j k support same hjk
  have h1 : total (fun p => π (p - j)) l = 0 := by
    have h2 : total (fun p => π (p - j)) l = total (fun p => 0 * π (p - j)) l :=
      total_congr fun p _ => by rw [h0]; grind
    rw [h2, total_mul]; grind
  rw [h1] at hu
  exact absurd hu (by decide)

/-! ### 3. Planck's law -/

/-- Einstein's relation.  For the mean energy `U = v q / (1 - q)` of a vibration with
    quanta `v`, the fluctuation `v² q / (1 - q)²` is `v U + U²`. -/
-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem planck_fluctuation (v q : Rat) (hq : q ≠ 1) :
    v ^ 2 * q / (1 - q) ^ 2 = v * (v * q / (1 - q)) + (v * q / (1 - q)) ^ 2 := by
  have : (1 - q) ≠ 0 := by grind
  grind

/-- The weights of the geometric law up to `N` quanta. -/
-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem geometric_total (q : Rat) (N : Nat) :
    (1 - q) * total (fun n : Nat => q ^ n) (List.range N).reverse = 1 - q ^ N := by
  induction N with
  | zero => simp only [List.range_zero, List.reverse_nil, total]; grind
  | succ N ih =>
      simp only [List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.singleton_append, total, Rat.pow_succ]
      grind

/-- The mean number of quanta up to `N`, with its remainder. -/
-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem number_total (q : Rat) (N : Nat) :
    (1 - q) ^ 2 * total (fun n : Nat => (n : Rat) * q ^ n) (List.range N).reverse
      = q - N * q ^ N + ((N : Rat) - 1) * q ^ (N + 1) := by
  induction N with
  | zero => simp only [List.range_zero, List.reverse_nil, total]; grind
  | succ N ih =>
      simp only [List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.singleton_append, total, Rat.pow_succ] at ih ⊢
      have hc : ((N + 1 : Nat) : Rat) = (N : Rat) + 1 := by simp
      rw [hc]
      grind

/-! ### 4. Weyl's phase -/

/-- Place and momentum in `d` dimensions, for the data of a motion and for the
    change of these data by a contact. -/
structure Data (d : Nat) where
  x : Fin d → Rat
  p : Fin d → Rat

/-- Two changes one after the other. -/
def Data.add {d : Nat} (a b : Data d) : Data d :=
  ⟨fun j => a.x j + b.x j, fun j => a.p j + b.p j⟩

/-- The symplectic form.  For fixed `a` it is the linear quantity that belongs to the
    contact `a`, as a function of the data `z`. -/
def sympl {d : Nat} (a z : Data d) : Rat :=
  total (fun j => a.p j * z.x j - a.x j * z.p j) (List.finRange d)

-- Modern dependency score: 2/2 (M=2, H=0; transitive project theorems/axioms).
theorem sympl_add_right {d : Nat} (a b c : Data d) :
    sympl a (b.add c) = sympl a b + sympl a c := by
  unfold sympl
  rw [← total_add]
  apply total_congr
  intro j _
  simp only [Data.add]; grind

-- Modern dependency score: 2/2 (M=2, H=0; transitive project theorems/axioms).
theorem sympl_add_left {d : Nat} (a b c : Data d) :
    sympl (a.add b) c = sympl a c + sympl b c := by
  unfold sympl
  rw [← total_add]
  apply total_congr
  intro j _
  simp only [Data.add]; grind

-- Modern dependency score: 2/2 (M=2, H=0; transitive project theorems/axioms).
theorem sympl_antisymm {d : Nat} (a b : Data d) : sympl a b = -sympl b a := by
  have h : sympl a b = -1 * sympl b a := by
    unfold sympl
    rw [← total_mul]
    apply total_congr
    intro j _
    grind
  rw [h]; grind

/-- The recoil of the contact `b` shifts the linear quantity of the contact `a` by the
    symplectic form, whatever the state `z` of the body is. -/
-- Modern dependency score: 3/3 (M=3, H=0; transitive project theorems/axioms).
theorem recoil_shifts_phase {d : Nat} (a b z : Data d) :
    sympl a (z.add b) - sympl a z = sympl a b := by
  rw [sympl_add_right]; grind

/-- A contact does not shift its own quantity. -/
-- Modern dependency score: 5/5 (M=5, H=0; transitive project theorems/axioms).
theorem own_quantity_kept {d : Nat} (a z : Data d) : sympl a (z.add a) = sympl a z := by
  have h1 := sympl_add_right a z a
  have h2 := sympl_antisymm a a
  grind

/-- The phase of two contacts against the single contact with the same change. -/
def phase {d : Nat} (a b : Data d) : Rat := sympl a b / 2

/-- The phases of three contacts satisfy the cocycle identity. -/
-- Modern dependency score: 4/4 (M=4, H=0; transitive project theorems/axioms).
theorem phase_cocycle {d : Nat} (a b c : Data d) :
    phase a b + phase (a.add b) c = phase b c + phase a (b.add c) := by
  unfold phase
  rw [sympl_add_left, sympl_add_right]; grind

/-- Two orders of the same two contacts differ by the symplectic form. -/
-- Modern dependency score: 3/3 (M=3, H=0; transitive project theorems/axioms).
theorem phase_commutator {d : Nat} (a b : Data d) : phase a b - phase b a = sympl a b := by
  unfold phase
  rw [sympl_antisymm b a]; grind

/-- A contact with its phase, in units of the action. -/
structure Contact (d : Nat) where
  change : Data d
  phase : Rat

/-- One contact after another. -/
def Contact.mul {d : Nat} (a b : Contact d) : Contact d :=
  ⟨a.change.add b.change, a.phase + b.phase + UnitOfAction.phase a.change b.change⟩

/-- Contacts compose associatively; this is the cocycle identity. -/
-- Modern dependency score: 5/5 (M=5, H=0; transitive project theorems/axioms).
theorem Contact.mul_assoc {d : Nat} (a b c : Contact d) :
    (a.mul b).mul c = a.mul (b.mul c) := by
  have h := phase_cocycle a.change b.change c.change
  unfold Contact.mul
  simp only [Contact.mk.injEq, Data.add, Data.mk.injEq] at h ⊢
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · funext j; grind
  · funext j; grind
  · grind

/-- Weyl's relation: two orders of two contacts change the motion in the same way, and
    their phases differ by the symplectic form of the two changes. -/
-- Modern dependency score: 4/4 (M=4, H=0; transitive project theorems/axioms).
theorem weyl_relation {d : Nat} (a b : Contact d) :
    (a.mul b).change = (b.mul a).change ∧
      (a.mul b).phase - (b.mul a).phase = sympl a.change b.change := by
  have h := phase_commutator a.change b.change
  refine ⟨?_, ?_⟩
  · simp only [Contact.mul, Data.add, Data.mk.injEq]
    exact ⟨funext fun j => by grind, funext fun j => by grind⟩
  · simp only [Contact.mul]; grind

end NewtonLimitDynamics.Diagnostic.UnitOfAction
