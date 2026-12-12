/-!
# A range test for a radial well

Modern diagnostic for Arg013. Original project statements and proofs.
The continuous input is derived in the note from fixed angular momentum
and agrees with Aguirregabiria, Hernández and Rivas, physics/0407049v1,
(23)–(24). No historical result uses this file.

At radius r each attractive line has x = μ r and a *potential* weight
w = k exp(-x)/(m c² r). Put s = (L/(mc r))² and g² = 1+s.
The tests below concern a finite list of rational line data at that radius.
They do not construct the exponential, the radial equation or its flow.
-/

namespace NewtonLimitDynamics.Diagnostic.ScreenedOrbit

structure Line where
  x : Rat
  w : Rat

def total (f : Rat → Rat) : List Line → Rat
  | [] => 0
  | a :: as => a.w * f a.x + total f as

def Attractive (ls : List Line) : Prop := ∀ a ∈ ls, 0 ≤ a.w

def potential := total (fun _ => 1)
def first := total (fun x => x)
def stiffness (s : Rat) := total (fun x => 1 + x - (1+s)*x*x)

/-- A bound on the integrand passes to the unnormalized positive sum. -/
-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
private theorem lower {ls : List Line} {f : Rat → Rat} {b : Rat}
    (sign : Attractive ls) (bound : ∀ a ∈ ls, b ≤ f a.x) :
    b * potential ls ≤ total f ls := by
  induction ls with
  | nil => simp [potential, total]
  | cons a as ih =>
    have h := Rat.mul_le_mul_of_nonneg_left (bound a (by simp)) (sign a (by simp))
    have t := ih (fun z hz => sign z (by simp [hz])) (fun z hz => bound z (by simp [hz]))
    simp only [potential, total] at t ⊢
    grind

/-- Four times the stiffness is the unused part of a range and spread bound. -/
-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem range_identity (ls : List Line) (s : Rat) :
    4 * stiffness s ls + total (fun x => (2*x-1)*(2*x-1) + 4*s*x*x) ls =
      5 * potential ls := by
  induction ls with
  | nil => simp only [stiffness, potential, total]; grind
  | cons a as ih =>
    simp only [stiffness, potential, total] at ih ⊢
    grind

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
private theorem square_nonneg (x : Rat) : 0 ≤ x*x := by
  rcases Rat.le_total (a := 0) (b := x) with h | h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
    grind

/-- If every line has s x² ≥ Q, a strictly restoring circle needs 4 Q < 5. -/
-- Modern dependency score: 3/3 (M=3, H=0; transitive project theorems/axioms).
theorem stable_range {ls : List Line} {s Q : Rat} (sign : Attractive ls)
    (cut : ∀ a ∈ ls, Q ≤ s*a.x*a.x) (stable : 0 < stiffness s ls) :
    4*Q < 5 := by
  have pos := lower (f := fun _ => 1) (b := 0) sign (by intros; decide)
  have weight : 0 ≤ potential ls := by unfold potential at *; grind
  have cost := lower (f := fun x => (2*x-1)*(2*x-1) + 4*s*x*x) (b := 4*Q) sign
    (by intro a ha; have := cut a ha; have := square_nonneg (2*a.x-1); grind)
  have id := range_identity ls s
  apply Classical.byContradiction
  intro h
  have := Rat.mul_nonneg (show 0 ≤ 4*Q-5 by grind) weight
  grind

/-- For x = 1/2 and s = 4 Q the upper threshold is sharp, including zero stiffness. -/
-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem half_range (Q : Rat) :
    4 * stiffness (4*Q) [⟨1/2,1⟩] = 5 - 4*Q := by
  have half : (1/2 : Rat) * 2 = 1 := Rat.div_mul_cancel (by decide)
  simp only [stiffness, total]
  grind

/-- At circular balance, energy below rest is exactly a first-moment condition. -/
-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem binding_iff {ls : List Line} {g : Rat} (hg : 0 < g)
    (balance : g * (potential ls + first ls) = g*g - 1) :
    g - potential ls < 1 ↔ g * first ls < potential ls := by
  constructor
  · intro h
    have := Rat.mul_pos (show 0 < 1 - g + potential ls by grind)
      (show 0 < g+1 by grind)
    grind
  · intro h
    apply Classical.byContradiction
    intro h'
    have := Rat.mul_nonneg (show 0 ≤ g - potential ls - 1 by grind)
      (show 0 ≤ g+1 by grind)
    grind

/-- Every line has x ≥ b. Below escape, even g b = 1 is too large. -/
-- Modern dependency score: 2/2 (M=2, H=0; transitive project theorems/axioms).
theorem binding_range {ls : List Line} {g b : Rat} (hg : 0 < g)
    (sign : Attractive ls) (cut : ∀ a ∈ ls, b ≤ a.x)
    (balance : g * (potential ls + first ls) = g*g - 1)
    (energy : g - potential ls < 1) : g*b < 1 := by
  have h := (binding_iff hg balance).mp energy
  have l := lower (f := fun x => x) sign cut
  have gb := Rat.mul_le_mul_of_nonneg_left l (Rat.le_of_lt hg)
  have pos := lower (f := fun _ => 1) (b := 0) sign (by intros; decide)
  have weight : 0 ≤ potential ls := by unfold potential at *; grind
  unfold first at h
  apply Classical.byContradiction
  intro hn
  have := Rat.mul_nonneg (show 0 ≤ g*b-1 by grind) weight
  grind

/-- On a clock shorter than the unit tick, the boosted length rule
forces u = γ v/c above one, hence 2 K² > (L c)² at balance. -/
-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem boosted_force {u t b : Rat}
    (hu : 0 ≤ u) (ht : t ≤ 1) (len : 1 < u*t)
    (ratio : b*b * (1+u*u) = u*u) : 1 < u ∧ 1 < 2*b*b := by
  have hu' := Rat.mul_le_mul_of_nonneg_left ht hu
  have h1 : 1 < u := by grind
  have h2 := Rat.mul_pos (show 0 < u-1 by grind) (show 0 < u+1 by grind)
  refine ⟨h1, ?_⟩
  apply Classical.byContradiction
  intro h
  have := Rat.mul_nonneg (show 0 ≤ 1-2*b*b by grind)
    (show 0 ≤ 1+u*u by grind)
  grind

/-- The clock and angular conditions put a floor on the *test* action.
Here j = L/(2 m c ℓ), with ℓ the imposed length. -/
-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem boosted_action {u t g j : Rat}
    (hu : 0 ≤ u) (ht : t ≤ 1) (len : 1 < u*t) (area : g < j*t)
    (hj : 0 ≤ j) (hg : 0 < g) (lorentz : g*g = 1 + u*u) : 2 < j*j := by
  have us := Rat.mul_le_mul_of_nonneg_left ht hu
  have js := Rat.mul_le_mul_of_nonneg_left ht hj
  have u2 := Rat.mul_pos (show 0 < u-1 by grind) (show 0 < u+1 by grind)
  have gap := Rat.mul_pos (show 0 < j-g by grind) (show 0 < j+g by grind)
  grind

/-- Two balanced data sets with the same Lorentz factor. Both are restoring.
Only the first is below the escape energy. -/
-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem distinct_tests :
    let a : List Line := [⟨1/3, 9/8⟩]
    let b : List Line := [⟨3/5, 15/16⟩]
    2 * (potential a + first a) = 3 ∧ 2 * (potential b + first b) = 3 ∧
    0 < stiffness 3 a ∧ 0 < stiffness 3 b ∧
    2 - potential a < 1 ∧ 1 < 2 - potential b := by
  decide +kernel

end NewtonLimitDynamics.Diagnostic.ScreenedOrbit
