import ModernLib.Diagnostic.ReciprocalBoost

/-! Identification of a symmetric two-body kinetic matrix by a second force.

The mechanical input is a linear potential with specified spatial dependence.
The two outgoing velocity changes are compared on the same drifted spring
cell. Its force amplitude may be unknown. These are modern, rational
finite-cell statements extending the calculation in Arg012. -/

namespace NewtonLimitDynamics.Diagnostic.ReciprocalBoost

open ReciprocalPhase

/-- Subtract the work of a constant force from the potential. -/
def loadedPotential (W : Phase) (fA fB : Rat) : Phase :=
  { W with b := W.b - fA, c := W.c - fB }

def extraAcceleration (z : State) (h a b : Rat) : State :=
  { z with vA := z.vA + h*a, vB := z.vB + h*b }

def Response (K : Kinetic) (a b fA fB : Rat) : Prop :=
  K.pA a b = fA ∧ K.pB a b = fB

/-- Paired stationarity at the same endpoint measures the additional
acceleration even while the original spring is acting. -/
-- Modern dependency score: 2/2 (M=2, H=0; transitive project theorems/axioms).
theorem loaded_vertex_iff {K : Kinetic} {W : Phase} {mA mB F k : Rat}
    (fit : Fits K mA mB F k W) (h s : Rat) (hh : 0 < h) (hs : 0 < s)
    (z : State) (a b fA fB : Rat) :
    let z' := extraAcceleration (cell mA mB F k h z) h a b
    (∀ x y, vertexAction K (loadedPotential W fA fB) h s z z' x y =
      vertexAction K (loadedPotential W fA fB) h s z z' (-x) (-y)) ↔
      Response K a b fA fB := by
  dsimp only
  rw [vertex_iff K _ h s hh hs]
  obtain ⟨eA,eB⟩ := fit h hh z
  simp only [extraAcceleration, loadedPotential, Kinetic.pA, Kinetic.pB,
    Phase.dA, Phase.dB, Response] at eA eB ⊢
  constructor
  · rintro ⟨tA,tB⟩
    have a0 : h * (K.aa*a + K.ab*b - fA) = 0 := by grind
    have b0 : h * (K.ab*a + K.bb*b - fB) = 0 := by grind
    have hne : h ≠ 0 := by grind
    have := (Rat.mul_eq_zero.mp a0).resolve_left hne
    have := (Rat.mul_eq_zero.mp b0).resolve_left hne
    grind
  · rintro ⟨ha,hb⟩
    have := congrArg (fun t : Rat => h*t) ha
    have := congrArg (fun t : Rat => h*t) hb
    constructor <;> grind

/-- The centre-of-mass and relative projections of an applied force
determine its two separate responses in the spring-compatible family. -/
-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem response_modes_iff {mA mB : Rat} (hA : 0 < mA) (hB : 0 < mB)
    (c d a b r s t : Rat) :
    Response (family mA mB c d) a b (t*mA*r) (t*mB*s) ↔
      c*(mA*a + mB*b) = t*(mA*r + mB*s) ∧
      gain mA mB c d*(a-b) = t*(r-s) := by
  let K := family mA mB c d
  have ha := Rat.mul_inv_cancel mA (show mA ≠ 0 by grind)
  have hb := Rat.mul_inv_cancel mB (show mB ≠ 0 by grind)
  have total : K.pA a b + K.pB a b = c*(mA*a + mB*b) := by
    simp only [K, family, Kinetic.pA, Kinetic.pB]; grind
  have rel : mB*K.pA a b - mA*K.pB a b =
      (mA*mB)*(gain mA mB c d*(a-b)) := by
    simp only [K, family, gain, Kinetic.pA, Kinetic.pB]; grind
  change (K.pA a b = _ ∧ K.pB a b = _) ↔ _
  constructor
  · rintro ⟨ea,eb⟩
    rw [ea,eb] at total rel
    have rz : (mA*mB)*(gain mA mB c d*(a-b)-t*(r-s)) = 0 := by grind
    have nz : mA*mB ≠ 0 := fun hz => (Rat.mul_eq_zero.mp hz).elim (by grind) (by grind)
    have := (Rat.mul_eq_zero.mp rz).resolve_left nz
    exact ⟨by grind, by grind⟩
  · rintro ⟨cm,rm⟩
    rw [cm] at total
    rw [rm] at rel
    have scaled := congrArg (fun x : Rat => mA*x) total
    have az : (mA+mB)*(K.pA a b-t*mA*r) = 0 := by grind
    have := (Rat.mul_eq_zero.mp az).resolve_left (show mA + mB ≠ 0 by grind)
    exact ⟨by grind, by grind⟩

/-- Eliminating the unknown amplitude gives an exact mixed-mode test. When
the drive has a relative component, the displayed equation is sufficient. -/
-- Modern dependency score: 1/1 (M=1, H=0; transitive project theorems/axioms).
theorem uncalibrated_drive_iff {mA mB : Rat} (hA : 0 < mA) (hB : 0 < mB)
    (c d a b r s : Rat) (hrs : r ≠ s) :
    (∃ t, Response (family mA mB c d) a b (t*mA*r) (t*mB*s)) ↔
    c*(mA*a+mB*b)*(r-s) = gain mA mB c d*(a-b)*(mA*r+mB*s) := by
  have hdiff : r-s ≠ 0 := by grind
  constructor
  · rintro ⟨t,load⟩
    obtain ⟨total,rel⟩ := (response_modes_iff hA hB c d a b r s t).mp load
    rw [total, rel]
    grind
  · intro test
    let t := (gain mA mB c d*(a-b))/(r-s)
    refine ⟨t,(response_modes_iff hA hB c d a b r s t).mpr ?_⟩
    have cancel := Rat.mul_inv_cancel (r-s) hdiff
    have scaled := congrArg (fun x : Rat => x*(r-s)⁻¹) test
    simp only [t, Rat.div_def]
    exact ⟨by grind, by grind⟩

/-- A force on A alone and a nonzero response on A alone remove the kinetic
cross term. Knowing the spring gain then determines the complete matrix. -/
-- Modern dependency score: 4/4 (M=4, H=0; transitive project theorems/axioms).
theorem spring_and_local_force_iff (K : Kinetic) {mA mB F k g u : Rat}
    (hA : 0 < mA) (hB : 0 < mB) (hk : k ≠ 0) (hu : u ≠ 0) :
    (Fits K mA mB F k (scaledSpring g F k) ∧ ∃ f, Response K u 0 f 0) ↔
      K = family mA mB g 0 := by
  constructor
  · rintro ⟨fit,f,_,passive⟩
    obtain ⟨c,d,rfl⟩ := (fits_iff_family K hA hB hk).mp ⟨_,fit⟩
    have hd : d*u = 0 := by simp only [Kinetic.pB, family] at passive; grind
    obtain rfl : d = 0 := (Rat.mul_eq_zero.mp hd).resolve_right hu
    have hg := (fixed_spring_iff hA hB hk c 0 g).mp fit
    have eq : g = c := by unfold gain at hg; grind
    rw [eq]
  · rintro rfl
    refine ⟨(fixed_spring_iff hA hB hk g 0 g).mpr (by unfold gain; grind),g*mA*u,?_⟩
    simp only [Response, family, Kinetic.pA, Kinetic.pB]
    constructor <;> grind

/-- A mass-proportional force with freely chosen amplitude fits any common
acceleration for every member of the family. -/
-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem common_drive (mA mB c d u : Rat) :
    Response (family mA mB c d) u u ((c*u)*mA) ((c*u)*mB) := by
  simp only [Response, family, Kinetic.pA, Kinetic.pB]
  constructor <;> grind

/-- A known mass-proportional force and a measured common
acceleration give the boost gain through their ratio when the latter is nonzero. -/
-- Modern dependency score: 1/1 (M=1, H=0; transitive project theorems/axioms).
theorem calibrated_common_iff {mA : Rat} (hA : 0 < mA) (mB c d u t : Rat) :
    Response (family mA mB c d) u u (t*mA) (t*mB) ↔ c*u = t := by
  constructor
  · intro test
    have eq := test.1
    have product : (c*u-t)*mA = 0 := by
      simp only [family, Kinetic.pA] at eq
      grind
    have := (Rat.mul_eq_zero.mp product).resolve_right (show mA ≠ 0 by grind)
    grind
  · intro eq
    simpa only [eq] using common_drive mA mB c d u

/-- The positive matrices of Arg012 separate on the same unit force on A. -/
-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem local_force_counterexample_readings :
    Response (family 1 2 1 0) 1 0 1 0 ∧
    Response (family 1 2 (1/4) (1/2)) 2 1 1 0 := by
  simp only [Response, family, Kinetic.pA, Kinetic.pB]
  grind

end NewtonLimitDynamics.Diagnostic.ReciprocalBoost
