import ModernLib.Diagnostic.HarmonicResponse

/-!
# Finite stability and a nonlinear spring test

Original project derivations, 6.1 Sol Max, 12 December 2026.
The acceleration is F. State coordinates are position and velocity in
chosen units. The step is HarmonicResponse.step, which reads the first
coordinate of the represented Newton schedule. A positive lower bound on
the restoring slope supplies an impulse response, while an upper Lipschitz
bound alone gives stability. All comparisons are finite rational ones.
-/

namespace NewtonLimitDynamics.Diagnostic.LipschitzResponse
open HarmonicResponse

def Slopes (F : Rat → Rat) (m L : Rat) : Prop :=
  ∀ x y, y ≤ x → m*(x-y) ≤ F y - F x ∧ F y - F x ≤ L*(x-y)

private def Bounds (m L T d t : Rat) (x y : State) : Prop :=
  (2-L*t*t)*d ≤ 2*(x.1-y.1) ∧ x.1-y.1 ≤ d ∧
  m*t*(2-L*T*T)*d ≤ 2*(y.2-x.2) ∧ y.2-x.2 ≤ L*t*d

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
private theorem next {F : Rat → Rat} {m L T d t h : Rat} {x y : State}
    (law : Slopes F m L) (hm : 0 ≤ m) (hL : 0 ≤ L) (hd : 0 ≤ d)
    (win : L*T*T ≤ 2) (ht : 0 ≤ t) (hh : 0 ≤ h) (fit : t+h ≤ T)
    (prev : Bounds m L T d t x y) :
    Bounds m L T d (t+h) (step F h x) (step F h y) := by
  let X := x.1 + h*x.2
  let Y := y.1 + h*y.2
  obtain ⟨pq, qq, pv, qv⟩ := prev
  have rest := Rat.mul_nonneg (Rat.mul_nonneg hm ht)
    (Rat.mul_nonneg (show 0 ≤ 2-L*T*T by grind) hd)
  have slowing := Rat.mul_nonneg hh (show 0 ≤ y.2-x.2 by grind)
  have spent := Rat.mul_le_mul_of_nonneg_left qv hh
  have bonus := Rat.mul_nonneg (Rat.mul_nonneg hL hd) (Rat.mul_nonneg hh hh)
  have bot : (2-L*(t+h)*(t+h))*d ≤ 2*(X-Y) := by unfold X Y; grind
  have top : X-Y ≤ d := by unfold X Y; grind
  have mono := Rat.mul_nonneg (Rat.mul_nonneg hL hd)
    (Rat.mul_nonneg (show 0 ≤ T-(t+h) by grind) (show 0 ≤ T+(t+h) by grind))
  have floor : (2-L*T*T)*d ≤ 2*(X-Y) := by grind
  have pos := Rat.mul_nonneg (show 0 ≤ 2-L*T*T by grind) hd
  have ⟨a,b⟩ := law X Y (by grind)
  have af := Rat.mul_le_mul_of_nonneg_left floor (Rat.mul_nonneg hm hh)
  have lo := Rat.mul_le_mul_of_nonneg_left a hh
  have up := Rat.mul_le_mul_of_nonneg_left b hh
  have last := Rat.mul_le_mul_of_nonneg_left top (Rat.mul_nonneg hL hh)
  change Bounds _ _ _ _ _ (X, x.2+h*F X) (Y, y.2+h*F Y)
  simp only [Bounds]
  grind

-- Modern dependency score: 2/2 (M=2, H=0; transitive project theorems/axioms).
private theorem propagate {F : Rat → Rat} {m L T d : Rat}
    (law : Slopes F m L) (hm : 0 ≤ m) (hL : 0 ≤ L) (hd : 0 ≤ d) (win : L*T*T ≤ 2)
    (hs : List Rat) (pos : ∀ h ∈ hs, 0 ≤ h) (t : Rat) (ht : 0 ≤ t)
    (fit : t + hs.sum = T) (x y : State) (prev : Bounds m L T d t x y) :
    Bounds m L T d T (run F hs x) (run F hs y) := by
  induction hs generalizing t x y with
  | nil =>
    simp only [List.sum_nil, Rat.add_zero] at fit
    subst t
    exact prev
  | cons h hs ih =>
    have hh := pos h (by simp)
    have tail : ∀ s ∈ hs, 0 ≤ s := fun s mem => pos s (by simp [mem])
    have rest := elapsed_nonneg hs tail
    rw [List.sum_cons] at fit
    exact ih tail (t+h) (by grind) (by grind) _ _ (next law hm hL hd win ht hh (by grind) prev)

/-- Translate the initial relative position by d, keeping the velocity.
A positive lower slope gives a uniform lower bound at the last vertex. -/
-- Modern dependency score: 3/3 (M=3, H=0; transitive project theorems/axioms).
theorem impulse_secant {F : Rat → Rat} {m L d : Rat}
    (law : Slopes F m L) (hm : 0 ≤ m) (hL : 0 ≤ L) (hd : 0 ≤ d)
    (hs : List Rat) (pos : ∀ h ∈ hs, 0 ≤ h) (win : L*hs.sum*hs.sum ≤ 2) (q v : Rat) :
    let T := hs.sum
    let Δ := (run F hs (q,v)).2 - (run F hs (q+d,v)).2
    m*T*(2-L*T*T)*d ≤ 2*Δ ∧ Δ ≤ L*T*d := by
  have e : Bounds m L hs.sum d 0 (q+d,v) (q,v) := by simp only [Bounds]; grind
  exact (propagate law hm hL hd win hs pos 0 (by decide) (by grind) _ _ e).2.2

def Lipschitz (F : Rat → Rat) (L : Rat) : Prop :=
  ∀ x y, (F x - F y).abs ≤ L*(x-y).abs

def dist (τ : Rat) (x y : State) := (x.1-y.1).abs + τ*(x.2-y.2).abs

def growth (τ L h : Rat) := (1+h/τ)*(1+τ*L*h)

def multiplier (τ L : Rat) : List Rat → Rat
  | [] => 1
  | h :: hs => growth τ L h * multiplier τ L hs

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
private theorem triangle (x y : Rat) : (x+y).abs ≤ x.abs+y.abs := by
  unfold Rat.abs
  split <;> split <;> split <;> grind

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
private theorem abs_scale {h : Rat} (hh : 0 ≤ h) (x : Rat) :
    (h*x).abs = h*x.abs := by
  by_cases s : 0 ≤ x
  · rw [Rat.abs_of_nonneg s, Rat.abs_of_nonneg (Rat.mul_nonneg hh s)]
  · have := Rat.mul_nonneg hh (show 0 ≤ -x by grind)
    rw [Rat.abs_of_nonpos (show h*x ≤ 0 by grind), Rat.abs_of_nonpos (show x ≤ 0 by grind)]
    grind

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem growth_ge_one {τ L h : Rat} (scale : 0 < τ) (lip : 0 ≤ L) (time : 0 ≤ h) :
    1 ≤ growth τ L h := by
  unfold growth
  rw [Rat.div_def]
  have x := Rat.mul_nonneg time (Rat.le_of_lt (Rat.inv_pos.mpr scale))
  have y := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt scale) lip) time
  have z := Rat.mul_nonneg x y
  grind

-- Modern dependency score: 1/1 (M=1, H=0; transitive project theorems/axioms).
theorem multiplier_ge_one {τ L : Rat} (scale : 0 < τ) (lip : 0 ≤ L)
    (hs : List Rat) (pos : ∀ h ∈ hs, 0 ≤ h) : 1 ≤ multiplier τ L hs := by
  induction hs with
  | nil => exact Rat.le_refl
  | cons h l ih =>
    have a := growth_ge_one scale lip (pos h (by simp))
    have b := ih (fun s mem => pos s (by simp [mem]))
    have := Rat.mul_le_mul_of_nonneg_right a (show 0 ≤ multiplier τ L l by grind)
    rw [multiplier]
    grind

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
theorem stretch {τ L h u v u' v' : Rat} (scale : 0 < τ) (lip : 0 ≤ L)
    (time : 0 ≤ h) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (drift : u' ≤ u + h*v) (kick : v' ≤ v + h*L*u') :
    u' + τ*v' ≤ growth τ L h * (u+τ*v) := by
  have force := Rat.mul_le_mul_of_nonneg_left kick (Rat.le_of_lt scale)
  have extra := Rat.mul_nonneg (Rat.mul_nonneg time (Rat.le_of_lt (Rat.inv_pos.mpr scale))) hu
  have more := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt scale)
    (Rat.le_of_lt scale)) (Rat.mul_nonneg time lip)) hv
  have cancel := Rat.mul_inv_cancel τ (by grind)
  have first : u'+τ*v ≤ (1+h/τ)*(u+τ*v) := by
    rw [Rat.div_def, show (1+h*τ⁻¹)*(u+τ*v) = u+τ*v+h*v+h*τ⁻¹*u by grind]
    grind
  have second : u'+τ*v' ≤ (1+τ*L*h)*(u'+τ*v) := by grind
  have pos := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt scale) lip) time
  apply Rat.le_trans second
  rw [growth, Rat.mul_comm (1+h/τ), Rat.mul_assoc (1+τ*L*h) (1+h/τ)]
  exact Rat.mul_le_mul_of_nonneg_left first (show 0 ≤ 1+τ*L*h by grind)

-- Modern dependency score: 3/3 (M=3, H=0; transitive project theorems/axioms).
theorem stable {F : Rat → Rat} {τ L h : Rat} (law : Lipschitz F L)
    (scale : 0 < τ) (lip : 0 ≤ L) (time : 0 ≤ h) (x y : State) :
    dist τ (step F h x) (step F h y) ≤ growth τ L h * dist τ x y := by
  let q := x.1+h*x.2
  let r := y.1+h*y.2
  have a := triangle (x.1-y.1) (h*(x.2-y.2))
  rw [abs_scale time, show x.1-y.1+h*(x.2-y.2) = q-r by unfold q r; grind] at a
  have b := triangle (x.2-y.2) (h*(F q-F r))
  rw [abs_scale time, show x.2-y.2+h*(F q-F r) = x.2+h*F q-(y.2+h*F r) by grind] at b
  have c := Rat.mul_le_mul_of_nonneg_left (law q r) time
  exact stretch scale lip time Rat.abs_nonneg Rat.abs_nonneg a (by
    change (x.2+h*F q-(y.2+h*F r)).abs ≤ (x.2-y.2).abs+h*L*(q-r).abs
    grind)

-- Modern dependency score: 6/6 (M=6, H=0; transitive project theorems/axioms).
theorem stability {F : Rat → Rat} {τ L : Rat} (law : Lipschitz F L)
    (scale : 0 < τ) (lip : 0 ≤ L) (hs : List Rat) (pos : ∀ h ∈ hs, 0 ≤ h) (x y : State) :
    dist τ (run F hs x) (run F hs y) ≤ multiplier τ L hs * dist τ x y := by
  induction hs generalizing x y with
  | nil => simp only [run, multiplier, Rat.one_mul]; exact Rat.le_refl
  | cons h hs ih =>
    have tail : ∀ s ∈ hs, 0 ≤ s := fun s mem => pos s (by simp [mem])
    have m := multiplier_ge_one scale lip hs tail
    have e := Rat.mul_le_mul_of_nonneg_left (stable law scale lip (pos h (by simp)) x y)
      (show 0 ≤ multiplier τ L hs by grind)
    rw [run, run, multiplier]
    exact Rat.le_trans (ih tail _ _) (by grind)

/-- For packet deviations or relative errors whose two component norms
obey the drift and Lipschitz kick bounds. Inputs are explicit scalar
inequalities. No probability distribution is inferred from them. -/
inductive Spread (L : Rat) : List Rat → State → State → Prop
  | nil (x : State) : Spread L [] x x
  | cons {h : Rat} {hs : List Rat} {x y z : State}
      (nonneg : 0 ≤ x.1 ∧ 0 ≤ x.2)
      (drift : y.1 ≤ x.1 + h*x.2)
      (kick : y.2 ≤ x.2 + h*L*y.1)
      (tail : Spread L hs y z) : Spread L (h::hs) x z

-- Modern dependency score: 3/3 (M=3, H=0; transitive project theorems/axioms).
theorem packet_bound {τ L : Rat} (scale : 0 < τ) (lip : 0 ≤ L)
    {hs : List Rat} (pos : ∀ h ∈ hs, 0 ≤ h) {x z : State} (path : Spread L hs x z) :
    z.1 + τ*z.2 ≤ multiplier τ L hs * (x.1 + τ*x.2) := by
  induction path with
  | nil => rw [multiplier, Rat.one_mul]; exact Rat.le_refl
  | @cons h hs x y z nonneg drift kick _ ih =>
    have tail : ∀ s ∈ hs, 0 ≤ s := fun s mem => pos s (by simp [mem])
    have m := multiplier_ge_one scale lip hs tail
    have e := stretch scale lip (pos h (by simp)) nonneg.1 nonneg.2 drift kick
    rw [multiplier, Rat.mul_comm (growth τ L h), Rat.mul_assoc (multiplier τ L hs)]
    exact Rat.le_trans (ih tail) (Rat.mul_le_mul_of_nonneg_left e (by grind))

/-- The two columns of the harmonic map propagate a covariance ε I/2
by the sum of their outer products, in dimensionless mass-one units. -/
def columnSq (z : State) := z.1*z.1 + z.2*z.2

def traceCov (ε w : Rat) (hs : List Rat) : Rat :=
  ε/2*(columnSq (run (hooke w) hs (1,0)) + columnSq (run (hooke w) hs (0,1)))

-- Modern dependency score: 7/7 (M=7, H=0; transitive project theorems/axioms).
private theorem harmonic_column {w : Rat} (hw : 0 ≤ w) (hs : List Rat)
    (pos : ∀ h ∈ hs, 0 ≤ h) (z : State) (unit : z.1.abs + z.2.abs = 1) :
    columnSq (run (hooke w) hs z) ≤ multiplier 1 w hs * multiplier 1 w hs := by
  have law : Lipschitz (hooke w) w := by
    intro x y
    rw [show hooke w x - hooke w y = -(w*(x-y)) by unfold hooke; grind,
      Rat.abs_neg, abs_scale hw]
    exact Rat.le_refl
  have zero : run (hooke w) hs (0,0) = (0,0) := by
    clear pos
    induction hs with
    | nil => rfl
    | cons h hs ih =>
      rw [run, show step (hooke w) h (0,0) = (0,0) by simp only [step,hooke,Prod.mk.injEq]; grind, ih]
  have size := stability law (show (0:Rat) < 1 by decide) hw hs pos z (0,0)
  rw [zero] at size
  simp only [dist, Rat.one_mul, show ∀ x : Rat, x-0=x by intro x; grind, unit, Rat.mul_one] at size
  generalize run (hooke w) hs z = y at size ⊢
  have sq := Rat.mul_nonneg (show 0 ≤ multiplier 1 w hs - (y.1.abs + y.2.abs) by grind)
    (show 0 ≤ multiplier 1 w hs + (y.1.abs + y.2.abs) by
      have := Rat.abs_nonneg (x := y.1)
      have := Rat.abs_nonneg (x := y.2)
      grind)
  have cross := Rat.mul_nonneg (Rat.abs_nonneg (x := y.1)) (Rat.abs_nonneg (x := y.2))
  have square (u : Rat) : u.abs*u.abs = u*u := by
    unfold Rat.abs
    split <;> grind
  unfold columnSq
  rw [← square y.1, ← square y.2]
  grind

-- Modern dependency score: 8/8 (M=8, H=0; transitive project theorems/axioms).
theorem harmonic_localization {w ε : Rat} (hw : 0 ≤ w) (he : 0 ≤ ε)
    (hs : List Rat) (pos : ∀ h ∈ hs, 0 ≤ h) :
    traceCov ε w hs ≤ ε * multiplier 1 w hs * multiplier 1 w hs := by
  have a := harmonic_column hw hs pos (1,0) (by simp only [Rat.abs_zero, Rat.abs_of_nonneg (show (0:Rat) ≤ 1 by decide), Rat.add_zero])
  have b := harmonic_column hw hs pos (0,1) (by simp only [Rat.abs_zero, Rat.abs_of_nonneg (show (0:Rat) ≤ 1 by decide), Rat.zero_add])
  have u := Rat.mul_le_mul_of_nonneg_left a he
  have v := Rat.mul_le_mul_of_nonneg_left b he
  unfold traceCov
  grind

/-- A rational version of the product estimate for a short interval. -/
-- Modern dependency score: 3/3 (M=3, H=0; transitive project theorems/axioms).
private theorem short_product {τ L : Rat} (scale : 0 < τ) (lip : 0 ≤ L)
    (hs : List Rat) (pos : ∀ h ∈ hs, 0 ≤ h) :
    (1-(τ⁻¹+τ*L)*hs.sum)*multiplier τ L hs ≤ 1 := by
  have one {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) :
      (1-(a+b))*(1+a) ≤ 1-b := by
    have := Rat.mul_nonneg ha (Rat.add_nonneg ha hb)
    grind
  have inv := Rat.le_of_lt (Rat.inv_pos.mpr scale)
  have st := Rat.mul_nonneg (Rat.le_of_lt scale) lip
  induction hs with
  | nil => rw [List.sum_nil, multiplier]; grind
  | cons h hs ih =>
    have hh := pos h (by simp)
    have tail : ∀ s ∈ hs, 0 ≤ s := fun s mem => pos s (by simp [mem])
    have m := multiplier_ge_one scale lip hs tail
    have s := Rat.mul_nonneg (Rat.add_nonneg inv st) (elapsed_nonneg hs tail)
    have a := Rat.mul_nonneg hh inv
    have b := Rat.mul_nonneg st hh
    have first := one a (Rat.add_nonneg b s)
    have second := one b s
    have block : (1-(τ⁻¹+τ*L)*(h+hs.sum))*growth τ L h ≤ 1-(τ⁻¹+τ*L)*hs.sum := by
      have := Rat.mul_le_mul_of_nonneg_right first (show 0 ≤ 1+τ*L*h by grind)
      unfold growth
      rw [Rat.div_def]
      grind
    have endStep := Rat.mul_le_mul_of_nonneg_right block (show 0 ≤ multiplier τ L hs by grind)
    rw [List.sum_cons, multiplier]
    have := ih tail
    grind

-- Modern dependency score: 0 (M=0, H=0; transitive project theorems/axioms).
private theorem product_mono {a b x y : Rat} (ha : 0 ≤ a) (hx : 0 ≤ x)
    (ab : a ≤ b) (xy : x ≤ y) : a*x ≤ b*y :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ab hx)
    (Rat.mul_le_mul_of_nonneg_left xy (Rat.le_trans ha ab))

-- Modern dependency score: 3/3 (M=3, H=0; transitive project theorems/axioms).
private theorem halve {τ L : Rat} (scale : 0 < τ) (lip : 0 ≤ L)
    (hs : List Rat) (pos : ∀ h ∈ hs, 0 ≤ h) :
    let half := hs.map (fun h => h/2)
    2*half.sum = hs.sum ∧ (∀ h ∈ half, 0 ≤ h) ∧
    multiplier τ L hs ≤ multiplier τ L half * multiplier τ L half := by
  induction hs with
  | nil => simp only [List.map_nil, List.sum_nil, multiplier, List.not_mem_nil]; grind
  | cons h l ih =>
    have hh := pos h (by simp)
    have tail : ∀ s ∈ l, 0 ≤ s := fun s mem => pos s (by simp [mem])
    have half : 0 ≤ h/2 := by grind
    obtain ⟨eq,ok,bound⟩ := ih tail
    have more {x : Rat} (nonneg : 0 ≤ x) : 1+h*x ≤ (1+h/2*x)*(1+h/2*x) := by
      have := Rat.mul_nonneg (Rat.mul_nonneg hh nonneg) (Rat.mul_nonneg hh nonneg)
      grind
    have inv := Rat.le_of_lt (Rat.inv_pos.mpr scale)
    have st := Rat.mul_nonneg (Rat.le_of_lt scale) lip
    have step' : growth τ L h ≤ growth τ L (h/2)*growth τ L (h/2) := by
      have a := Rat.mul_nonneg hh inv
      have b := Rat.mul_nonneg hh st
      have := product_mono (show 0 ≤ 1+h*τ⁻¹ by grind) (show 0 ≤ 1+h*(τ*L) by grind)
        (more inv) (more st)
      simp only [growth, Rat.div_def] at this ⊢
      grind
    have a := growth_ge_one scale lip hh
    have b := multiplier_ge_one scale lip l tail
    have all := product_mono (show 0 ≤ growth τ L h by grind)
      (show 0 ≤ multiplier τ L l by grind) step' bound
    simp only [List.map_cons, List.sum_cons, multiplier, List.mem_cons]
    refine ⟨by grind, ?_, by grind⟩
    rintro x (rfl | mem)
    · exact half
    · exact ok x mem

/-- 2 raised to 2^n, written by squaring to expose the induction. -/
def cap : Nat → Rat
  | 0 => 2
  | n+1 => cap n * cap n

/-- Choose n from the time bound, independently of the mesh. The same
bound applies to every prefix. Halving here compares positive scalar
products only. It never substitutes a refined orbit for a given orbit. -/
-- Modern dependency score: 6/6 (M=6, H=0; transitive project theorems/axioms).
theorem uniform_multiplier {τ L : Rat} (scale : 0 < τ) (lip : 0 ≤ L)
    (hs : List Rat) (pos : ∀ h ∈ hs, 0 ≤ h) (n : Nat)
    (time : 2*(τ⁻¹+τ*L)*hs.sum ≤ (2:Rat)^n) :
    multiplier τ L hs ≤ cap n := by
  induction n generalizing hs with
  | zero =>
    rw [Rat.pow_zero] at time
    have large := multiplier_ge_one scale lip hs pos
    have c := Rat.mul_le_mul_of_nonneg_right time (show 0 ≤ multiplier τ L hs by grind)
    have := short_product scale lip hs pos
    rw [cap]
    grind
  | succ n ih =>
    obtain ⟨eq,ok,bound⟩ := halve scale lip hs pos
    rw [← eq, Rat.pow_succ] at time
    have a := ih _ ok (by grind)
    have b := multiplier_ge_one scale lip _ ok
    rw [cap]
    exact Rat.le_trans bound (product_mono (by grind) (by grind) a a)

/-- Kick at the left endpoint, then drift with the new velocity. -/
def kickFirst (F : Rat → Rat) (h : Rat) (x : State) : State :=
  let v := x.2+h*F x.1
  (x.1+h*v, v)

def leftRun (F : Rat → Rat) : List Rat → State → State
  | [], x => x
  | h :: hs, x => leftRun F hs (kickFirst F h x)

def Sampled (F : Rat → Rat) (A B : Rat) : List Rat → State → Prop
  | [], _ => True
  | h :: hs, y =>
    (F y.1).abs ≤ A ∧ y.2.abs ≤ B ∧ Sampled F A B hs (step F h y)

/-- Σ h_j² times the product of the subsequent amplification factors. -/
def tailCost (τ L : Rat) : List Rat → Rat
  | [] => 0
  | h :: hs => h*h*multiplier τ L hs + tailCost τ L hs

-- Modern dependency score: 2/2 (M=2, H=0; transitive project theorems/axioms).
private theorem left_stable {F : Rat → Rat} {τ L h : Rat} (law : Lipschitz F L)
    (scale : 0 < τ) (lip : 0 ≤ L) (time : 0 ≤ h) (x y : State) :
    dist τ (kickFirst F h x) (kickFirst F h y) ≤ growth τ L h * dist τ x y := by
  let v := x.2+h*F x.1
  let u := y.2+h*F y.1
  have a := triangle (x.2-y.2) (h*(F x.1-F y.1))
  rw [abs_scale time, show x.2-y.2+h*(F x.1-F y.1) = v-u by unfold v u; grind] at a
  have b := triangle (x.1-y.1) (h*(v-u))
  rw [abs_scale time, show x.1-y.1+h*(v-u) = x.1+h*v-(y.1+h*u) by grind] at b
  have c := Rat.mul_le_mul_of_nonneg_left (law x.1 y.1) time
  have kick : (v-u).abs ≤ (x.2-y.2).abs + h*L*(x.1-y.1).abs := by grind
  have s := Rat.le_of_lt scale
  have inv := Rat.le_of_lt (Rat.inv_pos.mpr scale)
  have e := Rat.mul_le_mul_of_nonneg_left kick s
  have extra := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg s s) (Rat.mul_nonneg time lip))
    (Rat.abs_nonneg (x := x.2-y.2))
  have first : (x.1-y.1).abs + τ*(v-u).abs ≤ (1+τ*L*h)*dist τ x y := by
    unfold dist
    grind
  have c' := Rat.mul_inv_cancel τ (by grind)
  have bonus := Rat.mul_nonneg (Rat.mul_nonneg time inv) (Rat.abs_nonneg (x := x.1-y.1))
  have second : dist τ (kickFirst F h x) (kickFirst F h y) ≤
      (1+h/τ)*((x.1-y.1).abs+τ*(v-u).abs) := by
    rw [Rat.div_def, show (1+h*τ⁻¹)*((x.1-y.1).abs+τ*(v-u).abs) =
      (x.1-y.1).abs+τ*(v-u).abs+h*(v-u).abs+h*τ⁻¹*(x.1-y.1).abs by grind]
    change (x.1+h*v-(y.1+h*u)).abs + τ*(v-u).abs ≤ _
    grind
  have ht := Rat.mul_nonneg time inv
  rw [growth, Rat.mul_assoc (1+h/τ) (1+τ*L*h)]
  exact Rat.le_trans second (Rat.mul_le_mul_of_nonneg_left first
    (show 0 ≤ 1+h/τ by rw [Rat.div_def]; grind))

-- Modern dependency score: 1/1 (M=1, H=0; transitive project theorems/axioms).
private theorem cell_gap {F : Rat → Rat} {τ L h A B : Rat} (law : Lipschitz F L)
    (scale : 0 < τ) (lip : 0 ≤ L) (time : 0 ≤ h) (y : State)
    (acc : (F y.1).abs ≤ A) (vel : y.2.abs ≤ B) :
    dist τ (kickFirst F h y) (step F h y) ≤ (A+τ*L*B)*(h*h) := by
  have force := law y.1 (y.1+h*y.2)
  rw [show y.1-(y.1+h*y.2) = -(h*y.2) by grind, Rat.abs_neg, abs_scale time] at force
  have dv := Rat.mul_le_mul_of_nonneg_left vel (Rat.mul_nonneg lip time)
  have e := Rat.mul_le_mul_of_nonneg_left (show (F y.1 - F (y.1+h*y.2)).abs ≤ L*h*B by grind)
    (Rat.mul_nonneg (Rat.le_of_lt scale) time)
  have p := Rat.mul_le_mul_of_nonneg_left acc (Rat.mul_nonneg time time)
  simp only [dist, kickFirst, step]
  rw [show y.1+h*(y.2+h*F y.1)-(y.1+h*y.2) = h*h*F y.1 by grind,
    show y.2+h*F y.1-(y.2+h*F (y.1+h*y.2)) = h*(F y.1-F (y.1+h*y.2)) by grind,
    abs_scale time, abs_scale (Rat.mul_nonneg time time)]
  grind

-- Modern dependency score: 1/1 (M=1, H=0; transitive project theorems/axioms).
private theorem dist_triangle {τ : Rat} (scale : 0 < τ) (x y z : State) :
    dist τ x z ≤ dist τ x y + dist τ y z := by
  have a := triangle (x.1-y.1) (y.1-z.1)
  have b := triangle (x.2-y.2) (y.2-z.2)
  rw [show x.1-y.1+(y.1-z.1) = x.1-z.1 by grind] at a
  rw [show x.2-y.2+(y.2-z.2) = x.2-z.2 by grind] at b
  have := Rat.mul_le_mul_of_nonneg_left b (Rat.le_of_lt scale)
  unfold dist
  grind

-- Modern dependency score: 7/7 (M=7, H=0; transitive project theorems/axioms).
theorem ordering {F : Rat → Rat} {τ L A B : Rat} (law : Lipschitz F L)
    (scale : 0 < τ) (lip : 0 ≤ L) (hs : List Rat) (pos : ∀ h ∈ hs, 0 ≤ h)
    (x y : State) (bounds : Sampled F A B hs y) :
    dist τ (leftRun F hs x) (run F hs y) ≤
      multiplier τ L hs * dist τ x y + (A+τ*L*B)*tailCost τ L hs := by
  induction hs generalizing x y with
  | nil => simp only [leftRun, run, multiplier, tailCost]; grind
  | cons h hs ih =>
    have time := pos h (by simp)
    have tail : ∀ s ∈ hs, 0 ≤ s := fun s mem => pos s (by simp [mem])
    rw [Sampled] at bounds
    have a := left_stable law scale lip time x y
    have b := cell_gap law scale lip time y bounds.1 bounds.2.1
    have c := dist_triangle scale (kickFirst F h x) (kickFirst F h y) (step F h y)
    have m := multiplier_ge_one scale lip hs tail
    have one : dist τ (kickFirst F h x) (step F h y) ≤
        growth τ L h * dist τ x y + (A+τ*L*B)*(h*h) := by grind
    have e := Rat.mul_le_mul_of_nonneg_left one (show 0 ≤ multiplier τ L hs by grind)
    rw [leftRun, run, multiplier, tailCost]
    exact Rat.le_trans (ih tail _ _ bounds.2.2) (by grind)

/-- The finite rational target H2 in Navstokgap's Lean verification note,
with assumptions on the drift-first path alone. -/
-- Modern dependency score: 8/8 (M=8, H=0; transitive project theorems/axioms).
theorem same_launch {F : Rat → Rat} {τ L A B : Rat} (law : Lipschitz F L)
    (scale : 0 < τ) (lip : 0 ≤ L) (hs : List Rat) (pos : ∀ h ∈ hs, 0 ≤ h)
    (y : State) (bounds : Sampled F A B hs y) :
    dist τ (leftRun F hs y) (run F hs y) ≤ (A+τ*L*B)*tailCost τ L hs := by
  have e := ordering law scale lip hs pos y y bounds
  rw [show dist τ y y = 0 by unfold dist; rw [show y.1-y.1=0 by grind,
    show y.2-y.2=0 by grind, Rat.abs_zero]; grind] at e
  grind

/-- Uniform first-order control for the ordering cost. The n in
uniform_multiplier can be chosen once for all schedules up to time T. -/
-- Modern dependency score: 3/3 (M=3, H=0; transitive project theorems/axioms).
theorem mesh_cost {τ L δ : Rat} (scale : 0 < τ) (lip : 0 ≤ L)
    (mesh : 0 ≤ δ) (hs : List Rat) (pos : ∀ h ∈ hs, 0 ≤ h)
    (fine : ∀ h ∈ hs, h ≤ δ) :
    tailCost τ L hs ≤ δ*hs.sum*multiplier τ L hs := by
  induction hs with
  | nil => rw [tailCost, List.sum_nil]; grind
  | cons h hs ih =>
    have hh := pos h (by simp)
    have tail : ∀ s ∈ hs, 0 ≤ s := fun s mem => pos s (by simp [mem])
    have rest := ih tail (fun s mem => fine s (by simp [mem]))
    have m := multiplier_ge_one scale lip hs tail
    have g := growth_ge_one scale lip hh
    have a := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right
      (fine h (by simp)) hh) (show 0 ≤ multiplier τ L hs by grind)
    have b := Rat.mul_le_mul_of_nonneg_right g (Rat.mul_nonneg
      (Rat.mul_nonneg mesh (elapsed_nonneg (h::hs) pos)) (show 0 ≤ multiplier τ L hs by grind))
    rw [List.sum_cons] at b
    rw [tailCost, List.sum_cons, multiplier]
    grind

end NewtonLimitDynamics.Diagnostic.LipschitzResponse
