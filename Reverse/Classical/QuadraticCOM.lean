import Reverse.Classical.NewtonLaws

/-!
PHYSICAL STAGE:
  A free centre of mass on the zero-invC fibre, with prescribed impulses.
MATHEMATICAL CONTENT:
  Rational centres. Polarize the kinetic energy already supplied by the
  fibre to define velocity, then construct the four classical records.
INPUT PARAMETERS:
  A stable particle sector and its zero-invC fibre, including positive
  masses. Initial data, times and prescribed impulses are represented points
  and fractions. The unit increments below use fixed momentum units.
OUTPUT PARAMETERS:
  A NewtonInterface for this model, and a bound for one coordinate's
  dimensionless free Gaussian covariance on a finite interval.
PROVED HERE:
  Exact velocity from the energy difference, the free orbit, additive
  impulse, the four record fields and the finite covariance calculation.
ASSUMED HERE:
  The model uses Hamiltonian transport by the energy gradient, external
  momentum translations and an initial covariance ε I/2. Their quantum
  realization is a written comparison in Navstokgap. The trajectory
  record alone contains no packet or localization estimate.
OPEN PROBLEMS USED:
  No derivation of the stable sector or its wave dynamics is attempted.
NEXT REDUCTION:
  The existing Newton interface. The general Reverse chain is unchanged.
STATUS: modern model theorem on the supplied fibre. Original finite
  comparison (6.1 Sol Max, 12 December 2026), for issues 7 and 8.
-/

namespace Reverse.Classical.QuadraticCOM
open Reverse.Matter Reverse.RelativisticQM Reverse.NonRelativistic Reverse.Newton
open NewtonLimitDynamics NewtonLimitDynamics.Polygon.TimeSubdivision

variable {I : MatterInputs} {M : HasStableNeutralMatter I} {S : StableParticleSector M}

def shift (p : Point) (x y : Rat) : Point :=
  (Fraction.ofRat (p.1.toRat+x), Fraction.ofRat (p.2.toRat+y))

/-- The symmetric difference is exact at any step for a quadratic.
Use the unit step on each axis. -/
def slope (Z : HasZeroInvCFibre S) (b : M.Body) (p : Point) (x y : Rat) : Rat :=
  ((Z.fibre.kinetic b (shift p x y)).toRat -
   (Z.fibre.kinetic b (shift p (-x) (-y))).toRat)/2

def velocity (Z : HasZeroInvCFibre S) (b : M.Body) (p : Point) : Point :=
  (Fraction.ofRat (slope Z b p 1 0), Fraction.ofRat (slope Z b p 0 1))

theorem fibre_slope (Z : HasZeroInvCFibre S) (b : M.Body) (p : Point) (x y : Rat) :
    slope Z b p x y = (x*p.1.toRat + y*p.2.toRat)/(M.body b).mass.toRat := by
  have law (u : Point) := (Fraction.equiv_iff_toRat _ _).mp (kinetic_energy_on_fibre Z b u)
  have m := (Fraction.positive_iff_toRat _).mp (M.body b).mass_positive
  unfold slope
  rw [law, law]
  simp only [Fraction.toRat_quotient, normSq, twice, shift, Fraction.toRat_add,
    Fraction.toRat_mul, Fraction.toRat_ofRat, Fraction.toRat_ofInt, Rat.intCast_ofNat]
  have ne : (M.body b).mass.toRat ≠ 0 := by grind
  have nd : 2*(M.body b).mass.toRat ≠ 0 := by grind
  grind

theorem velocity_value (Z : HasZeroInvCFibre S) (b : M.Body) (p : Point) :
    (velocity Z b p).1.toRat = p.1.toRat/(M.body b).mass.toRat ∧
    (velocity Z b p).2.toRat = p.2.toRat/(M.body b).mass.toRat := by
  simp only [velocity, Fraction.toRat_ofRat, fibre_slope]
  grind

def orbit (Z : HasZeroInvCFibre S) : HasLocalizedCOMTrajectory M where
  position b q p t := pointAdd q (pointScale t (velocity Z b p))
  momentum _ _ p _ := p
  position_initial := by
    intro b q p
    simp only [pointEquiv, Fraction.equiv_iff_toRat, pointAdd, pointScale,
      Fraction.toRat_add, Fraction.toRat_mul, Fraction.toRat_ofInt, Rat.intCast_zero]
    grind
  position_time_congr := by
    intro b q p t s eq
    rw [Fraction.equiv_iff_toRat] at eq
    simp only [pointEquiv, Fraction.equiv_iff_toRat, pointAdd, pointScale,
      Fraction.toRat_add, Fraction.toRat_mul, eq, and_self]

def free (Z : HasZeroInvCFibre S) : HasFreeCOMDynamics (orbit Z) where
  velocity := velocity Z
  momentum_conserved := by
    intro b q p t
    exact ⟨Fraction.equiv_refl _, Fraction.equiv_refl _⟩
  uniform_increment := by
    intro b q p t s
    simp only [orbit, pointEquiv, Fraction.equiv_iff_toRat, pointAdd, pointScale,
      Fraction.toRat_add, Fraction.toRat_mul]
    grind

theorem massLaw (Z : HasZeroInvCFibre S) : HasMomentumVelocityRelation (free Z) := by
  constructor
  ·
    intro b p r eq
    have vp := velocity_value Z b p
    have vr := velocity_value Z b r
    simp only [free, pointEquiv, Fraction.equiv_iff_toRat] at eq ⊢
    grind
  ·
    intro b v
    have vp := velocity_value Z b (pointScale (M.body b).mass v)
    have m := (Fraction.positive_iff_toRat _).mp (M.body b).mass_positive
    have ne : (M.body b).mass.toRat ≠ 0 := by grind
    simp only [free, pointEquiv, Fraction.equiv_iff_toRat, pointScale, Fraction.toRat_mul] at vp ⊢
    grind

def impulses (M : HasStableNeutralMatter I) : HasImpulseDynamics M where
  kick _ := pointAdd
  momentum_additive _ _ _ := ⟨Fraction.equiv_refl _, Fraction.equiv_refl _⟩

/-- No additional centre-of-mass records appear among the input arguments. -/
def fromFibre (Z : HasZeroInvCFibre S) (b : M.Body) : NewtonInterface :=
  newtonInterface (massLaw Z) (impulses M) b

/-- Symmetrized covariance of one dimensionless pair. -/
structure Cov where
  qq : Rat
  qp : Rat
  pp : Rat

def drift (s : Rat) (c : Cov) : Cov :=
  ⟨c.qq + 2*s*c.qp + s*s*c.pp, c.qp + s*c.pp, c.pp⟩

def gaussian (ε : Rat) : Cov := ⟨ε/2, 0, ε/2⟩

/-- A list of (duration, prescribed impulse) cells. A momentum translation
does not change a centered covariance. -/
def propagate (m : Rat) : List (Rat × Rat) → Cov → Cov
  | [], c => c
  | (t,_)::rest, c => propagate m rest (drift (t/m) c)

def elapsed (hs : List (Rat × Rat)) : Rat := (hs.map Prod.fst).sum

theorem covariance (m : Rat) (hs : List (Rat × Rat)) (c : Cov) :
    propagate m hs c = drift (elapsed hs/m) c := by
  induction hs generalizing c with
  | nil =>
    cases c
    simp only [propagate, elapsed, List.map_nil, List.sum_nil, drift, Cov.mk.injEq]
    grind
  | cons h hs ih =>
    obtain ⟨t,J⟩ := h
    rw [propagate, ih]
    simp only [elapsed, List.map_cons, List.sum_cons, drift, Cov.mk.injEq, Rat.div_def]
    grind

/-- Uniform in every subdivision and every prescribed impulse, including
any prefix whose total time lies in [0,T]. No inverse-c limit is taken. -/
theorem localization {m ε T : Rat} (hm : 0 < m) (he : 0 ≤ ε)
    (hs : List (Rat × Rat)) (lo : 0 ≤ elapsed hs) (hi : elapsed hs ≤ T) :
    let c := propagate m hs (gaussian ε)
    c.qq*c.pp - c.qp*c.qp = ε*ε/4 ∧
      c.qq+c.pp ≤ ε/2 * (2 + (T/m)*(T/m)) := by
  have sq := Rat.mul_nonneg (show 0 ≤ T-elapsed hs by grind) (show 0 ≤ T+elapsed hs by grind)
  have inv := Rat.le_of_lt (Rat.inv_pos.mpr hm)
  have diff := Rat.mul_nonneg sq (Rat.mul_nonneg he (Rat.mul_nonneg inv inv))
  rw [covariance]
  simp only [gaussian, drift, Rat.div_def]
  grind

end Reverse.Classical.QuadraticCOM
