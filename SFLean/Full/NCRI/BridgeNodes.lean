module

public import SFLean.Full.NCRI.GainNodes

@[expose] public section

/-! Deterministic-obstacle Euclidean supply; all trials are free, P:5163–5187. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators Classical
namespace SFLean.Full.NCRI

def wienerSize (w : SFLean.Full.Defs.Paths.Direction 1 → SFLean.Full.Defs.Paths.Noise) : ℝ :=
  ∑ j : Fin 3, ‖SFLean.Full.Defs.Paths.wienerPath (w (0,j))‖
def regularityMean : ℝ := ∫ w, (1+12*wienerSize w)^3
  ∂SFLean.Full.Defs.Paths.independentNoise 1
def regularityThreshold : ℝ := 64*((Real.exp 1-1)*regularityMean+1)
def bridgeSpatial (s : Spatial) : Prop := spatialRanges s ∧ regularityThreshold ≤ s.Creg
def scaleRestrictions (s : Spatial) (D α t C : ℝ) : Prop :=
  let r := α/D
  let τ := t/(⌈t/r^2⌉₊ : ℝ)
  r^2/2 ≤ τ ∧ τ ≤ D⁻¹/2 ∧ D⁻¹ < t/4 ∧ r*D ^ (1/12 : ℝ) < 1 ∧
    C*τ/t ≤ r ∧ r < 3*closeScale s D/4 ∧ 2*closeScale s D < 1 ∧ r < 1/32
def RegularityMomentStatement : Prop :=
  Integrable (fun w => (1+12*wienerSize w)^3)
    (SFLean.Full.Defs.Paths.independentNoise 1) ∧ 0 < regularityThreshold
def ScaleThresholdStatement : Prop :=
  ∀ s : Spatial, bridgeSpatial s → ∀ t ∈ Ioc (0 : ℝ) 1, ∀ C : ℝ, 0 ≤ C →
    ∃ D₀ : ℝ, 2 < D₀ ∧ ∀ D ≥ D₀, ∀ α ∈ Icc (s.alpha0/2) (2*s.alpha0),
      scaleRestrictions s D α t C
def TestMeasurabilityStatement : Prop :=
  ∀ (s : Spatial) (H D α t : ℝ), bridgeSpatial s → 2 < D → 0 < α → 0 < t →
    (∀ z : R3, Measurable (bridgeArea z)) ∧
    (∀ v : Cell, MeasurableSet (confinedRegular s D α t v)) ∧
    (∀ c : Path, MeasurableSet (collision (α/D) c)) ∧
    ∀ (N : ℕ) (v : Cell), MeasurableSet {x : ConfigurationPath N | certificate s H D α t v x}
def FreeTrialStatement : Prop :=
  ∀ t : ℝ, 0 < t → ∀ y z u : R3,
    IsProbabilityMeasure (trial t y z u) ∧
    (∀ᵐ w ∂trial t y z u, w 0 = y ∧ w (clampTime (1/2)) = u ∧ w 1 = z) ∧
    Measurable (fun u : R3 => trial t y z u)
def FreeRegularTailStatement : Prop :=
  ∀ s : Spatial, bridgeSpatial s → ∀ q : ℝ, 0 < q → ∀ (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1),
    ∃ Ct D₀ : ℝ, 0 < Ct ∧ 2 < D₀ ∧ ∀ D ≥ D₀,
    ∀ α ∈ Icc (s.alpha0/2) (2*s.alpha0), ∀ v w : Cell, target v w →
    ∀ y ∈ cell v, ∀ z : R3, dist z (center v) ≤ 3 →
    (∀ u ∈ cell w, trial t y z u {p | ¬regular s D α t p} ≤ ENNReal.ofReal (Ct*D^(-q))) ∧
    bridgeLaw ⟨2*t, mul_pos (by norm_num) ht.1⟩ y z {p | ¬regular s D α t p} ≤ ENNReal.ofReal (Ct*D^(-q))
def FreeConfinementStatement : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t ∈ Ioc (0 : ℝ) 1,
    ∀ v w : Cell, target v w → ∀ y ∈ cell v, ∀ z : R3, dist z (center v) ≤ 3 →
    ∀ u ∈ cell w, trial t y z u {p | ∃ a : Time, 10 < dist (p a) (center v)} ≤
      ENNReal.ofReal (C*Real.exp (-c/t))
def GaussianPackingStatement : Prop :=
  ∀ ell b : ℝ, 0 < ell → 0 < b → ∃ C : ℝ, 0 < C ∧
    ∀ D : ℝ, 2 < D → ∀ m : ℕ, 1 ≤ m → ell*D/2 ≤ (m : ℝ) →
    ∀ y : Fin m → R3,
    (∀ i j, i ≠ j → b*D ^ (-(1/3) : ℝ) < dist (y i) (y j)) →
    ∀ z : R3, ∀ a : ℝ, 0 < a →
      (m : ℝ)⁻¹ * ∑ i, (4*Real.pi*a) ^ (-(3/2) : ℝ)*
        Real.exp (-dist (y i) z^2/(4*a)) ≤ C*(1+1/(D*a ^ (3/2 : ℝ)))

def hitDuring (r a b : ℝ) (c : Path) : Set Path :=
  {p | ∃ u : Time, a ≤ u.val ∧ u.val ≤ b ∧ dist (p u) (c u) ≤ r}
def localList (s : Spatial) (D : ℝ) (v : Cell) {m : ℕ} (Y Z : Fin m → R3) : Prop :=
  (∀ i, Y i ∈ cell v ∧ dist (Z i) (center v) ≤ 3) ∧
  (∀ i j, i ≠ j → closeScale s D < dist (Y i) (Y j) ∧
    closeScale s D < dist (Z i) (Z j))
def separatedObstacle (s : Spatial) (D : ℝ) {m : ℕ} (Y Z : Fin m → R3)
    (excluded : Option (Fin m)) (c : Path) : Prop :=
  ∀ i : Fin m, some i ≠ excluded → closeScale s D < dist (Y i) (c 0) ∧
    closeScale s D < dist (Z i) (c 1)
def trialFamily {m : ℕ} (t : ℝ) (ht : 0 < t) (Y Z : Fin m → R3)
    (w : Cell) (P : Fin m → Measure Path) : Prop :=
  (∀ i, P i = averagedTrial t (Y i) (Z i) w) ∨
    (∀ i, P i = bridgeLaw ⟨2*t, by positivity⟩ (Y i) (Z i))
def meanHit {m : ℕ} (P : Fin m → Measure Path) (excluded : Option (Fin m))
    (event : Set Path) : ℝ≥0∞ :=
  (m : ℝ≥0∞)⁻¹ * ∑ i : Fin m, if some i = excluded then 0 else P i event
/-- Endpoint omission retains the original divisor m. -/
def HalfCollisionStatement (a b : ℝ) : Prop :=
  ∀ s : Spatial, bridgeSpatial s → ∃ C : ℝ, 0 < C ∧
    ∀ (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1), ∃ D₀ : ℝ, 2 < D₀ ∧ ∀ D ≥ D₀,
    ∀ α ∈ Icc (s.alpha0/2) (2*s.alpha0), ∀ m : ℕ, 1 ≤ m → s.ell*D/2 ≤ (m : ℝ) →
    ∀ v w : Cell, target v w → ∀ Y Z : Fin m → R3, localList s D v Y Z →
    ∀ excluded : Option (Fin m), ∀ c : Path, regular s D α t c →
    separatedObstacle s D Y Z excluded c → ∀ P : Fin m → Measure Path,
    trialFamily t ht.1 Y Z w P →
    meanHit P excluded (confinedRegular s D α t v ∩ hitDuring (α/D) a b c) ≤
      ENNReal.ofReal (C*t*(α/D)+C*(α/D)*D ^ (1/4 : ℝ)/(D*Real.sqrt (D⁻¹)))
def AveragedCollisionStatement : Prop :=
  HalfCollisionStatement 0 (1/2) → HalfCollisionStatement (1/2) 1 →
  ∀ s : Spatial, bridgeSpatial s → ∃ C : ℝ, 0 < C ∧
    ∀ (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1), ∃ D₀ : ℝ, 2 < D₀ ∧ ∀ D ≥ D₀,
    ∀ α ∈ Icc (s.alpha0/2) (2*s.alpha0), ∀ m : ℕ, 1 ≤ m → s.ell*D/2 ≤ (m : ℝ) →
    ∀ v w : Cell, target v w → ∀ Y Z : Fin m → R3, localList s D v Y Z →
    ∀ excluded : Option (Fin m), ∀ c : Path, regular s D α t c →
    separatedObstacle s D Y Z excluded c → ∀ P : Fin m → Measure Path,
    trialFamily t ht.1 Y Z w P →
    meanHit P excluded (confinedRegular s D α t v ∩ collision (α/D) c) ≤
      ENNReal.ofReal (C*t*(α/D)+C*(α/D)*D ^ (1/4 : ℝ)/(D*Real.sqrt (D⁻¹)))
def SingleCollisionStatement : Prop :=
  ∀ s : Spatial, bridgeSpatial s → ∃ C : ℝ, 0 < C ∧
    ∀ (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1), ∃ D₀ : ℝ, 2 < D₀ ∧ ∀ D ≥ D₀,
    ∀ α ∈ Icc (s.alpha0/2) (2*s.alpha0), ∀ v w : Cell, target v w →
    ∀ y ∈ cell v, ∀ z : R3, dist z (center v) ≤ 3 → ∀ c : Path,
    regular s D α t c → closeScale s D < dist y (c 0) → closeScale s D < dist z (c 1) →
    averagedTrial t y z w (confinedRegular s D α t v ∩ collision (α/D) c) ≤
      ENNReal.ofReal (C*α*(t/D+D ^ (-(1/4) : ℝ)))

/-- Three deterministic losses from the literal certificate; no supply hypothesis is used. -/
def EligibleCountStatement : Prop :=
  ∀ (s : Spatial) (H D α t : ℝ), spatialRanges s → 2 < D → 0 < α → 0 < t →
    ∀ (N : ℕ) (v : Cell) (x : ConfigurationPath N), certificate s H D α t v x →
    ((starters v (x 0)).card : ℝ) ≤ H*D ∧
      s.ell*D/2 ≤ ((eligibleLabels s D α t v x).card : ℝ)
def UsefulListStatement : Prop :=
  ∀ s : Spatial, bridgeSpatial s → ∀ H : ℝ, 0 < H →
    ∃ tbar ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) tbar,
    ∃ D₀ : ℝ, 2 < D₀ ∧ ∀ D ≥ D₀, ∀ α ∈ Icc (s.alpha0/2) (2*s.alpha0),
    ∀ (N : ℕ) (v : Cell) (x : ConfigurationPath N),
    ((visitors v x).card : ℝ) ≤ H*D →
    (∀ i, visits v i x → regular s D α t (particle x i)) →
    ∀ I : Finset (Fin N), (∀ i ∈ I, eligible s D α t v x i) →
    s.ell*D/2 ≤ (I.card : ℝ) →
    (9/10 : ℝ)*(I.card : ℝ) ≤ ((I.filter (useful s D α t v x)).card : ℝ)

end SFLean.Full.NCRI
