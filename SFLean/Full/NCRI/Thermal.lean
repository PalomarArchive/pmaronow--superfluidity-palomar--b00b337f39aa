module

public import SFLean.Full.NCRI.Vocabulary

@[expose] public section

/-! The six literal container tests, free midpoint trials, and the sole thermal input.
Closed visiting balls are used throughout, as in Plan S §3.2.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.NCRI

def clampTime (a : ℝ) : Time :=
  ⟨min 1 (max 0 a), le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
def reverseTime (a : Time) : Time :=
  ⟨1-a.val, by constructor <;> linarith [a.property.1, a.property.2]⟩
def closeScale (s : Spatial) (D : ℝ) : ℝ := s.b*D ^ (-(1/3) : ℝ)
def meshCount (D α t : ℝ) : ℕ := 2*⌈t/(α/D)^2⌉₊
def meshTime {q : ℕ} (j : Fin q) (s : Time) : Time :=
  ⟨((j : ℝ)+s.val)/(q : ℝ), by
    have hq : (0 : ℝ) < q := by exact_mod_cast j.pos
    refine ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) s.property.1) hq.le,
      (div_le_one hq).mpr ?_⟩
    have hj : (j : ℝ)+1 ≤ (q : ℝ) := by exact_mod_cast j.isLt
    linarith [s.property.2]⟩
def meshPath {q : ℕ} (j : Fin q) (z : Path) : Path :=
  ⟨fun s => z (meshTime j s), by unfold meshTime; fun_prop⟩
def diameter (a b : Time) (z : Path) : ℝ := Metric.diam (z '' Icc a b)
def regular (s : Spatial) (D α t : ℝ) (z : Path) : Prop :=
  (∀ j : Fin (meshCount D α t),
    diameter 0 1 (meshPath j z)/(α/D) ≤ D ^ (1/12 : ℝ)) ∧
  ((meshCount D α t : ℝ)⁻¹ * ∑ j : Fin (meshCount D α t),
    (1+diameter 0 1 (meshPath j z)/(α/D))^3 ≤ s.Creg) ∧
  diameter 0 (clampTime (D⁻¹/(2*t))) z ≤ closeScale s D/8 ∧
  diameter (reverseTime (clampTime (D⁻¹/(2*t)))) 1 z ≤ closeScale s D/8
def particle {N : ℕ} (x : ConfigurationPath N) (i : Fin N) : Path :=
  SFLean.Full.Defs.Paths.containerParticlePath N x i
def starters {N : ℕ} (v : Cell) (X : Fin N → R3) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun i => X i ∈ cell v)
def closeLabels {N : ℕ} (s : Spatial) (D : ℝ) (v : Cell)
    (X : Fin N → R3) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun i => dist (X i) (center v) ≤ 5 ∧
    ∃ j : Fin N, j ≠ i ∧ dist (X i) (X j) ≤ closeScale s D)
def visits {N : ℕ} (v : Cell) (i : Fin N) (x : ConfigurationPath N) : Prop :=
  ∃ t : Time, dist (x t i) (center v) ≤ 12
def visitors {N : ℕ} (v : Cell) (x : ConfigurationPath N) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun i => visits v i x)
def longVisitors {N : ℕ} (v : Cell) (x : ConfigurationPath N) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun i => visits v i x ∧ 1 < diameter 0 1 (particle x i))
/-- Definition 8.4, P:3326–3346, with Euclidean distances and both endpoint counts. -/
def certificate {N : ℕ} (s : Spatial) (H D α t : ℝ) (v : Cell)
    (x : ConfigurationPath N) : Prop :=
  s.ell*D ≤ ((starters v (x 0)).card : ℝ) ∧
  ((closeLabels s D v (x 0)).card : ℝ) < s.theta*D ∧
  ((closeLabels s D v (x 1)).card : ℝ) < s.theta*D ∧
  ((visitors v x).card : ℝ) ≤ H*D ∧
  (∀ i, visits v i x → regular s D α t (particle x i)) ∧
  ((longVisitors v x).card : ℝ) < s.theta*D
def eligible {N : ℕ} (s : Spatial) (D α t : ℝ) (v : Cell)
    (x : ConfigurationPath N) (i : Fin N) : Prop :=
  x 0 i ∈ cell v ∧ dist (x 1 i) (center v) ≤ 3 ∧
  (∀ j, j ≠ i → closeScale s D < dist (x 0 i) (x 0 j) ∧
    closeScale s D < dist (x 1 i) (x 1 j)) ∧
  regular s D α t (particle x i) ∧ ∀ u : Time, dist (x u i) (center v) ≤ 10
def eligibleLabels {N : ℕ} (s : Spatial) (D α t : ℝ) (v : Cell)
    (x : ConfigurationPath N) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (eligible s D α t v x)

def sliceTime (β δ : Duration) (u : Time) : Time :=
  clampTime ((δ.val/β.val)*u.val)
def slicePath (β δ : Duration) {N : ℕ} (x : ConfigurationPath N) : ConfigurationPath N :=
  ⟨fun t => x (sliceTime β δ t), by unfold sliceTime clampTime; fun_prop⟩
/-- The actual first-slab path marginal, with physical collision and wall killing. -/
def slabLaw (Ω : Set R3) (N : ℕ) (L : Length) (r : ℝ) (T : Temperature)
    (δ : Duration) : Measure (ConfigurationPath N) :=
  (law Ω N L r T).map (fun x => slicePath (beta T) δ x.2)
def jointAt (s : Spatial) (p H t D₀ : ℝ) : Prop :=
  ∀ Ω : Set R3, geometric Ω → ∀ K : LatticeScale,
    shapeScale Ω ≤ (K.val : ℝ) → ∀ N : ℕ, 1 ≤ N →
    ∀ α : ℝ, α ∈ Icc (s.alpha0/2) (2*s.alpha0) → ∀ T : Temperature,
    let D := density Ω N (latticeLength K)
    D₀ ≤ D → 2 < D → T.val ≤ s.alpha0/(16*Real.log D) →
    ∀ ht : 0 < t, 2*t < T.val⁻¹ → ∀ A : Finset Cell,
    (∀ v ∈ A, interior (dilate (latticeLength K) Ω) 64 v) →
    slabLaw Ω N (latticeLength K) (α/D) T ⟨2*t, by positivity⟩
      {x | ∀ v ∈ A, ¬certificate s H D α t v x} ≤ ENNReal.ofReal (p^A.card)
/-- Plan S §3.2: H and the time cutoff precede D₀ and every container. -/
def ContainerJointSupplyStatement (s : Spatial) : Prop :=
  ∀ p ∈ Ioo (0 : ℝ) 1, ∃ H : ℝ, 0 < H ∧ ∃ tbar ∈ Ioc (0 : ℝ) 1,
    ∀ t ∈ Ioc (0 : ℝ) tbar, ∃ D₀ : ℝ, 2 < D₀ ∧ jointAt s p H t D₀

abbrev Noise3 := Fin 3 → C(Time, ℝ)
def noise3 : Measure Noise3 :=
  Measure.pi (fun _ => SFLean.Full.Defs.Paths.bridgeLaw)
def pin (f : C(Time, ℝ)) : C(Time, ℝ) :=
  f - f 0 • (1-SFLean.Full.Defs.Paths.timeMap) - f 1 • SFLean.Full.Defs.Paths.timeMap
def leftTime (u : Time) : Time :=
  ⟨min (2*u.val) 1, le_min (mul_nonneg (by norm_num) u.property.1) zero_le_one,
    min_le_right _ _⟩
def rightTime (u : Time) : Time :=
  ⟨max (2*u.val-1) 0, le_max_right _ _, max_le (by linarith [u.property.2]) zero_le_one⟩
def leg (t : ℝ) (y z : R3) (w : Noise3) : Path :=
  ⟨fun u => (1-u.val) • y + u.val • z + Real.sqrt (2*t) •
    WithLp.toLp 2 (fun c => pin (w c) u), by unfold pin; fun_prop⟩
def trialPath (t : ℝ) (y z u : R3) (w : Noise3 × Noise3) : Path :=
  ⟨fun v => leg t y u w.1 (leftTime v) +
    leg t z u w.2 (reverseTime (rightTime v)) - u, by
      unfold leg pin leftTime rightTime reverseTime
      fun_prop⟩
def trial (t : ℝ) (y z u : R3) : Measure Path :=
  (noise3.prod noise3).map (trialPath t y z u)
def averagedTrial (t : ℝ) (y z : R3) (v : Cell) : Measure Path :=
  (leb.restrict (cell v)).bind (trial t y z)
def target (v w : Cell) : Prop :=
  v = w ∨ ∃ c : Fin 3, (w = fun j => v j + if j = c then 1 else 0) ∨
    (w = fun j => v j - if j = c then 1 else 0)
def confinedRegular (s : Spatial) (D α t : ℝ) (v : Cell) : Set Path :=
  {z | regular s D α t z ∧ ∀ u : Time, dist (z u) (center v) ≤ 10}
def collision (r : ℝ) (c : Path) : Set Path :=
  {z | ∃ u : Time, dist (z u) (c u) ≤ r}
def successful {N : ℕ} (s : Spatial) (D α t : ℝ) (v : Cell)
    (x : ConfigurationPath N) (i : Fin N) : Set Path :=
  {z | z ∈ confinedRegular s D α t v ∧
    ∀ j : Fin N, j ≠ i → z ∉ collision (α/D) (particle x j)}
def useful {N : ℕ} (s : Spatial) (D α t : ℝ) (v : Cell)
    (x : ConfigurationPath N) (i : Fin N) : Prop :=
  ∀ w : Cell, target v w → ENNReal.ofReal (99/100 : ℝ) ≤
    leb {u | u ∈ cell w ∧ ENNReal.ofReal (9/10 : ℝ) ≤
      trial t (x 0 i) (x 1 i) u (successful s D α t v x i)}
def usefulLabels {N : ℕ} (s : Spatial) (D α t : ℝ) (v : Cell)
    (x : ConfigurationPath N) : Finset (Fin N) := by
  classical
  exact (eligibleLabels s D α t v x).filter (useful s D α t v x)

end SFLean.Full.NCRI
