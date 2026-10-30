module

public import SFLean.Full.NCRI.SlabGain

@[expose] public section

/-! Elementary geometry and the rotation-uniform common volume threshold. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.NCRI

theorem container_volume : VolumeStatement := by
  intro Ω hΩ
  haveI : Measure.IsAddHaarMeasure leb := by
    unfold leb SFLean.Full.Defs.Paths.euclideanLebesgue
    infer_instance
  have hf : leb Ω < ⊤ := hΩ.2.1.measure_lt_top
  have hp : 0 < leb Ω := hΩ.1.measure_pos leb hΩ.2.2
  exact ⟨hΩ.1.measurableSet, hf.ne, ENNReal.toReal_pos hp.ne' hf.ne⟩

theorem interior_ball : InteriorBallStatement := by
  intro Ω hΩ
  obtain ⟨x, hx⟩ := hΩ.2.2
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hΩ.1 x hx
  refine ⟨x, ε/4, by positivity, ?_⟩
  intro y hy
  apply hsub
  have hd := Metric.mem_closedBall.mp hy
  apply Metric.mem_ball.mpr
  linarith

theorem height_bounds : HeightBoundsStatement := by
  intro R K hR h20
  have hRK : 0 ≤ R*(K : ℝ) := mul_nonneg hR.le (Nat.cast_nonneg _)
  have hs : 0 < Real.sqrt 3 := by positivity
  have hs1 : 1 ≤ Real.sqrt 3 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs1739 : Real.sqrt 3 < 1.739 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  let x := 2*R*(K : ℝ)/Real.sqrt 3
  have hx0 : 0 ≤ x := div_nonneg (by nlinarith) hs.le
  have hxlow : (1.15 : ℝ)*(R*K) ≤ x := by
    dsimp [x]
    have hdiv := div_le_div_of_nonneg_left (by nlinarith : 0 ≤ 2*R*(K : ℝ)) hs hs1739.le
    have hn : (1.15 : ℝ)*(R*K) ≤ 2*R*K/1.739 := by
      rw [le_div_iff₀ (by norm_num)]
      nlinarith
    exact hn.trans hdiv
  have hxupper : x ≤ 2*R*K := by
    dsimp [x]
    rw [div_le_iff₀ hs]
    nlinarith
  have hf2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by linarith : (2 : ℝ) ≤ x)
  have hflo := Nat.lt_floor_add_one x
  have hfhi := Nat.floor_le hx0
  change R*(K : ℝ) ≤ ((⌊x⌋₊-2 : ℕ) : ℝ) ∧ ((⌊x⌋₊-2 : ℕ) : ℝ) ≤ 2*R*K
  rw [Nat.cast_sub hf2]
  norm_num only [Nat.cast_ofNat]
  constructor <;> linarith

theorem common_threshold : CommonThresholdStatement := by
  intro hShape hHeight Ω R δ H₀ hΩ hR
  let B : ℝ := max 64 (max (H₀ : ℝ) (max 128 (128*62000*areaError δ.val (lowerRowMass (δ.val/2)))))
  obtain ⟨K₀, hK₀⟩ := exists_nat_ge (max 8 (max (shapeScale Ω) (B/R)))
  have h8 : 8 ≤ K₀ := by
    have h8r : (8 : ℝ) ≤ K₀ := (le_max_left _ _).trans hK₀
    exact_mod_cast h8r
  refine ⟨K₀, h8, ?_⟩
  intro K hK Q
  have hKreal : (K₀ : ℝ) ≤ (K.val : ℝ) := by exact_mod_cast hK
  have hbase : max 8 (max (shapeScale Ω) (B/R)) ≤ (K.val : ℝ) := hK₀.trans hKreal
  have hBR : B/R ≤ (K.val : ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans hbase)
  have hB : B ≤ R*K.val := by
    have hmul := (div_le_iff₀ hR).mp hBR
    nlinarith
  have h64 : 64 ≤ R*K.val := (le_max_left _ _).trans hB
  have hH := (hHeight R K.val hR (by linarith)).1
  have hH₀ : (H₀ : ℝ) ≤ (height R K.val : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (hB.trans hH)
  have h128 : (128 : ℝ) ≤ (height R K.val : ℝ) :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans (hB.trans hH)
  have h128nat : 128 ≤ height R K.val := by exact_mod_cast h128
  have hn := (SFLean.Skeleton.nH_bound h128nat).1
  have hC : 128*62000*areaError δ.val (lowerRowMass (δ.val/2)) ≤ (height R K.val : ℝ) :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans (hB.trans hH)
  have hscale : shapeScale (rotate Q Ω) ≤ (K.val : ℝ) := by
    rw [(hShape Ω Q hΩ).2.2]
    exact (le_max_left _ _).trans ((le_max_right _ _).trans hbase)
  exact ⟨hscale, h64, by exact_mod_cast hH₀, h128nat, by nlinarith⟩

end SFLean.Full.NCRI
