module

public import SFLean.Full.NCRI.PhysicalNodes
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators Pointwise
namespace SFLean.Full.W.LNX053
open SFLean.Full.NCRI

theorem ball_size (x : R3) {a : ℝ} (ha : 0 ≤ a) :
    leb.real (Metric.closedBall x a) = (4 * Real.pi / 3) * a^3 := by
  unfold leb SFLean.Full.Defs.Paths.euclideanLebesgue Measure.real
  rw [OrthonormalBasis.addHaar_eq_volume, EuclideanSpace.volume_closedBall_fin_three]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal ha,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
  ring

theorem separated_points (U : Set R3) (a : ℝ) (ha : 0 ≤ a) (_hU : leb U ≠ ⊤) :
    ∀ n : ℕ, (n : ℝ) * (4 * Real.pi / 3) * a^3 < leb.real U →
      ∃ X : Fin n → R3, (∀ i, X i ∈ U) ∧
        ∀ i j, i ≠ j → a < dist (X i) (X j) := by
  classical
  have : Measure.IsAddHaarMeasure leb := by
    unfold leb SFLean.Full.Defs.Paths.euclideanLebesgue
    infer_instance
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro hn
    have hc : 0 ≤ (4 * Real.pi / 3) * a^3 := by positivity
    have hn' : (n : ℝ) * (4 * Real.pi / 3) * a^3 < leb.real U := by
      push_cast at hn
      nlinarith
    obtain ⟨X, hX, hsep⟩ := ih hn'
    let B : Set R3 := ⋃ i, Metric.closedBall (X i) a
    have hfinite : leb B ≠ ⊤ :=
      (Bornology.isBounded_iUnion.mpr (fun i => Metric.isBounded_closedBall)).measure_lt_top.ne
    have hbound : leb.real B ≤ (n : ℝ) * (4 * Real.pi / 3) * a^3 := by
      calc
        leb.real B ≤ ∑ i : Fin n, leb.real (Metric.closedBall (X i) a) :=
          measureReal_iUnion_fintype_le _
        _ = (n : ℝ) * (4 * Real.pi / 3) * a^3 := by simp [ball_size _ ha]; ring
    have hnsub : ¬ U ⊆ B := by
      intro hsub
      have hle := measureReal_mono (μ := leb) hsub hfinite
      linarith
    obtain ⟨y, hy, hyB⟩ := Set.not_subset.mp hnsub
    have hysep (i : Fin n) : a < dist y (X i) := by
      have hnot : y ∉ Metric.closedBall (X i) a :=
        fun h => hyB (Set.mem_iUnion.mpr ⟨i, h⟩)
      simpa only [Metric.mem_closedBall, not_le] using hnot
    refine ⟨Fin.cons y X, ?_, ?_⟩
    · intro i
      exact Fin.cases hy (fun j => hX j) i
    · intro i j hij
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact (hij rfl).elim
      · simpa using hysep _
      · simpa [dist_comm] using hysep _
      · simpa using hsep _ _ (fun h => hij (congrArg Fin.succ h))

theorem dilated_size (Ω : Set R3) (L : Length) (hΩ : geometric Ω) :
    leb (dilate L Ω) ≠ ⊤ ∧ leb.real (dilate L Ω) = L.val^3 * size Ω := by
  have : Measure.IsAddHaarMeasure leb := by
    unfold leb SFLean.Full.Defs.Paths.euclideanLebesgue
    infer_instance
  have hfinite : leb Ω ≠ ⊤ := hΩ.2.1.measure_lt_top.ne
  change leb (L.val • Ω) ≠ ⊤ ∧ _
  rw [Measure.addHaar_smul_of_nonneg leb L.property.le]
  constructor
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite
  · change (leb (L.val • Ω)).toReal = _
    rw [Measure.addHaar_smul_of_nonneg leb L.property.le, ENNReal.toReal_mul]
    simp [size, ENNReal.toReal_ofReal, L.property.le]

theorem PackingStatement_holds : SFLean.Full.NCRI.PackingStatement := by
  intro Ω L a N hΩ ha hpack
  obtain ⟨hfinite, hsize⟩ := dilated_size Ω L hΩ
  obtain ⟨X, hX, hsep⟩ := separated_points (dilate L Ω) a ha.le hfinite N
    (by rwa [hsize])
  exact ⟨X, hX, fun i j hij => by simpa only [dist_eq_norm] using hsep i j hij⟩

end SFLean.Full.W.LNX053
