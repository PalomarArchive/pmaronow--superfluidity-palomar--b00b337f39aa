module

public import SFLean.W.AMM33.Geometry

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.CMM33
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab

theorem container_ball_volume (U : Set R3) (y : R3) (r : ℝ) (hr : 0 < r) :
    positionLaw (.container U) 1 {X | ‖X 0-y‖ < 3*r} =
      ENNReal.ofReal (36*Real.pi*r^3) := by
  have he : MeasurePreserving (fun X : Start 1 => X 0)
      (positionLaw (.container U) 1) euclideanLebesgue :=
    measurePreserving_piUnique _
  change positionLaw (.container U) 1
    ((fun X : Start 1 => X 0) ⁻¹' Metric.ball y (3*r)) = _
  rw [he.measure_preimage measurableSet_ball.nullMeasurableSet,
    euclideanLebesgue, OrthonormalBasis.addHaar_eq_volume,
    EuclideanSpace.volume_ball_fin_three,
    ← ENNReal.ofReal_pow (show 0 ≤ 3*r by positivity),
    ← ENNReal.ofReal_mul (show 0 ≤ (3*r)^3 by positivity)]
  congr 1
  ring

theorem container_neighborhood_subset_balls (U : Set R3) (A : Finset Site)
    (hA : A.Nonempty) (n : ℕ) :
    {X : Start 1 | X 0 ∈ neighborhood (.container U) A n} ⊆
      ⋃ v ∈ A, {X | ‖X 0-center v‖ < 3*(34*((n:ℝ)+1))} := by
  intro X hX
  have hne : {a : ℝ | ∃ v ∈ A,
      a = distance (.container U) (X 0) (center v)}.Nonempty := by
    obtain ⟨v, hv⟩ := hA
    exact ⟨_, v, hv, rfl⟩
  have hb : BddBelow {a : ℝ | ∃ v ∈ A,
      a = distance (.container U) (X 0) (center v)} := by
    refine ⟨0, ?_⟩
    rintro a ⟨v, hv, rfl⟩
    exact norm_nonneg _
  obtain ⟨d, ⟨v, hv, rfl⟩, hd⟩ := (csInf_lt_iff hb hne).mp hX
  apply mem_iUnion.mpr
  refine ⟨v, mem_iUnion.mpr ⟨hv, ?_⟩⟩
  change ‖X 0-center v‖ < _ at hd
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  change ‖X 0-center v‖ < _
  linarith

theorem neighborhood_volume_bound (g : Geometry) (A : Finset Site)
    (hA : A.Nonempty) (n : ℕ) :
    positionLaw g 1 {X | X 0 ∈ neighborhood g A n} ≤
      ENNReal.ofReal (AMM33.volumeConstant*A.card*((n:ℝ)+1)^3) := by
  cases g with
  | torus L => exact AMM33.neighborhood_volume_bound L A hA n
  | container U =>
    calc
      _ ≤ positionLaw (.container U) 1
          (⋃ v ∈ A, {X | ‖X 0-center v‖ < 3*(34*((n:ℝ)+1))}) :=
        measure_mono (container_neighborhood_subset_balls U A hA n)
      _ ≤ ∑ v ∈ A, positionLaw (.container U) 1
          {X | ‖X 0-center v‖ < 3*(34*((n:ℝ)+1))} :=
        measure_biUnion_finset_le _ _
      _ = ∑ _v ∈ A, ENNReal.ofReal (36*Real.pi*(34*((n:ℝ)+1))^3) := by
        apply Finset.sum_congr rfl
        intro v hv
        exact container_ball_volume U _ _ (by positivity)
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        unfold AMM33.volumeConstant
        ring

end SFLean.Full.W.CMM33
