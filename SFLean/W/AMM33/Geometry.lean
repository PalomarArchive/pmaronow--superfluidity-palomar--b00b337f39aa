module

public import SFLean.Full.Contrib.AMM.TraceLeaves
public import SFLean.W.PATH028.Haar
public import SFLean.W.PATH030.StartLaw
public import SFLean.W.NIX007.CenteredCube
public import SFLean.W.NIX008.EuclideanVolumeTransfer

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.AMM33
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab

def volumeConstant : ℝ := 36*Real.pi*34^3

theorem volumeConstant_pos : 0 < volumeConstant := by
  unfold volumeConstant
  positivity

theorem position_project_preserving (L : Length) :
    MeasurePreserving (fun X : Start 1 => project L (X 0))
      (startLaw 1 L) (SFLean.Full.Normal.singleLaw L) := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  have he : MeasurePreserving (fun X : Start 1 => X 0)
      (startLaw 1 L) (SFLean.Full.W.PATH030.cubeLaw L) := by
    rw [SFLean.Full.W.PATH030.startLaw_pi]
    exact measurePreserving_funUnique _ (Fin 1)
  have hp : MeasurePreserving (project L) (SFLean.Full.W.PATH030.cubeLaw L)
      (SFLean.Full.Normal.singleLaw L) := by
    simpa only [SFLean.Full.Normal.singleLaw,
      SFLean.Full.W.NIX007.circleLaw_eq_standard,
      SFLean.Full.W.PATH028.circleLebesgue, SFLean.Full.W.PATH030.cubeLaw] using
      SFLean.Full.W.PATH028.project_preserving L
  exact hp.comp he

theorem position_ball_bound (L : Length) (y : Torus L) (r : ℝ) (hr : 0 < r) :
    startLaw 1 L {X | torusDistance L (project L (X 0)) y < 3*r} ≤
      ENNReal.ofReal (36*Real.pi*r^3) := by
  have hball := (SFLean.Full.W.NIX008.EuclideanVolumeTransferStatement_holds
    SFLean.Full.W.NIX007.CenteredCubeStatement_holds).1 L r hr y
  change (SFLean.Full.Normal.singleLaw L)
    {z | torusDistance L z y < 3*r} ≤ _ at hball
  have hm : MeasurableSet {z : Torus L | torusDistance L z y < 3*r} := by
    apply IsOpen.measurableSet
    apply isOpen_lt _ continuous_const
    unfold torusDistance
    fun_prop
  rwa [← (position_project_preserving L).measure_preimage hm.nullMeasurableSet] at hball

theorem neighborhood_subset_balls (L : Length) (A : Finset Site) (hA : A.Nonempty)
    (n : ℕ) :
    {X : Start 1 | X 0 ∈ neighborhood (.torus L) A n} ⊆
      ⋃ v ∈ A, {X | torusDistance L (project L (X 0)) (project L (center v)) <
        3*(34*((n:ℝ)+1))} := by
  intro X hX
  have hne : {a : ℝ | ∃ v ∈ A, a = distance (.torus L) (X 0) (center v)}.Nonempty := by
    obtain ⟨v, hv⟩ := hA
    exact ⟨_, v, hv, rfl⟩
  have hb : BddBelow {a : ℝ | ∃ v ∈ A,
      a = distance (.torus L) (X 0) (center v)} := by
    refine ⟨0, ?_⟩
    rintro a ⟨v, hv, rfl⟩
    exact Real.sqrt_nonneg _
  obtain ⟨d, ⟨v, hv, rfl⟩, hd⟩ := (csInf_lt_iff hb hne).mp hX
  apply mem_iUnion.mpr
  refine ⟨v, mem_iUnion.mpr ⟨hv, ?_⟩⟩
  change distance (.torus L) (X 0) (center v) < _
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  linarith

theorem neighborhood_volume_bound (L : Length) (A : Finset Site) (hA : A.Nonempty)
    (n : ℕ) :
    positionLaw (.torus L) 1 {X | X 0 ∈ neighborhood (.torus L) A n} ≤
      ENNReal.ofReal (volumeConstant*A.card*((n:ℝ)+1)^3) := by
  change startLaw 1 L _ ≤ _
  calc
    _ ≤ startLaw 1 L (⋃ v ∈ A, {X | torusDistance L (project L (X 0))
        (project L (center v)) < 3*(34*((n:ℝ)+1))}) :=
      measure_mono (neighborhood_subset_balls L A hA n)
    _ ≤ ∑ v ∈ A, startLaw 1 L {X | torusDistance L (project L (X 0))
        (project L (center v)) < 3*(34*((n:ℝ)+1))} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _v ∈ A, ENNReal.ofReal (36*Real.pi*(34*((n:ℝ)+1))^3) :=
      Finset.sum_le_sum (fun v _ => position_ball_bound L _ _ (by positivity))
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      unfold volumeConstant
      ring

end SFLean.Full.W.AMM33
