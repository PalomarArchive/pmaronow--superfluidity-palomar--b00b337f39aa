module

public import SFLean.Full.Defs.Paths.AreaNodes
public import Mathlib.Tactic.Module

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.W.PATH006
open SFLean.Full.Defs.Paths

theorem continuous_particle (N : ℕ) (i : Fin N) :
    Continuous (fun x : ContainerPath N => containerParticlePath N x i) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ContainerPath N × Time => p.1 p.2 i)
  fun_prop

theorem measurable_area (hB : AreaBorelStatement) (N : ℕ) (o : R3) :
    Measurable (area N o) := by
  exact Finset.measurable_sum _ fun i _ =>
    (hB o).1.comp ((continuous_particle N i).measurable.comp measurable_snd)

def crossLeft (v : R3) : R3 →ₗ[ℝ] R3 :=
  (crossProduct (WithLp.ofLp v)).withLpMap 2

theorem crossLeft_apply (v w : R3) : crossLeft v w = cross3 v w := rfl

theorem cross3_sub_left (u v w : R3) :
    cross3 (u - v) w = cross3 u w - cross3 v w := by
  change WithLp.toLp 2 (crossProduct (WithLp.ofLp u - WithLp.ofLp v) (WithLp.ofLp w)) = _
  rw [map_sub, LinearMap.sub_apply, WithLp.toLp_sub]
  rfl

theorem leftSum_origin (m : ℕ) (o o' : R3) (x : C(Time, R3)) :
    singleLeftSum m o' x = singleLeftSum m o x -
      (1/2 : ℝ) • cross3 (o' - o) (x oneTime - x zeroTime) := by
  have hmesh0 : meshTime m 0 = zeroTime := by
    apply Subtype.ext
    simp [meshTime, zeroTime]
  have hmesh1 : meshTime m (2^m) = oneTime := by
    apply Subtype.ext
    simp [meshTime, oneTime]
  have htel : ∑ k ∈ Finset.range (2^m),
      (x (meshTime m (k+1)) - x (meshTime m k)) = x oneTime - x zeroTime := by
    simpa only [hmesh0, hmesh1] using
      Finset.sum_range_sub (fun k => x (meshTime m k)) (2^m)
  unfold singleLeftSum
  have hterms : ∀ k : ℕ,
      cross3 (x (meshTime m k) - o') (x (meshTime m (k+1)) - x (meshTime m k)) =
      cross3 (x (meshTime m k) - o) (x (meshTime m (k+1)) - x (meshTime m k)) -
      cross3 (o' - o) (x (meshTime m (k+1)) - x (meshTime m k)) := by
    intro k
    rw [show x (meshTime m k) - o' = (x (meshTime m k) - o) - (o' - o) by abel,
      cross3_sub_left]
  simp_rw [hterms]
  rw [Finset.sum_sub_distrib, smul_sub]
  congr 1
  change (1/2 : ℝ) • ∑ k ∈ Finset.range (2^m),
      crossLeft (o' - o) (x (meshTime m (k+1)) - x (meshTime m k)) =
    (1/2 : ℝ) • crossLeft (o' - o) (x oneTime - x zeroTime)
  rw [← map_sum, htel]

theorem singleArea_of_tendsto (o : R3) (x : C(Time, R3)) (v : R3)
    (hv : Tendsto (fun m => singleLeftSum m o x) atTop (𝓝 v)) : singleArea o x = v := by
  classical
  have hex : ∃ w, Tendsto (fun m => singleLeftSum m o x) atTop (𝓝 w) := ⟨v, hv⟩
  unfold singleArea
  rw [ite_eq_left hex]
  exact tendsto_nhds_unique (Classical.epsilon_spec hex) hv

theorem singleArea_origin (o o' : R3) (x : C(Time, R3))
    (hx : ∃ v, Tendsto (fun m => singleLeftSum m o x) atTop (𝓝 v)) :
    singleArea o' x = singleArea o x -
      (1/2 : ℝ) • cross3 (o' - o) (x oneTime - x zeroTime) := by
  obtain ⟨v, hv⟩ := hx
  rw [singleArea_of_tendsto o x v hv]
  apply singleArea_of_tendsto
  simp_rw [leftSum_origin (o := o) (o' := o')]
  exact hv.sub_const ((1/2 : ℝ) • cross3 (o' - o) (x oneTime - x zeroTime))

theorem area_origin (N : ℕ) (o : R3) (s : ContainerSample N)
    (hend : containerClosedEndpoints N s)
    (hconv : ∀ i, ∃ v, Tendsto (fun m => singleLeftSum m o
      (containerParticlePath N s.2 i)) atTop (𝓝 v)) :
    ∀ o' : R3, area N o s = area N o' s := by
  intro o'
  classical
  change ∀ i, s.2 oneTime i = s.2 zeroTime (s.1.val i) at hend
  let π : Equiv.Perm (Fin N) := Equiv.ofBijective s.1.val s.1.property
  have he : ∑ i, (s.2 oneTime i - s.2 zeroTime i) = 0 := by
    simp_rw [hend, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (Equiv.sum_comp π (fun i => s.2 zeroTime i))
  unfold area
  simp_rw [singleArea_origin o o' _ (hconv _), Finset.sum_sub_distrib,
    ← Finset.smul_sum]
  change _ = _ - (1/2 : ℝ) • ∑ i, cross3 (o' - o)
    (s.2 oneTime i - s.2 zeroTime i)
  simp_rw [← crossLeft_apply]
  rw [← map_sum, he, map_zero, smul_zero, sub_zero]

end SFLean.Full.W.PATH006
