module

public import SFLean.Full.NCRI.LocalNodes

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators Classical

namespace SFLean.Full.W.LNX042
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem cell_radius_one {v : Cell} {x : R3} (hx : x ∈ cell v) :
    dist x (center v) ≤ 1 := by
  have hcoord (c : Fin 3) : (x c - (v c : ℝ)) ^ 2 ≤ (1/4 : ℝ) := by
    have hc := hx c
    nlinarith [hc.1, hc.2]
  have hsum : ‖x - center v‖ ^ 2 ≤ (3/4 : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      ∑ c : Fin 3, ((x - center v) c)^2 ≤ ∑ _ : Fin 3, (1/4 : ℝ) := by
        exact Finset.sum_le_sum fun c _ => hcoord c
      _ = 3/4 := by norm_num
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (x - center v)]

theorem active_interior {p : Parameters} {v : Cell} (hv : v ∈ active p) :
    interior (dilate (side p) p.Ω) 64 v := by
  classical
  unfold active at hv
  split_ifs at hv with h
  · exact h.mem_toFinset.mp hv
  · simp at hv

theorem RetainedRangeStatement_holds :
    SFLean.Full.NCRI.Local.RetainedRangeStatement := by
  intro p hp E hE i hi j hj w hw s
  have hstart := (hE.2.2 i hi).1
  have hactive := (hE.2.2 i hi).2
  have hpath := (SFLean.Full.NCRI.Local.half_range p _ _ w hw.1 hw.2.1).2 s
  have hdist : dist (w s) (center (anchor p E i)) ≤ 61 := by
    have hcell := cell_radius_one hstart
    have htri := dist_triangle (w s) (w 0) (center (anchor p E i))
    rw [dist_eq_norm] at htri
    rw [hw.1.1] at htri
    have hcell' : ‖E.1.1 i - center (anchor p E i)‖ ≤ 1 := hcell
    simp only [dist_eq_norm] at *
    rw [hw.1.1] at hpath
    linarith
  exact ⟨hdist, interior_closedBall (active_interior hactive) (by norm_num)
    (Metric.mem_closedBall.mpr hdist)⟩

end SFLean.Full.W.LNX042
