module

public import SFLean.Full.NCRI.InsertionRefinements

@[expose] public section

noncomputable section
open Set
namespace SFLean.Full.W.LNX029
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

lemma dist_le_diameterOn (z : Path) (A : Set Time) (s t : Time)
    (hs : s ∈ A) (ht : t ∈ A) : dist (z s) (z t) ≤ diameterOn z A := by
  apply Metric.dist_le_diam_of_mem
    ((isCompact_range z.continuous).isBounded.subset (image_subset_range z A))
    (mem_image_of_mem z hs) (mem_image_of_mem z ht)

lemma separated_paths_at (z w : Path) (A : Set Time) (a s : Time) (c r : ℝ)
    (ha : a ∈ A) (hs : s ∈ A) (hz : diameterOn z A ≤ c/8)
    (hw : diameterOn w A ≤ c/8) (hsep : c < dist (w a) (z a))
    (hr : r < 3*c/4) : r < dist (z s) (w s) := by
  have hzs := dist_le_diameterOn z A a s ha hs
  have hws := dist_le_diameterOn w A s a hs ha
  have htri := dist_triangle4 (z a) (z s) (w s) (w a)
  rw [dist_comm (z a) (w a)] at htri
  linarith

theorem EndpointExclusionStatement_holds :
    SFLean.Full.NCRI.Local.EndpointExclusionStatement := by
  intro p hp E _ hsep i hi j hj k _ hki l _ hlj z hz w hw
  rcases hp with ⟨_, _, _, _, hD, _, _, _, hscale, _, _⟩
  have hfrac : 0 ≤ (D p)⁻¹/(2*p.t.val) :=
    div_nonneg (inv_nonneg.mpr (by linarith))
      (mul_nonneg (by norm_num) p.t.property.le)
  have hr : r p < 3*closeScale p.spatial (D p)/4 := hscale.2.2.2.2.2.1
  rintro ⟨s, hs, hhit⟩
  rcases hs with hs | hs
  · have hzero : (0 : Time) ∈ firstWindow p := by
      change (0 : ℝ) ≤ _
      exact hfrac
    have hstart : closeScale p.spatial (D p) < dist (w 0) (z 0) := by
      rw [hw.1.1, hz.1.1]
      exact hsep.1 i hi k hki
    exact (not_le_of_gt (separated_paths_at z w (firstWindow p) 0 s _ _
      hzero hs hz.1.2.2.2.2 hw.1.2.2.2.2 hstart hr)) hhit
  · have hone : (1 : Time) ∈ lastWindow p := by
      change 1 - _ ≤ (1 : ℝ)
      linarith
    have hfinish : closeScale p.spatial (D p) < dist (w 1) (z 1) := by
      rw [hw.2.1, hz.2.1.1]
      exact hsep.2 j hj l hlj
    exact (not_le_of_gt (separated_paths_at z w (lastWindow p) 1 s _ _
      hone hs hz.2.1.2.2.2.2 hw.2.2.2.2.2 hfinish hr)) hhit

end SFLean.Full.W.LNX029
