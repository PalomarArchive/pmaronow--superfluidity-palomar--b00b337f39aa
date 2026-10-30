module

public import SFLean.W.LNX020.Geometry

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators

namespace SFLean.Full.W.LNX020
open SFLean.Full.NCRI

theorem area_reference (y : R3) (w : Path)
    (hw : SFLean.Full.Area.converges 0 w) :
    bridgeArea 0 w = bridgeArea y w + (1/2 : ℝ)*cross y (w 1-w 0) := by
  have hd := SFLean.Full.Area.dyadic_reference
    SFLean.Full.W.ARW004.PolygonReferenceStatement_holds SFLean.Full.Area.dyadic_polygon
  have h := SFLean.Full.Area.limit_reference hd y 0 w
  have heq := congrArg (fun a : R3 => a 2) (h.2 (h.1.mp hw))
  have hz : SFLean.Full.Defs.Paths.zeroTime = (0 : Time) := by ext; rfl
  have ho : SFLean.Full.Defs.Paths.oneTime = (1 : Time) := by ext; rfl
  rw [hz, ho] at heq
  simpa [bridgeArea, cross, PiLp.add_apply, PiLp.smul_apply] using heq

theorem supported_label_sum {N m : ℕ} (label : ℕ → Fin N) (f : Fin N → ℝ)
    (hinj : Set.InjOn label (Iio m))
    (hz : ∀ i, (∀ k < m, label k ≠ i) → f i = 0) :
    (∑ i : Fin N, f i) = ∑ k ∈ Finset.range m, f (label k) := by
  classical
  calc
    _ = ∑ i ∈ (Finset.range m).image label, f i := by
      apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro i hi hn
      apply hz i
      intro k hk heq
      exact hn (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, heq⟩)
    _ = _ := Finset.sum_image (fun k hk l hl h =>
      hinj (Finset.mem_range.mp hk) (Finset.mem_range.mp hl) h)

theorem increment_sum {N : ℕ} (r : Move N) (hr : validMove r) :
    increment r = ∑ k ∈ Finset.range (routeLength r),
      (bridgeArea 0 (particle (destination r) (routeLabel r k)) -
        bridgeArea 0 (particle (source r) (routeLabel r k))) := by
  unfold increment slabArea
  rw [← Finset.sum_sub_distrib]
  apply supported_label_sum _ _ hr.2.1
  intro i hi
  rw [hr.2.2.2.2 i hi, sub_self]

theorem move_area_decomposition {N : ℕ} (r : Move N) (hr : validMove r)
    (hs : hasArea (source r)) (ht : hasArea (destination r)) :
    increment r =
      (1/2 : ℝ)*(∑ k ∈ Finset.range (routeLength r),
        cross (source r 0 (routeLabel r k))
          (source r 1 (routeLabel r ((k+1)%routeLength r)) -
            source r 1 (routeLabel r k))) +
      ∑ k ∈ Finset.range (routeLength r),
        (bridgeArea (source r 0 (routeLabel r k)) (particle (destination r) (routeLabel r k)) -
          bridgeArea (source r 0 (routeLabel r k)) (particle (source r) (routeLabel r k))) := by
  rw [increment_sum r hr, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  let i := routeLabel r k
  have hsource := area_reference (source r 0 i) (particle (source r) i) (hs i)
  have htarget := area_reference (source r 0 i) (particle (destination r) i) (ht i)
  have hstart := hr.2.2.2.1 i
  have hend := (hr.2.2.1 k (Finset.mem_range.mp hk)).2.2.2
  change destination r 1 i = _ at hend
  change bridgeArea 0 (particle (source r) i) = _ at hsource
  change bridgeArea 0 (particle (destination r) i) = _ at htarget
  change bridgeArea 0 (particle (source r) i) =
    bridgeArea (source r 0 i) (particle (source r) i) +
      (1/2 : ℝ)*cross (source r 0 i) (source r 1 i-source r 0 i) at hsource
  change bridgeArea 0 (particle (destination r) i) =
    bridgeArea (source r 0 i) (particle (destination r) i) +
      (1/2 : ℝ)*cross (source r 0 i) (destination r 1 i-destination r 0 i) at htarget
  rw [hstart, hend] at htarget
  rw [hsource, htarget]
  simp [cross_formula, PiLp.sub_apply]
  ring

theorem MovePointwiseStatement_holds : SFLean.Full.NCRI.MovePointwiseStatement := by
  intro N r hr hs ht
  have hg := deterministic_gain (routeLength r) (by have := hr.1; omega)
    (fun k => center (routeVertex r k)) (fun k => source r 0 (routeLabel r k))
    (fun k => source r 1 (routeLabel r k))
    (fun k hk => cell_error (hr.2.2.1 k hk).1)
    (fun k hk => by
      rw [← dist_eq_norm, dist_comm]
      exact le_of_eq (hr.2.2.1 k hk).2.1)
    (fun k hk => by
      rw [← dist_eq_norm, dist_comm]
      exact (hr.2.2.1 k hk).2.2.1)
  have hbudget : -sourceAreaCost r-targetAreaCost r ≤
      ∑ k ∈ Finset.range (routeLength r),
        (bridgeArea (source r 0 (routeLabel r k)) (particle (destination r) (routeLabel r k)) -
          bridgeArea (source r 0 (routeLabel r k)) (particle (source r) (routeLabel r k))) := by
    unfold sourceAreaCost targetAreaCost
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro k hk
    linarith [neg_abs_le (bridgeArea (source r 0 (routeLabel r k))
        (particle (destination r) (routeLabel r k))),
      le_abs_self (bridgeArea (source r 0 (routeLabel r k))
        (particle (source r) (routeLabel r k)))]
  have har : routeArea r = (1/2 : ℝ)*
      ∑ k ∈ Finset.range (routeLength r),
        cross (center (routeVertex r k)) (center (routeVertex r ((k+1)%routeLength r))) := by
    simp [routeArea, polygonArea, cross, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply]
  rw [move_area_decomposition r hr hs ht, har]
  unfold lengthReal
  linarith

end SFLean.Full.W.LNX020
