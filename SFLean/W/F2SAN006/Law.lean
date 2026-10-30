module

public import SFLean.W.F2SAN006.Support

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.F2SAN006
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Slab

def commonDensity (q : Parameters) (x : Path q.N) : ℝ≥0∞ :=
  (partition q)⁻¹ * symmetricKernel q.geometry q.N (radius q) (beta q-delta q)
    (x oneTime) (x zeroTime) *
    (survival q.geometry q.N (radius q)).indicator (fun _ => 1) x

def purifiedDensity (q : Parameters) (z : Path q.N × Start q.N) : ℝ≥0∞ :=
  (partition q)⁻¹ *
    symmetricKernel q.geometry q.N (radius q) (beta q/2-q.t) z.2 (z.1 zeroTime) *
    symmetricKernel q.geometry q.N (radius q) (beta q/2-q.t) (z.1 oneTime) z.2 *
    (survival q.geometry q.N (radius q)).indicator (fun _ => 1) z.1

theorem measurable_commonDensity (q : Parameters) (hg : IsOpen (physicalRegion q.geometry)) :
    Measurable (commonDensity q) := by
  have he : Measurable (fun x : Path q.N => (x oneTime, x zeroTime)) :=
    (ContinuousMap.measurable_eval oneTime).prodMk (ContinuousMap.measurable_eval zeroTime)
  exact ((measurable_symmetricKernel _ _ _ _ hg).comp
    (f := fun x : Path q.N => (x oneTime, x zeroTime)) he).const_mul _ |>.mul
      (measurable_const.indicator (survival_open _ _ _ hg).measurableSet)

theorem measurable_purifiedDensity (q : Parameters) (hg : IsOpen (physicalRegion q.geometry)) :
    Measurable (purifiedDensity q) := by
  have hleft : Measurable (fun z : Path q.N × Start q.N => (z.2, z.1 zeroTime)) :=
    measurable_snd.prodMk ((ContinuousMap.measurable_eval zeroTime).comp measurable_fst)
  have hright : Measurable (fun z : Path q.N × Start q.N => (z.1 oneTime, z.2)) :=
    ((ContinuousMap.measurable_eval oneTime).comp measurable_fst).prodMk measurable_snd
  exact (((measurable_symmetricKernel _ _ _ _ hg).comp
    (f := fun z : Path q.N × Start q.N => (z.2, z.1 zeroTime)) hleft).const_mul _).mul
      ((measurable_symmetricKernel _ _ _ _ hg).comp
        (f := fun z : Path q.N × Start q.N => (z.1 oneTime, z.2)) hright) |>.mul
          ((measurable_const.indicator (survival_open _ _ _ hg).measurableSet).comp measurable_fst)

theorem purifiedDensity_integral (q : Parameters) (hq : basicRanges q)
    (hg : IsOpen (physicalRegion q.geometry)) (x : Path q.N) :
    (∫⁻ U, purifiedDensity q (x,U) ∂positionLaw q.geometry q.N) = commonDensity q x := by
  classical
  have ht : 0 < beta q/2-q.t := by
    have hb := hq.2.2.2.2.2.2.2.2
    unfold delta at hb
    linarith
  have he : (beta q/2-q.t) + (beta q/2-q.t) = beta q-delta q := by unfold delta; ring
  by_cases hx : x ∈ survival q.geometry q.N (radius q)
  · have hm : Measurable (fun U : Start q.N =>
        symmetricKernel q.geometry q.N (radius q) (beta q/2-q.t) (x oneTime) U *
          symmetricKernel q.geometry q.N (radius q) (beta q/2-q.t) U (x zeroTime)) :=
      (measurable_symmetricKernel _ _ _ _ hg).of_uncurry_left.mul
        (measurable_symmetricKernel _ _ _ _ hg).of_uncurry_right
    have hf : (fun U => purifiedDensity q (x,U)) = fun U => (partition q)⁻¹ *
        (symmetricKernel q.geometry q.N (radius q) (beta q/2-q.t) (x oneTime) U *
          symmetricKernel q.geometry q.N (radius q) (beta q/2-q.t) U (x zeroTime)) := by
      funext U
      simp only [purifiedDensity, indicator_of_mem hx, mul_one]
      rw [symmetric_symmetry q.geometry q.N (radius q) (beta q/2-q.t) hg U (x zeroTime)]
      ac_rfl
    rw [hf, lintegral_const_mul _ hm, symmetric_split _ _ _ _ _ hg ht ht, he]
    simp only [commonDensity, indicator_of_mem hx, mul_one]
  · simp [purifiedDensity, commonDensity, hx]

theorem map_fst_density {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [SFinite ν]
    (f : A × B → ℝ≥0∞) (g : A → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g)
    (h : ∀ x, (∫⁻ y, f (x,y) ∂ν) = g x) :
    ((μ.prod ν).withDensity f).map Prod.fst = μ.withDensity g := by
  apply Measure.ext_of_lintegral
  intro φ hφ
  have hφfst : Measurable (fun z : A × B => φ z.1) := hφ.comp measurable_fst
  rw [lintegral_map hφ measurable_fst,
    lintegral_withDensity_eq_lintegral_mul _ hf hφfst,
    lintegral_prod _ (hf.mul hφfst).aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hg hφ]
  apply lintegral_congr
  intro x
  have hfx : Measurable (fun y => f (x,y)) := hf.comp measurable_prodMk_left
  change (∫⁻ y, f (x,y) * φ x ∂ν) = g x * φ x
  rw [lintegral_mul_const _ hfx, h x]

theorem purifiedPaths_eq_commonPaths (q : Parameters) (hq : basicRanges q)
    (hg : IsOpen (physicalRegion q.geometry)) : purifiedPaths q = commonPaths q := by
  let := positionLaw_sfinite q.geometry q.N
  exact map_fst_density (freeMotion q.geometry q.N (delta q)) (positionLaw q.geometry q.N)
    (purifiedDensity q) (commonDensity q) (measurable_purifiedDensity q hg)
    (measurable_commonDensity q hg) (purifiedDensity_integral q hq hg)

theorem measurable_bridge_mixture (g : Geometry) (N : ℕ) (u : ℝ) :
    Measurable (fun X : Start N => (positionLaw g N).bind (fun Y => freeBridge g N u X Y)) := by
  let := positionLaw_sfinite g N
  apply Measure.measurable_of_measurable_coe
  intro S hS
  have hb (X : Start N) : Measurable (fun Y : Start N => freeBridge g N u X Y) :=
    (measurable_freeBridge g N u).comp (f := fun Y : Start N => (X,Y))
      (measurable_const.prodMk measurable_id)
  simp_rw [Measure.bind_apply hS (hb _).aemeasurable]
  exact ((Measure.measurable_coe hS).comp
    (f := fun p : Start N × Start N => freeBridge g N u p.1 p.2)
      (measurable_freeBridge g N u)).lintegral_prod_right'

theorem commonPaths_integral (q : Parameters) (hg : IsOpen (physicalRegion q.geometry))
    (hZ : partition q ≠ 0)
    (f : Path q.N → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂commonPaths q) = (partition q)⁻¹ *
      ∫⁻ X, ∫⁻ Y, symmetricKernel q.geometry q.N (radius q) (beta q-delta q) Y X *
        (∫⁻ x in survival q.geometry q.N (radius q), f x
          ∂freeBridge q.geometry q.N (delta q) X Y)
        ∂positionLaw q.geometry q.N ∂positionLaw q.geometry q.N := by
  let μ := positionLaw q.geometry q.N
  let S := survival q.geometry q.N (radius q)
  have hS := (survival_open q.geometry q.N (radius q) hg).measurableSet
  have hd := measurable_commonDensity q hg
  change (∫⁻ x, f x ∂(freeMotion q.geometry q.N (delta q)).withDensity (commonDensity q)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hd hf]
  change (∫⁻ x, commonDensity q x * f x
    ∂μ.bind (fun X => μ.bind (fun Y => freeBridge q.geometry q.N (delta q) X Y))) = _
  rw [Measure.lintegral_bind (m := μ)
    (μ := fun X => μ.bind (fun Y => freeBridge q.geometry q.N (delta q) X Y))
    (f := fun x => commonDensity q x * f x)
    (measurable_bridge_mixture q.geometry q.N (delta q)).aemeasurable (hd.mul hf).aemeasurable]
  have hi (X : Start q.N) :
      (∫⁻ x, commonDensity q x * f x
        ∂μ.bind (fun Y => freeBridge q.geometry q.N (delta q) X Y)) =
        (partition q)⁻¹ * ∫⁻ Y, symmetricKernel q.geometry q.N (radius q) (beta q-delta q) Y X *
          (∫⁻ x in S, f x ∂freeBridge q.geometry q.N (delta q) X Y) ∂μ := by
    have hb : Measurable (fun Y : Start q.N => freeBridge q.geometry q.N (delta q) X Y) :=
      (measurable_freeBridge q.geometry q.N (delta q)).comp
        (f := fun Y : Start q.N => (X,Y)) (measurable_const.prodMk measurable_id)
    rw [Measure.lintegral_bind (m := μ)
      (μ := fun Y => freeBridge q.geometry q.N (delta q) X Y)
      (f := fun x => commonDensity q x * f x) hb.aemeasurable (hd.mul hf).aemeasurable]
    have hrew (Y : Start q.N) :
        (∫⁻ x, commonDensity q x * f x ∂freeBridge q.geometry q.N (delta q) X Y) =
          (partition q)⁻¹ * (symmetricKernel q.geometry q.N (radius q) (beta q-delta q) Y X *
            ∫⁻ x in S, f x ∂freeBridge q.geometry q.N (delta q) X Y) := by
      trans ∫⁻ x, (partition q)⁻¹ * symmetricKernel q.geometry q.N (radius q)
        (beta q-delta q) Y X * S.indicator f x ∂freeBridge q.geometry q.N (delta q) X Y
      · apply lintegral_congr_ae
        filter_upwards [kernel_endpoints q.geometry q.N (radius q) (delta q) (beta q-delta q) X Y]
          with x hx
        by_cases hs : x ∈ S <;> simp [commonDensity, S, hs, hx, mul_assoc]
      · rw [lintegral_const_mul _ (hf.indicator hS), lintegral_indicator hS, mul_assoc]
    simp_rw [hrew]
    rw [lintegral_const_mul']
    exact ENNReal.inv_ne_top.mpr hZ
  simp_rw [hi]
  rw [lintegral_const_mul']
  exact ENNReal.inv_ne_top.mpr hZ

theorem commonPaths_mass (q : Parameters) (hq : basicRanges q)
    (hg : IsOpen (physicalRegion q.geometry)) (hZ : PositivePartitionStatement q) :
    commonPaths q univ = 1 := by
  have hd : 0 < delta q := by unfold delta; linarith [hq.2.2.2.2.2.2.1]
  have ho : 0 < beta q - delta q := sub_pos.mpr hq.2.2.2.2.2.2.2.2
  have ht : delta q + (beta q-delta q) = beta q := by ring
  have h := commonPaths_integral q hg hZ.1.ne' (fun _ => 1) measurable_const
  simp only [lintegral_one, Measure.restrict_apply_univ] at h
  rw [h]
  have hi : (∫⁻ X, ∫⁻ Y, symmetricKernel q.geometry q.N (radius q) (beta q-delta q) Y X *
      freeBridge q.geometry q.N (delta q) X Y (survival q.geometry q.N (radius q))
      ∂positionLaw q.geometry q.N ∂positionLaw q.geometry q.N) = partition q := by
    change (∫⁻ X, ∫⁻ Y, symmetricKernel q.geometry q.N (radius q) (beta q-delta q) Y X *
      labelledKernel q.geometry q.N (radius q) (delta q) X Y
      ∂positionLaw q.geometry q.N ∂positionLaw q.geometry q.N) = _
    simp_rw [mul_comm (symmetricKernel _ _ _ _ _ _),
      labelled_symmetric_split q.geometry q.N (radius q) (delta q) (beta q-delta q) hg hd ho, ht]
    rfl
  rw [hi, ENNReal.inv_mul_cancel hZ.1.ne' hZ.2.ne]

end SFLean.Full.W.F2SAN006
