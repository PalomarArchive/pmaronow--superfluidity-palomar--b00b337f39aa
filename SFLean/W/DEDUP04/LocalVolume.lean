module

public import SFLean.W.DEDUP04.RawRegularity
public import Mathlib.MeasureTheory.Group.AddCircle

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.DEDUP04
open SFLean.Full.Thermal.Energy

def closeBox (g : Geometry) (r : ℝ) (x : Point) : Set Point :=
  match g with
  | .torus L => {y | ∀ c : Fin 3, dist (y c : AddCircle L.val) (x c : AddCircle L.val) ≤ 2*r}
  | .container _ => univ.pi (fun c => Icc (x c-2*r) (x c+2*r))

theorem closeBox_measurable (g : Geometry) (r : ℝ) (x : Point) :
    MeasurableSet (closeBox g r x) := by
  cases g with
  | container U => exact MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  | torus L =>
    change MeasurableSet {y : Point | ∀ c : Fin 3,
      dist (y c : AddCircle L.val) (x c : AddCircle L.val) ≤ 2*r}
    simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro c
    exact (isClosed_le (((AddCircle.continuous_mk' L.val).comp (continuous_apply c)).dist
      continuous_const) continuous_const).measurableSet

theorem closeBox_contains (g : Geometry) {r : ℝ} (hr : 0 < r) (x y : Point)
    (hd : distance g y x ≤ 2*r) : y ∈ closeBox g r x := by
  have hsq : (∑ c : Fin 3, (match g with
      | .torus L => dist (y c : AddCircle L.val) (x c : AddCircle L.val)
      | .container _ => y c-x c)^2) ≤ (2*r)^2 := by
    cases g <;> exact (Real.sqrt_le_iff.1 hd).2
  cases g with
  | container U =>
    simp only [closeBox, mem_univ_pi, mem_Icc]
    intro c
    have hc := Finset.single_le_sum (f := fun c : Fin 3 => (y c-x c)^2)
      (fun c _ => sq_nonneg (y c-x c)) (Finset.mem_univ c)
    have h : |y c-x c| ≤ 2*r := (sq_le_sq₀ (abs_nonneg _) (by positivity)).1
      (by simpa only [sq_abs] using hc.trans hsq)
    exact ⟨by linarith [abs_le.1 h |>.1], by linarith [abs_le.1 h |>.2]⟩
  | torus L =>
    intro c
    have hc := Finset.single_le_sum
      (f := fun c : Fin 3 => dist (y c : AddCircle L.val) (x c : AddCircle L.val)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
    exact (sq_le_sq₀ dist_nonneg (by positivity)).1 (hc.trans hsq)

theorem closeBox_measure (g : Geometry) {r : ℝ} (hr : 0 < r) (x : Point) :
    pointLaw g (closeBox g r x) ≠ ⊤ ∧
      (pointLaw g).real (closeBox g r x) ≤ (4*r)^3 := by
  cases g with
  | container U =>
    have he : pointLaw (.container U) (closeBox (.container U) r x) =
        ENNReal.ofReal (4*r)^3 := by
      simp only [pointLaw, euclideanLaw, closeBox]
      have hrL : realLaw = (MeasureTheory.volume : Measure ℝ) :=
        (stdOrthonormalBasis ℝ ℝ).addHaar_eq_volume
      rw [hrL]
      rw [Measure.pi_pi]
      simp only [Real.volume_Icc, show ∀ c : Fin 3, x c+2*r-(x c-2*r) = 4*r by intro c; ring,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine ⟨by rw [he]; finiteness, ?_⟩
    rw [measureReal_def, he, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
  | torus L =>
    let q : Point → (Fin 3 → AddCircle L.val) := fun y c => (y c : AddCircle L.val)
    let μ : Measure (Fin 3 → AddCircle L.val) :=
      Measure.pi (fun _ => (MeasureTheory.volume : Measure (AddCircle L.val)))
    have hproj : MeasurePreserving q (pointLaw (.torus L)) μ := by
      have hrL : realLaw = (MeasureTheory.volume : Measure ℝ) :=
        (stdOrthonormalBasis ℝ ℝ).addHaar_eq_volume
      have hc : MeasurePreserving (fun y : ℝ => (y : AddCircle L.val))
          (realLaw.restrict (Ico 0 L.val)) (MeasureTheory.volume : Measure (AddCircle L.val)) := by
        rw [hrL, restrict_Ico_eq_restrict_Ioc]
        simpa only [zero_add] using AddCircle.measurePreserving_mk L.val 0
      exact measurePreserving_pi _ _ (fun _ => hc)
    have he : pointLaw (.torus L) (closeBox (.torus L) r x) =
        μ (OAI.PeriodicCutoff.box L.val (2*r) (q x)) := by
      have hset : closeBox (.torus L) r x = q ⁻¹' OAI.PeriodicCutoff.box L.val (2*r) (q x) := by
        ext y
        simp only [closeBox, mem_ofPred_eq, mem_preimage, OAI.PeriodicCutoff.box,
          mem_univ_pi, Metric.mem_closedBall, q]
      rw [hset]
      exact hproj.measure_preimage
        (OAI.PeriodicCutoff.box_measurable L.val (2*r) (q x)).nullMeasurableSet
    have hb := OAI.PeriodicCutoff.box_volume_le L.val (by positivity : 0 ≤ 2*r) (q x)
    refine ⟨by rw [he]; exact measure_ne_top μ _, ?_⟩
    simpa only [measureReal_def, he, μ, ← MeasureTheory.volume_pi,
      show 2*(2*r) = 4*r by ring] using hb

theorem closeBox_indicator_integrable (g : Geometry) {r : ℝ} (hr : 0 < r) (x : Point) :
    Integrable ((closeBox g r x).indicator (fun _ => (1 : ℝ))) (pointLaw g) := by
  have hs := closeBox_measurable g r x
  rw [integrable_indicator_iff hs]
  exact integrableOn_const (closeBox_measure g hr x).1

end SFLean.Full.W.DEDUP04
