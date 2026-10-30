module

public import SFLean.W.AFD35.Geometry

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD35
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem distance_ball_measure (g : Geometry) (v : Point) (R : ℝ) (hR : 0 ≤ R) :
    pointLaw g {x | distance g x v < R} ≤ ENNReal.ofReal ((2*R)^3) := by
  have : SigmaFinite realLaw := by unfold realLaw; infer_instance
  cases g with
  | container U =>
    have hs : {x | distance (.container U) x v < R} ⊆
        univ.pi (fun c => Icc (v c - R) (v c + R)) := by
      intro x hx c hc
      have hd : |x c - v c| ≤ distance (.container U) x v := by
        apply Real.le_sqrt_of_sq_le
        simpa only [sq_abs] using
          (Finset.single_le_sum (fun i _ => sq_nonneg (x i-v i)) (Finset.mem_univ c))
      have hh := (abs_le.mp (hd.trans (le_of_lt hx)))
      constructor <;> linarith [hh.1, hh.2]
    calc
      _ ≤ euclideanLaw (univ.pi (fun c => Icc (v c-R) (v c+R))) := measure_mono hs
      _ = ENNReal.ofReal ((2*R)^3) := by
        rw [euclideanLaw, Measure.pi_pi]
        simp_rw [realLaw, OrthonormalBasis.addHaar_eq_volume, Real.volume_Icc]
        have he (c : Fin 3) : v c + R - (v c - R) = 2*R := by ring
        simp_rw [he]
        simp [ENNReal.ofReal_pow (by positivity : 0 ≤ 2*R)]
  | torus L =>
    have : SigmaFinite (realLaw.restrict (Ico 0 L.val)) := by
      unfold realLaw
      infer_instance
    let B (c : Fin 3) : Set ℝ :=
      (fun t : ℝ => (t : AddCircle L.val)) ⁻¹'
        Metric.closedBall (v c : AddCircle L.val) R
    have hs : {x | distance (.torus L) x v < R} ⊆ univ.pi B := by
      intro x hx c hc
      change dist (x c : AddCircle L.val) (v c : AddCircle L.val) ≤ R
      apply le_trans _ (le_of_lt hx)
      apply Real.le_sqrt_of_sq_le
      exact Finset.single_le_sum (fun i _ => sq_nonneg
        (dist (x i : AddCircle L.val) (v i : AddCircle L.val))) (Finset.mem_univ c)
    have hb (c : Fin 3) : realLaw.restrict (Ico 0 L.val) (B c) ≤
        ENNReal.ofReal (2*R) := by
      have hp : MeasurePreserving (fun t : ℝ => (t : AddCircle L.val))
          (realLaw.restrict (Ico 0 L.val))
          (MeasureTheory.volume : Measure (AddCircle L.val)) := by
        rw [realLaw, OrthonormalBasis.addHaar_eq_volume, restrict_Ico_eq_restrict_Ioc]
        simpa using AddCircle.measurePreserving_mk L.val 0
      rw [hp.measure_preimage measurableSet_closedBall.nullMeasurableSet, AddCircle.volume_closedBall]
      exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
    calc
      _ ≤ pointLaw (.torus L) (univ.pi B) := measure_mono hs
      _ = ∏ c : Fin 3, realLaw.restrict (Ico 0 L.val) (B c) := Measure.pi_pi _ _
      _ ≤ ∏ _c : Fin 3, ENNReal.ofReal (2*R) := Finset.prod_le_prod fun c _ => hb c
      _ = ENNReal.ofReal ((2*R)^3) := by simp [ENNReal.ofReal_pow (by positivity : 0 ≤ 2*R)]

def shellRegion (g : Geometry) (A : Finset Site) (h : ℝ) : Set Point :=
  {x | distanceTo g A x < h+2}

theorem shellRegion_open (g : Geometry) (A : Finset Site) (hA : A.Nonempty) (h : ℝ) :
    IsOpen (shellRegion g A h) :=
  isOpen_lt (lipschitz_distanceTo g A hA).continuous continuous_const

theorem shellRegion_size (g : Geometry) (A : Finset Site) (hA : A.Nonempty)
    (h : ℝ) (hh : 0 ≤ h) : regionSize g (shellRegion g A h) ≤
      8*(h+4)^3*(A.card : ℝ) := by
  have hs : shellRegion g A h ⊆ ⋃ v ∈ A, {x | distance g x (sitePoint v) < h+2} := by
    intro x hx
    obtain ⟨v, hv, he⟩ := distanceTo_attained g A hA x
    exact mem_iUnion.2 ⟨v, mem_iUnion.2 ⟨hv, by simpa [shellRegion, he] using hx⟩⟩
  have hb : pointLaw g (physicalRegion g ∩ shellRegion g A h) ≤
      ENNReal.ofReal (8*(h+4)^3*(A.card : ℝ)) := by
    calc
      _ ≤ pointLaw g (shellRegion g A h) := measure_mono inter_subset_right
      _ ≤ pointLaw g (⋃ v ∈ A, {x | distance g x (sitePoint v) < h+2}) := measure_mono hs
      _ ≤ ∑ v ∈ A, pointLaw g {x | distance g x (sitePoint v) < h+2} :=
        measure_biUnion_finset_le A _
      _ ≤ ∑ _v ∈ A, ENNReal.ofReal ((2*(h+2))^3) :=
        Finset.sum_le_sum fun v _ => distance_ball_measure g (sitePoint v) (h+2) (by linarith)
      _ = ENNReal.ofReal ((A.card : ℝ)*(2*(h+2))^3) := by
        simp [ENNReal.ofReal_mul, nsmul_eq_mul]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hc : (h+2)^3 ≤ (h+4)^3 := by gcongr; linarith
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) A.card) (sub_nonneg.mpr hc)]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hb

end SFLean.Full.W.AFD35
