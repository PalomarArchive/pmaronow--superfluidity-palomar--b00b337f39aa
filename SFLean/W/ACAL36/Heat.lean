module

public import SFLean.Full.Contrib.ACAL36.Trace
public import SFLean.W.THW024.GibbsAdapter

@[expose] public section

noncomputable section

namespace SFLean.Full.W.ACAL36
open SFLean.Full.Thermal.Energy SFLean.Full.Fix2.THM1

theorem zeroField_bounded : boundedField (fun _ : Point => 0) :=
  ⟨measurable_const, 0, le_rfl, fun _ => ⟨le_rfl, le_rfl⟩⟩

theorem sqrt_gibbs_weights_summable (p : Parameters) (d : ThermalData p.geometry)
    (hp : parametersValid p) (hd : GibbsCertificationStatementV2 p d)
    (ht : partition { p with T := 2 * p.T } p.N (fun _ => 0) ≠ ⊤) :
    Summable (fun k => Real.sqrt ((gibbs p d p.N (fun _ => 0)).weight k)) := by
  have hj : p.N ≠ 0 := Nat.ne_of_gt hp.2.1
  have hn := hd.2.2.2.2
  have hfin := (hd.1 p.N hp.2.1 hn _ zeroField_bounded).1
  have hZ := (hd.2.2.1 p.N hn _ zeroField_bounded).1
  have hZpos : 0 < (partition p p.N (fun _ => 0)).toReal :=
    ENNReal.toReal_pos hZ.1 hZ.2
  have hw (k : ℕ) : heatWeight p.T
      (spectralLevel p.geometry (radius p) p.N (fun _ => 0) k) =
        ENNReal.ofReal (Real.exp
          (-(spectralLevel p.geometry (radius p) p.N (fun _ => 0) k).toReal / p.T)) :=
    THW024.heatWeight_of_finite (hfin k).2 (hfin k).1
  have ht' : (∑' k, ENNReal.ofReal (Real.exp
      (-(spectralLevel p.geometry (radius p) p.N (fun _ => 0) k).toReal / (2 * p.T)))) ≠ ⊤ := by
    have ht0 : (∑' k, heatWeight (2 * p.T)
        (spectralLevel p.geometry (radius p) p.N (fun _ => 0) k)) ≠ ⊤ := by
      simpa only [partition, ite_eq_right hj, radius, density] using ht
    have hw2 (k : ℕ) :=
      THW024.heatWeight_of_finite (T := 2 * p.T) (hfin k).2 (hfin k).1
    simpa only [hw2] using ht0
  have hs : Summable (fun k => Real.exp
      (-(spectralLevel p.geometry (radius p) p.N (fun _ => 0) k).toReal / (2 * p.T))) := by
    simpa only [ENNReal.toReal_ofReal (Real.exp_nonneg _)] using ENNReal.summable_toReal ht'
  have he (k : ℕ) : Real.sqrt ((gibbs p d p.N (fun _ => 0)).weight k) =
      Real.exp (-(spectralLevel p.geometry (radius p) p.N (fun _ => 0) k).toReal / (2 * p.T)) /
        Real.sqrt (partition p p.N (fun _ => 0)).toReal := by
    simp only [gibbs, ite_eq_right hj, hw, ENNReal.toReal_ofReal (Real.exp_nonneg _),
      Real.sqrt_div (Real.exp_nonneg _), ← Real.exp_half]
    congr 2
    ring
  simpa only [he] using hs.div_const (Real.sqrt (partition p p.N (fun _ => 0)).toReal)

end SFLean.Full.W.ACAL36
