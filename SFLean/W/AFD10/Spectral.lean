module

public import SFLean.Full.Contrib.AFD.Dict
public import SFLean.W.AFD.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD10
open SFLean.Full SFLean.Full.Contrib SFLean.Full.Contrib.AFD
open SFLean.Full.Thermal.Energy

def diagonal (p : Parameters) (d : ThermalData p.geometry) (J : ℕ)
    (W : Point → ℝ) (X : Config J) : ℝ≥0∞ :=
  ∑' k, heatWeight p.T (spectralLevel p.geometry (radius p) J W k) *
    ENNReal.ofReal (‖(d.eigenjet J W k).1 X‖ ^ 2)

theorem heatWeight_half (T : ℝ) (hT : 0 < T) (E : EReal) (hb : E ≠ ⊥) (ht : E ≠ ⊤) :
    ENNReal.ofReal (‖(Real.exp (-E.toReal / (2*T)) : ℂ)‖ ^ 2) =
      heatWeight T E := by
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    heatWeight, ite_eq_right ht, ite_eq_right hb]
  congr 1
  rw [← Real.exp_nat_mul]
  congr 1
  field_simp [ne_of_gt hT]
  ring

theorem carrier_parseval (p : Parameters) (d : ThermalData p.geometry)
    (hd : MinmaxBasisStatement p d) (J : ℕ) (hJ : 0 < J)
    (hne : nonzeroSector p.geometry (radius p) J) (W : Point → ℝ)
    (hW : boundedField W) (v : Scalar p.geometry J)
    (hv : v ∈ scalarCarrier p.geometry (radius p) J true) :
    ENNReal.ofReal (‖v‖ ^ 2) = ∑' k,
      ENNReal.ofReal (‖inner ℂ v (d.eigenjet J W k).1‖ ^ 2) := by
  let S := (Submodule.span ℂ (Set.range (fun k => (d.eigenjet J W k).1))).topologicalClosure
  let : IsClosed (S : Set (Scalar p.geometry J)) :=
    Submodule.isClosed_topologicalClosure _
  obtain ⟨e, he⟩ := CC01.HalfTrace.carrier_basis S
    (fun k => (d.eigenjet J W k).1) (hd J hJ hne W hW).2.2.1 rfl
  have hvS : v ∈ S := by
    change v ∈ closure (Submodule.span ℂ (Set.range
      (fun k => (d.eigenjet J W k).1)) : Set (Scalar p.geometry J))
    rw [(hd J hJ hne W hW).2.2.2]
    exact hv
  have h := CC01.HalfTrace.basis_parseval e (⟨v, hvS⟩ : S)
  change ENNReal.ofReal (‖v‖ ^ 2) = _ at h
  simpa only [Submodule.coe_inner, he] using h

theorem loop_diagonal (hc : FieldConvolutionStatement) (hr : FieldRowsStatement)
    (hfk : SUPT.ScalarFKStatement) (q : SUPT.Job) (hp : parametersValid (energy q))
    (d : ThermalData (energy q).geometry) (hd : MinmaxBasisStatement (energy q) d)
    (hs : HeatSummabilityStatement (energy q)) (J : ℕ) (hJ : 0 < J) (hJN : J ≤ q.N)
    (hne : nonzeroSector (energy q).geometry (radius (energy q)) J)
    (W : Defs.Paths.R3 → ℝ) (hW : Thermal.Slab.boundedField (SUPT.native q).geometry W) :
    (fun X => loopWeight q J W (configEquiv J X)) =ᵐ[configLaw (energy q).geometry J]
      diagonal (energy q) d J (fieldOnCell W) := by
  obtain ⟨R, hrep, hR⟩ := hr hfk q hp d hd hs J hJ hJN hne W hW
  have hW' : boundedField (fieldOnCell W) :=
    ⟨(AFD.fieldOnCell_small q W hW).1, 1, zero_le_one,
      (AFD.fieldOnCell_small q W hW).2⟩
  filter_upwards [hc hfk q hp J hJ hJN W hW R hrep, hR] with X hX hRX
  rw [hX, carrier_parseval (energy q) d hd J hJ hne (fieldOnCell W) hW' (R X) hRX.1]
  apply tsum_congr
  intro k
  rw [hRX.2 k, norm_mul, mul_pow, ENNReal.ofReal_mul (sq_nonneg _),
    heatWeight_half _ q.T.property _
      ((hd J hJ hne _ hW').1 k).1 ((hd J hJ hne _ hW').1 k).2]
  rfl

theorem diagonal_integral (p : Parameters) (d : ThermalData p.geometry)
    (hd : MinmaxBasisStatement p d) (J : ℕ) (hJ : 0 < J)
    (hne : nonzeroSector p.geometry (radius p) J) (W : Point → ℝ) (hW : boundedField W) :
    (∫⁻ X, diagonal p d J W X ∂configLaw p.geometry J) = partition p J W := by
  have hm (k : ℕ) : AEMeasurable (fun X => ENNReal.ofReal
      (‖(d.eigenjet J W k).1 X‖ ^ 2)) (configLaw p.geometry J) :=
    ((Lp.aestronglyMeasurable _).norm.pow 2).aemeasurable.ennreal_ofReal
  unfold diagonal
  rw [lintegral_tsum (fun k => (hm k).const_mul _)]
  simp only [partition, ite_eq_right (Nat.ne_of_gt hJ)]
  apply tsum_congr
  intro k
  rw [lintegral_const_mul' _ _ (by
    simp [heatWeight, ((hd J hJ hne W hW).1 k).1, ((hd J hJ hne W hW).1 k).2]),
    CC01.HalfTrace.integral_sq_norm _ (Lp.memLp _), Lp.toLp_coeFn,
    (hd J hJ hne W hW).2.2.1.norm_eq_one k]
  simp

theorem gibbs_density (p : Parameters) (d : ThermalData p.geometry)
    (J : ℕ) (hJ : 0 < J) (W : Point → ℝ) (hz : partitionValid p J W)
    (X : Config J) :
    (∑' k, ENNReal.ofReal ((gibbs p d J W).weight k *
      ‖((gibbs p d J W).vector k).1 X‖ ^ 2)) =
      (partition p J W)⁻¹ * diagonal p d J W X := by
  have hw (k : ℕ) : heatWeight p.T (spectralLevel p.geometry (radius p) J W k) ≠ ⊤ := by
    apply ne_top_of_le_ne_top hz.2
    simpa only [partition, ite_eq_right (Nat.ne_of_gt hJ)] using
      (ENNReal.le_tsum (f := fun k => heatWeight p.T
        (spectralLevel p.geometry (radius p) J W k)) k)
  simp only [gibbs, ite_eq_right (Nat.ne_of_gt hJ), diagonal]
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro k
  rw [ENNReal.ofReal_mul (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
    ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hz.1 hz.2),
    ENNReal.ofReal_toReal (hw k), ENNReal.ofReal_toReal hz.2]
  rw [div_eq_mul_inv]
  ac_rfl

theorem map_withDensity_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ : Measure α) (f : β → ℝ≥0∞) :
    (μ.withDensity (fun x => f (e x))).map e = (μ.map e).withDensity f := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator hs, lintegral_map_equiv,
    ← lintegral_indicator (e.measurable hs)]
  rfl

end SFLean.Full.W.AFD10
