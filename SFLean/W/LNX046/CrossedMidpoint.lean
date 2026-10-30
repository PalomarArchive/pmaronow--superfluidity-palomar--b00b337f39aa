module

public import SFLean.W.LNX046.MassUpper

@[expose] public section

noncomputable section
set_option maxHeartbeats 200000
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.LNX046
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem intersection_mass_lower {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (hμ : μ univ ≤ 1) (A B : Set X) (hB : MeasurableSet B)
    (hA : ENNReal.ofReal (99/100 : ℝ) ≤ μ A)
    (hB' : ENNReal.ofReal (99/100 : ℝ) ≤ μ B) :
    ENNReal.ofReal (98/100 : ℝ) ≤ μ (A ∩ B) := by
  have h : (1 : ℝ≥0∞) + ENNReal.ofReal (98/100 : ℝ) ≤ 1 + μ (A ∩ B) := by
    calc
      _ = ENNReal.ofReal (99/100 : ℝ) + ENNReal.ofReal (99/100 : ℝ) := by
        rw [← ENNReal.ofReal_one]
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
      _ ≤ μ A + μ B := add_le_add hA hB'
      _ = μ (A ∪ B) + μ (A ∩ B) := (measure_union_add_inter A hB).symm
      _ ≤ 1 + μ (A ∩ B) := add_le_add ((measure_mono (subset_univ _)).trans hμ) le_rfl
  exact (ENNReal.add_le_add_iff_left (by simp)).mp h

theorem target_center_distance {v w : Cell} (h : target v w) :
    dist (center v) (center w) ≤ 1 := by
  rcases h with rfl | ⟨c, h | h⟩
  · simp
  · subst w
    have he : center (fun j => v j + if j = c then 1 else 0) =
        center v + EuclideanSpace.single c 1 := by
      ext j
      by_cases hj : j = c <;> simp [SFLean.Full.NCRI.center, hj]
    rw [he, dist_comm, dist_self_add_left]
    simp
  · subst w
    have he : center (fun j => v j - if j = c then 1 else 0) =
        center v - EuclideanSpace.single c 1 := by
      ext j
      by_cases hj : j = c <;> simp [SFLean.Full.NCRI.center, hj]
    rw [he, dist_comm, dist_self_sub_left]
    simp

theorem heatDensity_lower (t : Duration) (d : R3) (hd : ‖d‖ ≤ 20) :
    (4*Real.pi*t.val) ^ (-(3/2) : ℝ)*Real.exp (-100/t.val) ≤
      SFLean.Full.Defs.Paths.heatDensity t d := by
  unfold SFLean.Full.Defs.Paths.heatDensity
  simp only [neg_div]
  apply mul_le_mul_of_nonneg_left _
    (Real.rpow_nonneg
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) Real.pi_pos.le) t.property.le) _)
  apply Real.exp_le_exp.mpr
  have he : -(100/t.val) = -(400/(4*t.val)) := by congr 1; field_simp; ring
  rw [he]
  apply neg_le_neg
  apply div_le_div_of_nonneg_right _ (mul_nonneg (by norm_num) t.property.le)
  nlinarith [norm_nonneg d]

theorem crossed_integrand_lower (hgeom : CellGeometryStatement)
    (p : Parameters) (E : Exposed p) (hE : validTables p E) (i : Row p)
    (hi : i ∈ rows p E) (k l : Row p)
    (ht : target (anchor p E i) (anchor p E k)) (u : R3)
    (huc : u ∈ cell (anchor p E k))
    (hmi : ENNReal.ofReal (9/10 : ℝ) ≤ pMinus p E i u)
    (hpl : ENNReal.ofReal (9/10 : ℝ) ≤ pPlus p E l u) :
    let b := (4*Real.pi*p.t.val) ^ (-(3/2) : ℝ)*Real.exp (-100/p.t.val)
    ENNReal.ofReal b * ENNReal.ofReal b *
      ENNReal.ofReal (9/10 : ℝ) * ENNReal.ofReal (9/10 : ℝ) ≤
    ENNReal.ofReal (SFLean.Full.Defs.Paths.heatDensity p.t (u-E.1.1 i))*
      ENNReal.ofReal (SFLean.Full.Defs.Paths.heatDensity p.t (E.1.2 l-u))*
      pMinus p E i u*pPlus p E l u := by
  have hdistl : dist u (E.1.2 l) ≤ 20 := by
    by_contra h
    simp [pPlus, h] at hpl
    norm_num at hpl
  have hdisti : dist u (E.1.1 i) ≤ 20 := by
    have hu0 := (hgeom.1 (anchor p E k)).2.2 u huc
    have hi0 := (hgeom.1 (anchor p E i)).2.2 (E.1.1 i) (hE.2.2 i hi).1
    have hv := target_center_distance ht
    have htri := dist_triangle u (center (anchor p E k)) (E.1.1 i)
    have htri' := dist_triangle (center (anchor p E k))
      (center (anchor p E i)) (E.1.1 i)
    rw [dist_comm (center (anchor p E k)) (center (anchor p E i)),
      dist_comm (center (anchor p E i)) (E.1.1 i)] at htri'
    have hsqrt : Real.sqrt 3 ≤ 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
    linarith
  have hdi : ENNReal.ofReal ((4*Real.pi*p.t.val) ^ (-(3/2) : ℝ)*Real.exp (-100/p.t.val)) ≤
      ENNReal.ofReal (SFLean.Full.Defs.Paths.heatDensity p.t (u-E.1.1 i)) :=
    ENNReal.ofReal_le_ofReal (heatDensity_lower p.t _ (by simpa [dist_eq_norm] using hdisti))
  have hdl : ENNReal.ofReal ((4*Real.pi*p.t.val) ^ (-(3/2) : ℝ)*Real.exp (-100/p.t.val)) ≤
      ENNReal.ofReal (SFLean.Full.Defs.Paths.heatDensity p.t (E.1.2 l-u)) :=
    ENNReal.ofReal_le_ofReal (heatDensity_lower p.t _
      (by simpa [dist_eq_norm, norm_sub_rev] using hdistl))
  exact mul_le_mul' (mul_le_mul' (mul_le_mul' hdi hdl) hmi) hpl

theorem scaled_square_ofReal (b : ℝ) (hb : 0 ≤ b) :
    ENNReal.ofReal ((98/100 : ℝ)*(9/10 : ℝ)^2*b^2) =
      ENNReal.ofReal b * ENNReal.ofReal b *
        ENNReal.ofReal (9/10 : ℝ) * ENNReal.ofReal (9/10 : ℝ) *
        ENNReal.ofReal (98/100 : ℝ) := by
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ (98/100 : ℝ)*(9/10 : ℝ)^2),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 98/100),
    ENNReal.ofReal_pow hb, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 9/10)]
  ring

theorem crossed_midpoint_lower (hprob : HalfProbabilitiesStatement)
    (hgeom : CellGeometryStatement) (p : Parameters) (hs : standing p)
    (E : Exposed p) (hE : validTables p E) (i : Row p) (hi : i ∈ rows p E)
    (k j l : Row p) (ht : target (anchor p E i) (anchor p E k))
    (ha : accessible p E i j) (hb : accessible p E k l) :
    ENNReal.ofReal (lowerRowMass p.t.val) ≤ midpointMass p E i l := by
  let μ := leb.restrict (cell (anchor p E k))
  let A := {u | ENNReal.ofReal (9/10 : ℝ) ≤ pMinus p E i u*pPlus p E j u}
  let B := {u | ENNReal.ofReal (9/10 : ℝ) ≤ pMinus p E k u*pPlus p E l u}
  have hm (a : Row p) : Measurable (pMinus p E a) := by
    have h : Measurable (Function.uncurry (fun E u => pMinus p E a u)) :=
      ((hprob p hs).2.1 a a).1
    exact Measurable.of_uncurry_left (f := fun E u => pMinus p E a u) h
  have hp (a : Row p) : Measurable (pPlus p E a) := by
    have h : Measurable (Function.uncurry (fun E u => pPlus p E a u)) :=
      ((hprob p hs).2.1 a a).2
    exact Measurable.of_uncurry_left (f := fun E u => pPlus p E a u) h
  have hA : MeasurableSet A := measurableSet_le measurable_const ((hm i).mul (hp j))
  have hB : MeasurableSet B := measurableSet_le measurable_const ((hm k).mul (hp l))
  have hcell := (hgeom.1 (anchor p E k)).1
  have hμ : μ univ ≤ 1 := by simp [μ, (hgeom.1 (anchor p E k)).2.1]
  have hAB : ENNReal.ofReal (98/100 : ℝ) ≤ μ (A ∩ B) :=
    intersection_mass_lower μ hμ A B hB (ha _ ht) (hb _ (Or.inl rfl))
  let b := (4*Real.pi*p.t.val) ^ (-(3/2) : ℝ)*Real.exp (-100/p.t.val)
  have hb0 : 0 ≤ b := mul_nonneg (Real.rpow_nonneg
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) Real.pi_pos.le) p.t.property.le) _)
    (Real.exp_pos _).le
  let c := ENNReal.ofReal b * ENNReal.ofReal b *
    ENNReal.ofReal (9/10 : ℝ) * ENNReal.ofReal (9/10 : ℝ)
  let F := fun u => ENNReal.ofReal (SFLean.Full.Defs.Paths.heatDensity p.t (u-E.1.1 i))*
    ENNReal.ofReal (SFLean.Full.Defs.Paths.heatDensity p.t (E.1.2 l-u))*
    pMinus p E i u*pPlus p E l u
  have hF : ∀ᵐ u ∂μ.restrict (A ∩ B), c ≤ F u := by
    have hμcell : ∀ᵐ u ∂μ, u ∈ cell (anchor p E k) := ae_restrict_mem hcell
    filter_upwards [ae_restrict_of_ae hμcell,
      ae_restrict_mem (hA.inter hB)] with u huc hu
    have hmi : ENNReal.ofReal (9/10 : ℝ) ≤ pMinus p E i u :=
      hu.1.trans (mul_le_of_le_one_right bot_le (half_probability_bounds p E i j u).2)
    have hpl : ENNReal.ofReal (9/10 : ℝ) ≤ pPlus p E l u :=
      hu.2.trans (mul_le_of_le_one_left bot_le (half_probability_bounds p E k l u).1)
    exact crossed_integrand_lower hgeom p E hE i hi k l ht u huc hmi hpl
  have hconst : ENNReal.ofReal (lowerRowMass p.t.val) =
      c * ENNReal.ofReal (98/100 : ℝ) := scaled_square_ofReal b hb0
  rw [hconst]
  calc
    c * ENNReal.ofReal (98/100 : ℝ) ≤ c * μ (A ∩ B) := mul_le_mul' le_rfl hAB
    _ = ∫⁻ u, c ∂μ.restrict (A ∩ B) := by simp
    _ ≤ ∫⁻ u, F u ∂μ.restrict (A ∩ B) := lintegral_mono_ae hF
    _ ≤ ∫⁻ u, F u ∂μ := lintegral_mono' Measure.restrict_le_self le_rfl
    _ ≤ midpointMass p E i l := lintegral_mono' Measure.restrict_le_self le_rfl

theorem crossed_mass_of_predecessors (hfactor : MidpointFactorizationStatement)
    (hprob : HalfProbabilitiesStatement) (hgeom : CellGeometryStatement) :
    CrossedMassStatement := by
  intro p hs E hE
  refine ⟨fun i _ j _ => row_mass_upper p E i j, ?_⟩
  intro i hi k hk ht j hj l hl ha hb
  rw [hfactor p hs E hE i hi l hl]
  exact crossed_midpoint_lower hprob hgeom p hs E hE i hi k j l ht ha hb

end SFLean.Full.W.LNX046
