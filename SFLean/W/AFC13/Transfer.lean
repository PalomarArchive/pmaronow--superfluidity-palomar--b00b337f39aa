module

public import SFLean.W.AFC13.Geometry

@[expose] public section

noncomputable section
open Set
open scoped BigOperators Topology
namespace SFLean.Full.W.AFC13
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab SFLean.Full.Contrib.AFC

theorem intervalTime_mem {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (t : Time) : (intervalTime a b t).val ∈ Icc a b := by
  have ht0 := t.property.1
  have ht1 := t.property.2
  have h0 : a ≤ (1-t.val)*a+t.val*b := by nlinarith
  have h1 : (1-t.val)*a+t.val*b ≤ b := by nlinarith
  rw [intervalTime, clampTime_of_mem ⟨by linarith, by linarith⟩]
  exact ⟨h0,h1⟩

theorem diameterOn_transfer (f w : SinglePath) (c : Time → R3) (K : ℝ)
    (hK : 0 ≤ K) (he : ∀ t, f t = w t+c t)
    (hc : ∀ s t : Time, ‖c s-c t‖ ≤ K*|s.val-t.val|)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    diameterOn a b f ≤ diameterOn a b w+K*(b-a) := by
  have hR : 0 ≤ diameterOn a b w+K*(b-a) :=
    add_nonneg (norm_nonneg _) (mul_nonneg hK (sub_nonneg.mpr hab))
  apply (ContinuousMap.norm_le _ hR).mpr
  intro p
  simp only [ContinuousMap.coe_mk, Real.norm_eq_abs, abs_norm]
  have hwp := (⟨fun p : Time × Time =>
    ‖w (intervalTime a b p.1)-w (intervalTime a b p.2)‖, by
      unfold intervalTime clampTime; fun_prop⟩ : C(Time × Time, ℝ)).norm_coe_le_norm p
  change |‖w (intervalTime a b p.1)-w (intervalTime a b p.2)‖| ≤ diameterOn a b w at hwp
  rw [abs_norm] at hwp
  have hs := intervalTime_mem ha hab hb p.1
  have ht := intervalTime_mem ha hab hb p.2
  have hd : |(intervalTime a b p.1).val-(intervalTime a b p.2).val| ≤ b-a :=
    abs_le.mpr ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
  rw [he, he, show (w (intervalTime a b p.1)+c (intervalTime a b p.1))-
      (w (intervalTime a b p.2)+c (intervalTime a b p.2)) =
      (w (intervalTime a b p.1)-w (intervalTime a b p.2))+
      (c (intervalTime a b p.1)-c (intervalTime a b p.2)) by abel]
  exact (norm_add_le _ _).trans (add_le_add hwp
    ((hc _ _).trans (mul_le_mul_of_nonneg_left hd hK)))

theorem regular_transfer (s : Spatial) (q : Parameters) (L : ℝ) (f w : SinglePath)
    (hs : spatialRanges s) (hD : 2 < density q) (hr : 0 < radius q)
    (ht : 0 < q.t) (hscale : scaleRanges s q)
    (hsmall : driftSmall s q L) (hw : marginRegular s q w)
    (hf : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      diameterOn a b f ≤ diameterOn a b w+4*(L+density q^(1/12 : ℝ))*(b-a)) :
    regular s q f := by
  have hC : 0 < s.Creg := hs.2.2.2.2.2.2
  have hn : 0 < (meshCount q : ℝ) := by
    have hm := hscale.2.1
    exact_mod_cast (show 0 < meshCount q by dsimp [meshCount]; omega)
  have ho (j : Fin (meshCount q)) :
      meshOscillation q j f ≤ meshOscillation q j w+1 := by
    have hj0 : 0 ≤ (j : ℝ) := by positivity
    have hj1 : (j : ℝ)+1 ≤ meshCount q := by exact_mod_cast j.isLt
    have hd := hf ((j : ℝ)/meshCount q) (((j : ℝ)+1)/meshCount q)
      (div_nonneg hj0 hn.le) (by gcongr; linarith) ((div_le_one hn).mpr hj1)
    have he : ((j : ℝ)+1)/(meshCount q : ℝ)-(j : ℝ)/meshCount q =
        1/(meshCount q : ℝ) := by ring
    rw [he] at hd
    unfold meshOscillation
    calc
      _ ≤ (diameterOn ((j : ℝ)/meshCount q) (((j : ℝ)+1)/meshCount q) w+
          4*(L+density q^(1/12 : ℝ))*(1/(meshCount q : ℝ)))/radius q :=
        div_le_div_of_nonneg_right hd hr.le
      _ = diameterOn ((j : ℝ)/meshCount q) (((j : ℝ)+1)/meshCount q) w/radius q+
          4*(L+density q^(1/12 : ℝ))/((meshCount q : ℝ)*radius q) := by ring
      _ ≤ _ := add_le_add_right hsmall.2.1 _
  have how (j : Fin (meshCount q)) : 0 ≤ meshOscillation q j w :=
    div_nonneg (norm_nonneg _) hr.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    have h := ho j
    have h' := hw.1 j
    linarith [hsmall.1]
  · have hp (j : Fin (meshCount q)) :
        (1+meshOscillation q j f)^3 ≤ 8*meshCubic q j w := by
      have hnon : 0 ≤ 1+meshOscillation q j f :=
        add_nonneg (by norm_num) (div_nonneg (norm_nonneg _) hr.le)
      calc
        _ ≤ (2*(1+meshOscillation q j w))^3 :=
          pow_le_pow_left₀ hnon (by linarith [ho j, how j]) 3
        _ = _ := by dsimp [meshCubic]; ring
    have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hp j))
      (inv_nonneg.mpr hn.le)
    have hsum' : (meshCount q : ℝ)⁻¹ * ∑ j, (1+meshOscillation q j f)^3 ≤
        8*((meshCount q : ℝ)⁻¹ * ∑ j, meshCubic q j w) := by
      simpa only [← Finset.mul_sum, mul_left_comm] using hsum
    linarith [hw.2.1]
  · have hdelta : 0 < delta q := by dsimp [delta]; linarith
    have hh0 : 0 ≤ (density q)⁻¹/delta q := by positivity
    have hh1 : (density q)⁻¹/delta q ≤ 1 := by
      apply (div_le_one hdelta).mpr
      dsimp [delta]
      linarith [hscale.1]
    have h := hf 0 ((density q)⁻¹/delta q) le_rfl hh0 hh1
    simp only [sub_zero] at h
    linarith [hw.2.2.1, hsmall.2.2]
  · have hdelta : 0 < delta q := by dsimp [delta]; linarith
    have hh0 : 0 ≤ (density q)⁻¹/delta q := by positivity
    have hh1 : (density q)⁻¹/delta q ≤ 1 := by
      apply (div_le_one hdelta).mpr
      dsimp [delta]
      linarith [hscale.1]
    have h := hf (1-(density q)⁻¹/delta q) 1 (by linarith) (by linarith) le_rfl
    have he : 1-(1-(density q)⁻¹/delta q) = (density q)⁻¹/delta q := by ring
    rw [he] at h
    linarith [hw.2.2.2, hsmall.2.2]

end SFLean.Full.W.AFC13
