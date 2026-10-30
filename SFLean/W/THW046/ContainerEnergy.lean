module

public import SFLean.W.THW046.EuclideanCoordinates
public import SFLean.W.THW046.NearClosure

@[expose] public section

noncomputable section

open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW046

open SFLean.Full.Thermal.Energy

theorem shiftedFin_support_box {n : ℕ} {U : Set Point} {B l L r : ℝ}
    (hB : ∀ x ∈ U, ‖x‖ ≤ B) (hl : 0 ≤ l) (hL : 2*B+l ≤ L)
    {f : Config n → ℂ} (hf : tsupport f ⊆ allowed (.container U) r n univ)
    (b : Fin 3 → Bool) :
    Function.support (fun X => f (shiftedFin n (B+l) X)) ⊆
      cartesianBox n (OAI.HardSphere.halfGridBase l b) L := by
  intro X hX i _
  have hXi : shiftedFin n (B+l) X i ∈ U :=
    ((hf (subset_tsupport _ hX)).1 i).1
  have hb (c : Fin 3) :
      0 ≤ OAI.HardSphere.SphericalCoordinates.pointFin (OAI.HardSphere.halfGridBase l b) c ∧
      OAI.HardSphere.SphericalCoordinates.pointFin (OAI.HardSphere.halfGridBase l b) c ≤ l := by
    have he : OAI.HardSphere.SphericalCoordinates.pointFin (OAI.HardSphere.halfGridBase l b) c =
        if b c then l/2 else 0 := by fin_cases c <;> rfl
    rw [he]
    split <;> constructor <;> linarith
  have hh (c : Fin 3) :
      OAI.HardSphere.SphericalCoordinates.pointFin (OAI.HardSphere.halfGridBase l b) c ≤
        OAI.HardSphere.SphericalCoordinates.pointFin (X i) c ∧
      OAI.HardSphere.SphericalCoordinates.pointFin (X i) c ≤
        OAI.HardSphere.SphericalCoordinates.pointFin (OAI.HardSphere.halfGridBase l b) c+L := by
    have hnorm : |shiftedFin n (B+l) X i c| ≤ B :=
      (norm_le_pi_norm _ c).trans (hB _ hXi)
    obtain ⟨hlo, hup⟩ := abs_le.mp hnorm
    change -B ≤ OAI.HardSphere.SphericalCoordinates.pointFin (X i) c-(B+l) at hlo
    change OAI.HardSphere.SphericalCoordinates.pointFin (X i) c-(B+l) ≤ B at hup
    have hbc := hb c
    constructor <;> linarith
  exact ⟨⟨(hh 0).1, (hh 1).1, (hh 2).1⟩, ⟨(hh 0).2, (hh 1).2, (hh 2).2⟩⟩

theorem nearEnergy_container_core {U : Set Point} (hU : Bornology.IsBounded U)
    {r s : ℝ} {n : ℕ} (I : Finset (Fin n)) (hr : 0 < r) (hs : 0 < s)
    (u : Jet (.container U) n) (hu : u ∈ smoothCore (.container U) r n univ false) :
    nearConstant*r/s^3 * vectorExpect u (fun X => nearCount (.container U) I s X) ≤
      selectedKinetic I u := by
  classical
  obtain ⟨f, hf, _, _, hz, _, hmem, hd, rfl⟩ := hu
  let u : Jet (.container U) n := (hmem.toLp f, fun p => (hd p).toLp (derivative n f p))
  obtain ⟨B, hBpos, hB⟩ := hU.exists_pos_norm_le
  let l : ℝ := 8*s
  have hl : 0 < l := by dsimp [l]; positivity
  let m : ℕ := ⌊(2*B+l)/l⌋₊+1
  have hm : 0 < (m : ℝ) := by exact_mod_cast Nat.succ_pos ⌊(2*B+l)/l⌋₊
  let L : OAI.HardSphere.Length := ⟨(m : ℝ)*l, mul_pos hm hl⟩
  have hL : 2*B+l ≤ L.val := by
    have h : (2*B+l)/l < (m : ℝ) := by
      simpa only [m, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((2*B+l)/l)
    exact ((div_lt_iff₀ hl).mp h).le
  have hF : ContDiff ℝ 1 (fun X => f (shiftedFin n (B+l) X)) :=
    (hf.comp (shiftedFin_smooth n (B+l))).of_le (by simp)
  have hgrid := full_near_grid (m := m) (L := L) (s := s) hl rfl (by dsimp [l]; linarith)
    (fun i => i ∈ I) hF hr (shiftedFin_collision_zero U (B+l) hr hz)
    (shiftedFin_support_box hB hl.le hL hz)
  have hgrad : (∑ i : {i // i ∈ I}, ∫⁻ X,
      ENNReal.ofReal (OAI.HardSphere.SphericalCoordinates.particleGradSq
        (fun X => f (shiftedFin n (B+l) X)) i.val X) ∂cartesianConfigLaw n) =
      ENNReal.ofReal (selectedKinetic I u) := by
    simp_rw [shiftedFin_gradient_lintegral U (B+l) hf hd]
    rw [selectedKinetic, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    simp_rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    exact (Finset.sum_subtype I (fun _ => Iff.rfl)
      (fun i => ∑ c : Fin 3, ENNReal.ofReal (‖(hd (i,c)).toLp (derivative n f (i,c))‖^2))).symm
  have hgrid' : (∫⁻ X,
      ((OAI.HardSphere.nearLabels (fun i => i ∈ I) s (OAI.HardSphere.cubeParameter n L X)).card : ℝ≥0∞) *
      ENNReal.ofReal (‖f (shiftedFin n (B+l) X)‖^2) ∂cartesianConfigLaw n) ≤
      ENNReal.ofReal (8*Real.sqrt 3*l^3/r) * ENNReal.ofReal (selectedKinetic I u) := by
    apply hgrid.trans_eq
    congr 1
    convert hgrad using 1
    apply Finset.sum_congr
    · ext i
      simp
    · intro i _
      rfl
  have hmass : ENNReal.ofReal (vectorExpect u (fun X => nearCount (.container U) I s X)) =
      ∫⁻ X, (nearCount (.container U) I s (shiftedFin n (B+l) X) : ℝ≥0∞) *
        ENNReal.ofReal (‖f (shiftedFin n (B+l) X)‖^2) ∂cartesianConfigLaw n := by
    rw [vectorExpect, ofReal_integral_eq_lintegral_ofReal (nearCount_integrable I s u)
      (Eventually.of_forall (fun X => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))]
    trans ∫⁻ X, (nearCount (.container U) I s X : ℝ≥0∞) * ENNReal.ofReal (‖f X‖^2)
      ∂configLaw (.container U) n
    · apply lintegral_congr_ae
      filter_upwards [hmem.coeFn_toLp] with X hX
      simp only [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      change _ * ENNReal.ofReal (‖hmem.toLp f X‖^2) = _
      rw [hX]
    · exact ((shiftedFin_preserving n U (B+l)).lintegral_comp
        (((measurable_of_countable (fun k : ℕ => (k : ℝ≥0∞))).comp
          (measurable_nearCount (.container U) I s)).mul
            (hf.continuous.measurable.norm.pow_const 2).ennreal_ofReal)).symm
  have hmass_le : ENNReal.ofReal (vectorExpect u (fun X => nearCount (.container U) I s X)) ≤
      ENNReal.ofReal (8*Real.sqrt 3*l^3/r) * ENNReal.ofReal (selectedKinetic I u) := by
    rw [hmass]
    apply le_trans _ hgrid'
    apply lintegral_mono
    intro X
    apply mul_le_mul_of_nonneg_right _ zero_le
    exact_mod_cast shiftedFin_nearCount_le U (B+l) L I hs.le X
  have ha : 0 ≤ nearConstant*r/s^3 := by unfold nearConstant; positivity
  have hcoeff : (nearConstant*r/s^3)*(8*Real.sqrt 3*l^3/r) ≤ 1 := by
    have he : (nearConstant*r/s^3)*(8*Real.sqrt 3*l^3/r) = 27/64 := by
      dsimp [nearConstant, l]
      field_simp [ne_of_gt hr, ne_of_gt hs,
        ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))]
      <;> ring
    rw [he]
    norm_num
  apply (ENNReal.ofReal_le_ofReal_iff (selectedKinetic_nonneg I u)).mp
  rw [ENNReal.ofReal_mul ha]
  calc
    _ ≤ ENNReal.ofReal (nearConstant*r/s^3) *
        (ENNReal.ofReal (8*Real.sqrt 3*l^3/r) * ENNReal.ofReal (selectedKinetic I u)) :=
      mul_le_mul_of_nonneg_left hmass_le zero_le
    _ = ENNReal.ofReal ((nearConstant*r/s^3)*(8*Real.sqrt 3*l^3/r)) *
        ENNReal.ofReal (selectedKinetic I u) := by rw [← mul_assoc, ← ENNReal.ofReal_mul ha]
    _ ≤ ENNReal.ofReal 1 * ENNReal.ofReal (selectedKinetic I u) :=
      mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hcoeff) zero_le
    _ = _ := by rw [ENNReal.ofReal_one, one_mul]

theorem nearEnergy_container {U : Set Point} (hU : Bornology.IsBounded U)
    {r s : ℝ} {n : ℕ} (I : Finset (Fin n)) (u : Jet (.container U) n)
    (hr : 0 < r) (hrs : r < s)
    (hu : u ∈ formDomain (.container U) r n univ false) :
    Integrable (fun X => (nearCount (.container U) I s X : ℝ) * ‖u.1 X‖^2)
        (configLaw (.container U) n) ∧
      nearConstant*r/s^3 * vectorExpect u (fun X => nearCount (.container U) I s X) ≤
        selectedKinetic I u :=
  nearEnergy_of_smoothCore I (nearEnergy_container_core hU I hr (hr.trans hrs)) u hu

end SFLean.Full.W.THW046
