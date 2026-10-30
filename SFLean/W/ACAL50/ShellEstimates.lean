module

public import SFLean.W.ACAL50.StateEstimates
public import SFLean.W.THW051.TorusOrbital
public import SFLean.W.THX005.GibbsVariation
public import SFLean.W.ACAL.Assemblies

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.ACAL50
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.Fix2.THM1

theorem region_measure_finite {g : Geometry} (hg : geometryValid g) (O : Set Point) :
    pointLaw g (physicalRegion g ∩ O) ≠ ⊤ :=
  ne_top_of_le_ne_top (SFLean.Full.W.THW051.geometry_measure_of_valid g hg).1
    (measure_mono inter_subset_left)

theorem regionSize_le_size {g : Geometry} (hg : geometryValid g) (O : Set Point) :
    regionSize g O ≤ size g := by
  have hm := SFLean.Full.W.THW051.geometry_measure_of_valid g hg
  rw [← hm.2]
  apply ENNReal.toReal_mono (region_measure_finite hg univ)
  exact measure_mono (inter_subset_inter_right _ (subset_univ O))

theorem regionSize_zeroMode_le_one {g : Geometry} (hg : geometryValid g) (O : Set Point) :
    regionSize g O * zeroMode g ≤ 1 := by
  have hv := regionSize_le_size hg O
  cases g with
  | torus L =>
    have hs : 0 < L.val ^ 3 := pow_pos L.property 3
    have hi := mul_le_mul_of_nonneg_right hv (inv_nonneg.mpr hs.le)
    simpa only [size, zeroMode, mul_inv_cancel₀ hs.ne'] using hi
  | container U => simp [zeroMode]

theorem radius_scale_cube (p : Parameters) (b : ℝ)
    (hD : 0 < density p) (_hb : 0 < b) :
    radius p / (scale p b)^3 = p.alpha * b⁻¹^3 := by
  have hp : (Real.rpow (density p) (-1/3 : ℝ))^3 = (density p)⁻¹ := by
    simp only [Real.rpow_eq_pow]
    rw [← Real.rpow_mul_natCast hD.le]
    norm_num [Real.rpow_neg_one]
  rw [scale, mul_pow, hp, radius, inv_pow]
  field_simp

theorem freeEnergy_increment_steps (p : Parameters) (Cinc : ℝ)
    (hinc : UpperIncrementStatement p Cinc) (W : Point → ℝ) (hW : boundedField W)
    (n k : ℕ) (hmax : n+k ≤ 2*p.N) :
    freeEnergy p (n+k) W ≤ freeEnergy p n W + Cinc*p.alpha*(k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hi := ih (by omega)
    have hs := hinc (n+(k+1)) (by omega) hmax W hW
    have hn : n+(k+1)-1 = n+k := by omega
    rw [hn] at hs
    push_cast
    nlinarith

theorem outside_functional_lower (p : Parameters) (Cinc : ℝ)
    (hvar : GibbsVariationStatement p)
    (he : EnergyTargetStatement p (lowerConstant p.geometry) Cinc)
    {J j : ℕ} (hj : j ≤ J) (hJ : J ≤ p.N)
    {W : Point → ℝ} (hW : smallField W) (σ : State p.geometry (J-j))
    (hσ : stateValid (radius p) univ σ) (hk : finiteKinetic σ) (hS : finiteEntropy σ) :
    freeEnergy p J W - Cinc*p.alpha*(j : ℝ) ≤ functional p W σ := by
  have hZ := (he.1 (J-j) (by omega)).2 W (smallField_bounded hW)
  have hv := hvar (J-j) W (smallField_bounded hW) hZ σ hσ hk hS (state_smallField hσ hW).1
  have hi := freeEnergy_increment_steps p Cinc he.2.2.2.2 W (smallField_bounded hW)
    (J-j) j (by omega)
  rw [Nat.sub_add_cancel hj] at hi
  linarith

theorem inside_functional_lower (p : Parameters) (C : ℝ)
    (hp : parametersValid p) (hent : KineticEntropyStatement (1/3) C)
    {j : ℕ} {O : Set Point} (hO : IsOpen O)
    {σ : State p.geometry j} (hσ : stateValid (radius p) O σ) (hk : finiteKinetic σ)
    {W : Point → ℝ} (hW : smallField W) :
    (2/3 : ℝ)*stateKinetic σ - (p.T+1)*(j : ℝ) -
      C*p.T*regionSize p.geometry O*(zeroMode p.geometry + Real.rpow p.T (3/2 : ℝ)) ≤
        functional p W σ := by
  have hs := (hent (by norm_num) p.geometry hp.1 (radius p) j O σ hO
    (region_measure_finite hp.1 O) hσ hk p.T hp.2.2.2.1).2
  have hfield := (state_smallField hσ hW).2
  unfold functional
  linarith

theorem inside_positive_terms (p : Parameters) (b a : ℝ)
    (hp : spatialRegime p b)
    (hc : 3*a ≤ cubeConstant) (hn : 3*a ≤ nearConstant)
    (hcell : CellEnergyStatement) (hnear : NearEnergyStatement)
    {j : ℕ} {O : Set Point} {σ : State p.geometry j}
    (hσ : stateValid (radius p) O σ) (hk : finiteKinetic σ) :
    a*radius p*expect σ (pairCount p.geometry Finset.univ) +
      a*p.alpha*b⁻¹^3*expect σ
        (fun X => (nearCount p.geometry Finset.univ (scale p b) X : ℝ)) ≤
      (2/3 : ℝ)*stateKinetic σ := by
  have hr : 0 < radius p := div_pos hp.1.2.2.1 hp.1.2.2.2.2
  have hσu := stateValid_region_mono (subset_univ O) hσ
  have hc' := state_cell_energy hp.1.1 hr hcell hσu hk
  have hn' := state_near_energy (s := scale p b) hp.1.1 hr hp.2.2.2.2.2.2.1
    (hp.2.2.2.2.2.2.2.trans (by norm_num)) hnear hσu hk
  have hec : 0 ≤ expect σ (pairCount p.geometry Finset.univ) :=
    integral_nonneg fun X => SFLean.Full.W.THW045.pairCount_nonneg _ _ X
  have hen : 0 ≤ expect σ
      (fun X => (nearCount p.geometry Finset.univ (scale p b) X : ℝ)) :=
    integral_nonneg fun _ => by positivity
  have heq := radius_scale_cube p b hp.1.2.2.2.2 hp.2.2.2.2.1
  rw [mul_div_assoc, heq] at hn'
  have h1 := mul_le_mul_of_nonneg_right hc (mul_nonneg hr.le hec)
  have h2 := mul_le_mul_of_nonneg_right hn
    (mul_nonneg (mul_nonneg hp.1.2.2.1.le
      (pow_nonneg (inv_nonneg.mpr hp.2.2.2.2.1.le) 3)) hen)
  nlinarith only [hc', hn', h1, h2]

theorem entropy_shell_budget (p : Parameters) (C Cmask h : ℝ) (A : Finset Site)
    (hp : parametersValid p) (halpha : 1 ≤ p.alpha) (hT : p.T ≤ 1)
    (hC : 0 < C) (hmask : 0 < Cmask) (hh : 0 ≤ h) (hA : A.Nonempty)
    {O : Set Point} (hvolume : regionSize p.geometry O ≤ Cmask*(h+4)^3*(A.card : ℝ)) :
    C*p.T*regionSize p.geometry O*(zeroMode p.geometry + Real.rpow p.T (3/2 : ℝ)) +
      p.T*(-Real.log (1-Real.exp (-1))) ≤
        (C + C*Cmask + |Real.log (1-Real.exp (-1))| + 1)*
          p.alpha*(h+4)^3*(A.card : ℝ) := by
  have hR : 0 ≤ regionSize p.geometry O := ENNReal.toReal_nonneg
  have hT0 := hp.2.2.2.1.le
  have hpow := Real.rpow_le_one hT0 hT (by norm_num : (0 : ℝ) ≤ 3/2)
  have hzero := regionSize_zeroMode_le_one hp.1 O
  have hTpow : p.T * Real.rpow p.T (3/2 : ℝ) ≤ 1 :=
    (mul_le_mul hT hpow (Real.rpow_nonneg hT0 _) zero_le_one).trans_eq (one_mul 1)
  have h1 := mul_le_mul_of_nonneg_left hzero (mul_nonneg hC.le hT0)
  have h2 := mul_le_mul_of_nonneg_left hTpow (mul_nonneg hC.le hR)
  have h3 := mul_le_mul_of_nonneg_left hvolume hC.le
  have hcard : (1 : ℝ) ≤ A.card := by exact_mod_cast hA.card_pos
  have hpower : 1 ≤ (h+4)^3 := by nlinarith [sq_nonneg (h+4)]
  have hH : 1 ≤ (h+4)^3*(A.card : ℝ) := by nlinarith
  have hAH : 1 ≤ p.alpha*((h+4)^3*(A.card : ℝ)) := by nlinarith
  have hHle : (h+4)^3*(A.card : ℝ) ≤ p.alpha*((h+4)^3*(A.card : ℝ)) := by
    nlinarith
  have hl : p.T*(-Real.log (1-Real.exp (-1))) ≤ |Real.log (1-Real.exp (-1))| := by
    have hab := neg_le_abs (Real.log (1-Real.exp (-1)))
    have hmul := mul_le_mul_of_nonneg_left hab hT0
    have hmul' := mul_le_mul_of_nonneg_right hT (abs_nonneg (Real.log (1-Real.exp (-1))))
    linarith
  have hb1 := mul_le_mul_of_nonneg_left hAH hC.le
  have hb2 := mul_le_mul_of_nonneg_left hHle (mul_nonneg hC.le hmask.le)
  have hb3 := mul_le_mul_of_nonneg_left hAH (abs_nonneg (Real.log (1-Real.exp (-1))))
  have hct := mul_le_mul_of_nonneg_left hT hC.le
  nlinarith only [h1, h2, h3, hl, hb1, hb2, hb3, hAH, hct]

end SFLean.Full.W.ACAL50
