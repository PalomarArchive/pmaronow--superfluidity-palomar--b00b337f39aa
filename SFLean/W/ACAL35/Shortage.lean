module

public import SFLean.W.ACAL35.Localization
public import SFLean.W.ACAL35.Numerics

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ACAL35
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem least_lowerConstant_pos : 0 < cubeConstant/16 := by
  unfold cubeConstant
  positivity

theorem least_lowerConstant_le (g : Geometry) : cubeConstant/16 ≤ lowerConstant g := by
  have h := least_lowerConstant_pos
  cases g <;> simp only [lowerConstant] <;> linarith

theorem shortage_at
    (hvolume : SFLean.Full.Contrib.ACAL35.CellVolumeStatement)
    (hsupport : SFLean.Full.Contrib.ACAL35.OutsideSupportStatement)
    (hweak : SFLean.Full.Contrib.ACAL.WeakBasisStatement)
    (hcolor : ∀ p, parametersValid p → TwoColorStatement p)
    (hke : SFLean.Full.Contrib.ACAL.KineticEntropyStatement)
    (Cinc Cfill Cent Cm eta E : ℝ) (hinc : 0 < Cinc) (hfillcost : 0 < Cfill)
    (hCent : 0 < Cent) (hentropy : KineticEntropyStatement 1 Cent)
    (hCm : 0 < Cm) (he : 0 < eta) (he1 : eta < 1)
    (hE : E = 2*Cent + |(-Real.log (1-Real.exp (-1)))| + 1)
    (p : Parameters) (hp : parametersValid p) (ha : 2 ≤ p.alpha) (hT : p.T ≤ 1)
    (hr : radius p < 1/32) (hD : 2 ≤ eta*density p)
    (hbase : 4*Cfill ≤ (cubeConstant/16)*p.alpha)
    (hslope : 4*Cfill*eta ≤ cubeConstant/16)
    (herror : 8*E ≤ (cubeConstant/16)*eta*density p)
    (henergy : EnergyTargetStatement p (lowerConstant p.geometry) Cinc)
    (hfill : FillingVectorStatement p eta Cfill)
    (hisometry : ∀ A k psi, FillingIsometryStatement p A k psi)
    (A : Finset Site) (phi : Point → ℝ) (Cphi : ℝ) (hA : interiorSites p.geometry A)
    (hprofile : SFLean.Full.Fix2.THM1.ShortageProfileStatementV2 p A phi Cphi)
    (hcost : ∀ x, (SFLean.Full.Fix2.THM1.removalMasksV2 p.geometry A).inside x ^ 2 +
      maskCost (SFLean.Full.Fix2.THM1.removalMasksV2 p.geometry A) x ≤ Cm*phi x) :
    ShortagePenaltyStatement p A phi ((cubeConstant/16)*eta/8) ((Cinc+3)*Cm) := by
  intro σ hσ hK
  have hS := finite_entropy p hp hke σ hσ hK
  have hprof := SFLean.Full.Fix2.THM1.shortageProfile_forget_v2 p A phi Cphi hprofile
  obtain ⟨hphi, hQ⟩ := profile_expectation hprof σ hσ
  refine ⟨hS, hphi, ?_⟩
  have hvar := variation_of_weakBasis hweak p hp.1
  by_cases hempty : A = ∅
  · have hg := hvar p.N (fun _ => 0) zeroField_bounded
      ((henergy.1 _ (by omega)).2 _ zeroField_bounded) σ hσ hK hS (by
        have hz : particleSum (j:=p.N) (fun _ => 0) = (fun _ => (0 : ℝ)) := by
          funext X
          simp [particleSum]
        rw [hz]
        exact integrable_zero _ _ _)
    simp only [hempty, Finset.card_empty, Nat.cast_zero, mul_zero, zero_sub]
    have hneg : 0 ≤ ((Cinc+3)*Cm)*p.alpha*expect σ (particleSum phi) := by positivity
    linarith
  have hAn : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
  obtain ⟨hsize, hvol⟩ := hvolume p.geometry hp.1 A hAn hA
  obtain ⟨hkN, hklo, hkhi⟩ := filling_number_bounds p hp A hAn hsize eta he he1 hD
  obtain ⟨psi, hpsi, hnpsi, hkinpsi, hspsi⟩ := hfill A hAn hA
  let k := fillingNumber p A eta
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hc := least_lowerConstant_pos
  have hcard : 1 ≤ (A.card : ℝ) := by exact_mod_cast hAn.card_pos
  have hcostpaid : kinetic psi ≤ (cubeConstant/16)/2*p.alpha*(k : ℝ) := by
    exact hkinpsi.trans (filling_cost_absorb (cubeConstant/16) Cfill p.alpha eta
      (density p) (A.card : ℝ) (k : ℝ) hc hfillcost hp.2.2.1.le he hp.2.2.2.2
      (by linarith) hk0 hkhi hbase hslope)
  obtain ⟨_, chi, _, _, _, _, _, _, hm, hmaskone, _⟩ := hprofile
  let m := SFLean.Full.Fix2.THM1.removalMasksV2 p.geometry A
  obtain ⟨l, hl, hv, hloc⟩ := hcolor p hp p.N (centralRegion p.geometry A (1/2)) m σ
    (centralRegion_open _ _ _) hm hσ hK hS
  have houtside (j : Fin (p.N+1)) (hj : 0 < l.weight j) :
      freeEnergy p p.N (fun _ => 0) + ((cubeConstant/16)*p.alpha*(k : ℝ)-kinetic psi) -
        Cinc*p.alpha*(j.val : ℝ) ≤ functional p (fun _ => 0) (l.outside j) := by
    have hh := outside_filling_bound p A k j.val (lowerConstant p.geometry) Cinc psi
      (l.outside j) henergy hvar (hisometry A k psi) hpsi hnpsi hspsi
      (by linarith) hkN (by omega) (hv.2.2 j hj).2.2.2.1
      (hv.2.2 j hj).2.2.2.2.1 (hv.2.2 j hj).2.2.2.2.2
      (hsupport p hp p.N _ m σ l A hm hσ hl hv hmaskone j hj)
    have hlow := mul_le_mul_of_nonneg_right (least_lowerConstant_le p.geometry)
      (show 0 ≤ p.alpha*(k : ℝ) by positivity)
    nlinarith only [hh, hlow]
  have hlocbound := localized_freeEnergy_lower p hp hT A hAn hsize hvol Cent hCent hentropy
    m hm σ hσ l hl hv (hloc (fun _ => 0) zeroField_bounded)
    ((cubeConstant/16)*p.alpha*(k : ℝ)-kinetic psi) Cinc houtside
  obtain ⟨hn, hz, hbudget⟩ := mask_expectation_budget hprof σ hσ _ m hm Cm hcost
  have hEpos : 0 < E := by rw [hE]; positivity
  have hreg : p.T*(-Real.log (1-Real.exp (-1))) ≤
      |(-Real.log (1-Real.exp (-1)))| * (A.card : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left
      (le_abs_self (-Real.log (1-Real.exp (-1)))) hp.2.2.2.1.le
    have h2 := mul_le_mul_of_nonneg_right hT (abs_nonneg (-Real.log (1-Real.exp (-1))))
    have h3 := mul_le_mul_of_nonneg_left hcard (abs_nonneg (-Real.log (1-Real.exp (-1))))
    nlinarith only [h1, h2, h3]
  have hraw : (cubeConstant/16)/2*p.alpha*(k : ℝ) -
      (Cinc*p.alpha+2)*expect σ (particleSum (fun x => m.inside x ^ 2)) -
      expect σ (particleSum (maskCost m)) - E*(A.card : ℝ) ≤
        functional p (fun _ => 0) σ-freeEnergy p p.N (fun _ => 0) := by
    have htemp := mul_le_mul_of_nonneg_right hT hn
    rw [hE]
    nlinarith only [hlocbound, hcostpaid, hreg, htemp, hcard]
  exact (shortage_scalar (cubeConstant/16) eta E p.alpha (density p) (A.card : ℝ) (k : ℝ)
    Cinc Cm (expect σ (particleSum phi))
    (expect σ (particleSum (fun x => m.inside x ^ 2))) (expect σ (particleSum (maskCost m)))
    hc he hEpos (by linarith) hp.2.2.2.2 (by positivity) hklo herror hinc hCm hn hz hbudget).trans hraw

theorem ShortageLocalizationStatement_of_residuals
    (hvolume : SFLean.Full.Contrib.ACAL35.CellVolumeStatement)
    (hcost : SFLean.Full.Contrib.ACAL35.RemovalCostStatement)
    (hsupport : SFLean.Full.Contrib.ACAL35.OutsideSupportStatement) :
    SFLean.Full.Contrib.ACAL.ShortageLocalizationStatement := by
  intro hweak hcolor hke Cinc Cfill hinc hfill
  obtain ⟨Cent, hCent, hentropy⟩ := hke 1 zero_lt_one
  obtain ⟨Cm, hCm, hmask⟩ := hcost
  have hc := least_lowerConstant_pos
  let E := 2*Cent + |(-Real.log (1-Real.exp (-1)))| + 1
  have hE : 0 < E := by dsimp only [E]; positivity
  obtain ⟨am, eta, D0, ham, he, he1, hD0, hbase, hslope, hfloor, herror⟩ :=
    choose_constants (cubeConstant/16) Cfill E least_lowerConstant_pos hfill hE
  refine ⟨am, eta, 1, (cubeConstant/16)*eta/8, (Cinc+3)*Cm, D0,
    ham, he, he1, zero_lt_one, by positivity, by positivity, hD0, ?_⟩
  intro p hp ha hD hT hr _ henergy hfv hisometry A phi Cphi hA hprofile
  apply shortage_at hvolume hsupport hweak hcolor hke Cinc Cfill Cent Cm eta E
    hinc hfill hCent hentropy hCm he he1 rfl p hp (ham.trans ha) hT hr
    (hfloor.trans (mul_le_mul_of_nonneg_left hD he.le))
    (hbase.trans (mul_le_mul_of_nonneg_left ha least_lowerConstant_pos.le)) hslope
    (herror.trans (mul_le_mul_of_nonneg_left hD (by positivity)))
    henergy hfv hisometry A phi Cphi hA hprofile (hmask p hp A phi Cphi hA hprofile)

end SFLean.Full.W.ACAL35
