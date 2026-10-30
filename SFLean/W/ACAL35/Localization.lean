module

public import SFLean.W.ACAL35.EnergyComparison
public import SFLean.W.THW061.ColorEnergy

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ACAL35
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem centralRegion_open (g : Geometry) (A : Finset Site) (a : ℝ) :
    IsOpen (centralRegion g A a) := by
  have heq : centralRegion g A a =
      ⋃ v ∈ A, ⋂ c : Fin 3, {x : Point | coordinateDistance g x (sitePoint v) c < a} := by
    ext x
    simp [centralRegion]
  rw [heq]
  apply isOpen_iUnion
  intro v
  apply isOpen_iUnion
  intro _
  apply isOpen_iInter_of_finite
  intro c
  apply isOpen_lt _ continuous_const
  cases g <;> dsimp only [coordinateDistance] <;> fun_prop

theorem profile_expectation {p : Parameters} {A : Finset Site} {phi : Point → ℝ}
    {C : ℝ} (hprofile : ShortageProfileStatement p A phi C)
    (σ : State p.geometry p.N) (hσ : stateValid (radius p) univ σ) :
    Integrable (particleSum phi) (positionLaw σ) ∧ 0 ≤ expect σ (particleSum phi) := by
  obtain ⟨L, hL⟩ := hprofile.1.2.2.1
  have hi := (SFLean.Full.W.THW023.StateLawStatement_holds p.geometry (radius p) p.N
    univ σ hσ).2 (particleSum phi) hL.continuous.measurable hprofile.1.2.2.2
  exact ⟨hi.1, integral_nonneg (fun X => Finset.sum_nonneg (fun i _ => (hprofile.2.1 (X i)).1))⟩

theorem mask_expectation_budget {p : Parameters} {A : Finset Site} {phi : Point → ℝ}
    {C : ℝ} (hprofile : ShortageProfileStatement p A phi C)
    (σ : State p.geometry p.N) (hσ : stateValid (radius p) univ σ)
    (O : Set Point) (m : Masks) (hm : masksValid p.geometry O m) (Cm : ℝ)
    (hcost : ∀ x, m.inside x ^ 2 + maskCost m x ≤ Cm*phi x) :
    0 ≤ expect σ (particleSum (fun x => m.inside x ^ 2)) ∧
      0 ≤ expect σ (particleSum (maskCost m)) ∧
      expect σ (particleSum (fun x => m.inside x ^ 2)) +
        expect σ (particleSum (maskCost m)) ≤ Cm*expect σ (particleSum phi) := by
  have hi := SFLean.Full.W.THW063.color_count_integrable p p.N O m σ hm hσ
  have hz := SFLean.Full.W.THW061.particleSum_maskCost_integrable σ (radius p) O m hσ hm
  have hphi := (profile_expectation hprofile σ hσ).1
  refine ⟨integral_nonneg (fun X => Finset.sum_nonneg (fun i _ => sq_nonneg _)),
    integral_nonneg (fun X => Finset.sum_nonneg (fun i _ =>
      SFLean.Full.W.THW061.maskCost_nonneg m _)), ?_⟩
  have hpoint (X : Config p.N) :
      particleSum (fun x => m.inside x ^ 2) X + particleSum (maskCost m) X ≤
        Cm*particleSum phi X := by
    simp only [particleSum, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => hcost (X i))
  have hb := integral_mono (hi.add hz) (hphi.const_mul Cm) hpoint
  dsimp only [Pi.add_apply] at hb
  simpa only [integral_add hi hz, integral_const_mul, expect] using hb

theorem finite_entropy (p : Parameters) (hp : parametersValid p)
    (hke : SFLean.Full.Contrib.ACAL.KineticEntropyStatement)
    (σ : State p.geometry p.N) (hσ : stateValid (radius p) univ σ) (hK : finiteKinetic σ) :
    finiteEntropy σ := by
  obtain ⟨C, _, he⟩ := hke 1 zero_lt_one
  have hm := SFLean.Full.W.THW051.geometry_measure_of_valid p.geometry hp.1
  exact (he zero_lt_one p.geometry hp.1 (radius p) p.N univ σ isOpen_univ
    (by simpa only [inter_univ] using hm.1) hσ hK p.T hp.2.2.2.1).1

theorem localized_freeEnergy_lower (p : Parameters) (hp : parametersValid p) (hT : p.T ≤ 1)
    (A : Finset Site) (hA : A.Nonempty) (hsize : (A.card : ℝ) ≤ size p.geometry)
    (hvol : regionSize p.geometry (centralRegion p.geometry A (1/2)) ≤ (A.card : ℝ))
    (C : ℝ) (hC : 0 < C) (hke : KineticEntropyStatement 1 C)
    (m : Masks) (hm : masksValid p.geometry (centralRegion p.geometry A (1/2)) m)
    (σ : State p.geometry p.N) (hσ : stateValid (radius p) univ σ)
    (l : LocalizationData p.geometry p.N) (hl : localizationRelation σ m l)
    (hv : localizationValid p (centralRegion p.geometry A (1/2)) l)
    (hcolor : (∑ j, l.weight j*(functional p (fun _ => 0) (l.inside j) +
        functional p (fun _ => 0) (l.outside j))) - p.T*colorEntropy l ≤
      functional p (fun _ => 0) σ + expect σ (particleSum (maskCost m)))
    (gain Cinc : ℝ)
    (houtside : ∀ j, 0 < l.weight j →
      freeEnergy p p.N (fun _ => 0)+gain-Cinc*p.alpha*(j.val : ℝ) ≤
        functional p (fun _ => 0) (l.outside j)) :
    freeEnergy p p.N (fun _ => 0) + gain - 2*C*(A.card : ℝ) -
      p.T*(-Real.log (1-Real.exp (-1))) -
      (Cinc*p.alpha+2*p.T)*expect σ (particleSum (fun x => m.inside x ^ 2)) ≤
      functional p (fun _ => 0) σ + expect σ (particleSum (maskCost m)) := by
  have hsector (j : Fin (p.N+1)) :
      l.weight j * (freeEnergy p p.N (fun _ => 0)+gain-2*C*(A.card : ℝ) -
        (Cinc*p.alpha+p.T)*(j.val : ℝ)) ≤
      l.weight j*(functional p (fun _ => 0) (l.inside j)+functional p (fun _ => 0) (l.outside j)) := by
    by_cases hj : 0 < l.weight j
    · have hin := central_inside_bound p hp hT C hC hke A hA hsize
        (centralRegion_open _ _ _) hvol (l.inside j) (hv.2.2 j hj).1 (hv.2.2 j hj).2.1
      exact mul_le_mul_of_nonneg_left (by linarith [houtside j hj]) hj.le
    · have hz : l.weight j = 0 := le_antisymm (le_of_not_gt hj) (hv.1 j)
      simp [hz]
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin (p.N+1)))) => hsector j)
  have heq : (∑ j, l.weight j * (freeEnergy p p.N (fun _ => 0)+gain-2*C*(A.card : ℝ) -
        (Cinc*p.alpha+p.T)*(j.val : ℝ))) =
      (freeEnergy p p.N (fun _ => 0)+gain-2*C*(A.card : ℝ))*(∑ j, l.weight j) -
        (Cinc*p.alpha+p.T)*(∑ j, (j.val : ℝ)*l.weight j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hcount := SFLean.Full.W.THW063.ColorCountStatement_holds p p.N
    (centralRegion p.geometry A (1/2)) m σ l hm hσ hl hv
  rw [heq, hv.2.1, hcount.1, mul_one] at hsum
  have hreg := mul_le_mul_of_nonneg_left hcount.2 hp.2.2.2.1.le
  rw [hcount.1] at hreg
  linarith

end SFLean.Full.W.ACAL35
