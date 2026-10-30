module

public import SFLean.W.ACAL50.ShellEstimates

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.ACAL50
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.Fix2.THM1

theorem color_sum_lower (p : Parameters) (b a Cinc C : ℝ)
    (hp : spatialRegime p b) (hc : 3*a ≤ cubeConstant) (hn : 3*a ≤ nearConstant)
    (hent : KineticEntropyStatement (1/3) C)
    (hvar : GibbsVariationStatement p)
    (he : EnergyTargetStatement p (lowerConstant p.geometry) Cinc)
    (hcell : CellEnergyStatement) (hnear : NearEnergyStatement)
    {J : ℕ} (hJ : J ≤ p.N) {O : Set Point} {m : Masks} (hO : IsOpen O)
    (hm : masksValid p.geometry O m) {W : Point → ℝ} (hW : smallField W)
    {σ : State p.geometry J} (hσ : stateValid (radius p) univ σ)
    {l : LocalizationData p.geometry J} (hl : localizationRelation σ m l)
    (hv : localizationValid p O l) (hcount : ColorCountStatement p)
    (htwo : (∑ j, l.weight j * (functional p W (l.inside j) +
        functional p W (l.outside j))) - p.T*colorEntropy l ≤
      functional p W σ + expect σ (particleSum (maskCost m))) :
    a*radius p*(∑ j, l.weight j*expect (l.inside j) (pairCount p.geometry Finset.univ)) +
      a*p.alpha*b⁻¹^3*(∑ j, l.weight j*expect (l.inside j)
        (fun X => (nearCount p.geometry Finset.univ (scale p b) X : ℝ))) -
      (Cinc*p.alpha+2*p.T+1)*(∑ j, (j.val : ℝ)*l.weight j) -
      C*p.T*regionSize p.geometry O*(zeroMode p.geometry+Real.rpow p.T (3/2 : ℝ)) -
      p.T*(-Real.log (1-Real.exp (-1))) ≤
        functional p W σ + expect σ (particleSum (maskCost m)) - freeEnergy p J W := by
  let R := C*p.T*regionSize p.geometry O*(zeroMode p.geometry+Real.rpow p.T (3/2 : ℝ))
  have hsector (j : Fin (J+1)) :
      l.weight j * (a*radius p*expect (l.inside j) (pairCount p.geometry Finset.univ) +
        a*p.alpha*b⁻¹^3*expect (l.inside j)
          (fun X => (nearCount p.geometry Finset.univ (scale p b) X : ℝ)) + freeEnergy p J W -
        (Cinc*p.alpha+p.T+1)*(j.val : ℝ) - R) ≤
      l.weight j * (functional p W (l.inside j)+functional p W (l.outside j)) := by
    by_cases hj : 0 < l.weight j
    · have hjJ : j.val ≤ J := Nat.le_of_lt_succ j.isLt
      obtain ⟨hin, hkin, _, hout, hkout, hSout⟩ := hv.2.2 j hj
      have hi := inside_functional_lower p C hp.1 hent hO hin hkin hW
      have hpos := inside_positive_terms p b a hp hc hn hcell hnear hin hkin
      have ho := outside_functional_lower p Cinc hvar he hjJ hJ hW (l.outside j)
        hout hkout hSout
      apply mul_le_mul_of_nonneg_left _ (hv.1 j)
      dsimp only [R] at *
      linarith
    · have hz : l.weight j = 0 := le_antisymm (le_of_not_gt hj) (hv.1 j)
      simp only [hz, zero_mul, le_refl]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hsector j)
  have hsum_eq :
      (∑ j, l.weight j * (a*radius p*expect (l.inside j) (pairCount p.geometry Finset.univ) +
        a*p.alpha*b⁻¹^3*expect (l.inside j)
          (fun X => (nearCount p.geometry Finset.univ (scale p b) X : ℝ)) + freeEnergy p J W -
        (Cinc*p.alpha+p.T+1)*(j.val : ℝ) - R)) =
      a*radius p*(∑ j, l.weight j*expect (l.inside j) (pairCount p.geometry Finset.univ)) +
        a*p.alpha*b⁻¹^3*(∑ j, l.weight j*expect (l.inside j)
          (fun X => (nearCount p.geometry Finset.univ (scale p b) X : ℝ))) + freeEnergy p J W -
        (Cinc*p.alpha+p.T+1)*(∑ j, (j.val : ℝ)*l.weight j) - R := by
    calc
      _ = (∑ j, a*radius p*(l.weight j*expect (l.inside j)
            (pairCount p.geometry Finset.univ))) +
          (∑ j, a*p.alpha*b⁻¹^3*(l.weight j*expect (l.inside j)
            (fun X => (nearCount p.geometry Finset.univ (scale p b) X : ℝ)))) +
          (∑ j, l.weight j*freeEnergy p J W) -
          (∑ j, (Cinc*p.alpha+p.T+1)*((j.val : ℝ)*l.weight j)) -
          ∑ j, l.weight j*R := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul,
          ← Finset.mul_sum, ← Finset.sum_mul, hv.2.1]
        ring
  rw [hsum_eq] at hsum
  have hentropy := (hcount J O m σ l hm hσ hl hv).2
  have hT := mul_le_mul_of_nonneg_left hentropy hp.1.2.2.2.1.le
  dsimp only [R] at hsum
  nlinarith only [hsum, htwo, hT]

end SFLean.Full.W.ACAL50
