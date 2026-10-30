module

public import SFLean.W.AFD37.Inside
public import SFLean.W.AFD37.Errors

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD37
open Thermal.Energy Thermal.Spatial

theorem sector_lower (p : Parameters) (b Cinc C : ℝ) (hp : spatialRegime p b)
    (hent : KineticEntropyStatement (1/3) C)
    (hdec : Contrib.AFD.outsideDecrement p Cinc)
    (hn : NonzeroSectorsStatement p) (hheat : HeatSummabilityStatement p)
    (hvar : GibbsVariationStatement p)
    (hcell : CellEnergyStatement) (hnear : NearEnergyStatement)
    {J : ℕ} (hJ : J ≤ p.N) {O : Set Point} (hO : IsOpen O)
    (l : LocalizationData p.geometry J) (hl : localizationValid p O l)
    {W : Point → ℝ} (hW : smallField W) :
    shellA*radius p * (∑ j, l.weight j * expect (l.inside j) (pairCount p.geometry Finset.univ)) +
      shellA*p.alpha*b⁻¹^3 * (∑ j, l.weight j * expect (l.inside j)
        (fun X => (nearCount p.geometry Finset.univ (scale p b) X : ℝ))) -
      (Cinc*p.alpha+p.T+1)*(∑ j, (j.val : ℝ)*l.weight j) + freeEnergy p J W -
      C*p.T*regionSize p.geometry O * (zeroMode p.geometry + Real.rpow p.T (3/2 : ℝ)) ≤
        ∑ j, l.weight j*(functional p W (l.inside j)+functional p W (l.outside j)) := by
  let G := C*p.T*regionSize p.geometry O *
    (zeroMode p.geometry + Real.rpow p.T (3/2 : ℝ))
  have hsum : (∑ j, l.weight j *
      (shellA*radius p*expect (l.inside j) (pairCount p.geometry Finset.univ) +
        shellA*p.alpha*b⁻¹^3 * expect (l.inside j)
          (fun X => (nearCount p.geometry Finset.univ (scale p b) X : ℝ)) -
        (Cinc*p.alpha+p.T+1)*(j.val : ℝ) + freeEnergy p J W - G)) ≤
      ∑ j, l.weight j*(functional p W (l.inside j)+functional p W (l.outside j)) := by
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : 0 < l.weight j
    · have hv := hl.2.2 j hj
      have hi := inside_functional p b C hp hent hcell hnear hO hv.1 hv.2.1 hW
      have hjJ : j.val ≤ J := Nat.le_of_lt_succ j.isLt
      have hout := hvar (J-j.val) W (smallField_bounded hW)
        (hheat (J-j.val) (hn (J-j.val) (by omega)) W (smallField_bounded hW))
        (l.outside j) hv.2.2.2.1 hv.2.2.2.2.1 hv.2.2.2.2.2
        (smallField_expect hv.2.2.2.1 hW).1
      have hd := hdec J hJ j.val hjJ W (smallField_bounded hW)
      apply mul_le_mul_of_nonneg_left _ (hl.1 j)
      dsimp only [G]
      nlinarith only [hi, hout, hd]
    · have hz : l.weight j = 0 := le_antisymm (le_of_not_gt hj) (hl.1 j)
      simp [hz]
  have heq : (∑ j, l.weight j *
      (shellA*radius p*expect (l.inside j) (pairCount p.geometry Finset.univ) +
        shellA*p.alpha*b⁻¹^3 * expect (l.inside j)
          (fun X => (nearCount p.geometry Finset.univ (scale p b) X : ℝ)) -
        (Cinc*p.alpha+p.T+1)*(j.val : ℝ) + freeEnergy p J W - G)) =
      shellA*radius p * (∑ j, l.weight j * expect (l.inside j) (pairCount p.geometry Finset.univ)) +
        shellA*p.alpha*b⁻¹^3 * (∑ j, l.weight j * expect (l.inside j)
          (fun X => (nearCount p.geometry Finset.univ (scale p b) X : ℝ))) -
        (Cinc*p.alpha+p.T+1)*(∑ j, (j.val : ℝ)*l.weight j) + freeEnergy p J W - G := by
    calc
      _ = ∑ j, ((shellA*radius p) *
          (l.weight j * expect (l.inside j) (pairCount p.geometry Finset.univ)) +
          (shellA*p.alpha*b⁻¹^3) * (l.weight j * expect (l.inside j)
            (fun X => (nearCount p.geometry Finset.univ (scale p b) X : ℝ))) -
          (Cinc*p.alpha+p.T+1)*((j.val : ℝ)*l.weight j) +
          l.weight j*freeEnergy p J W - l.weight j*G) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.sum_mul, ← Finset.mul_sum, hl.2.1, one_mul]
  simpa only [heq, G] using hsum

theorem color_lower (p : Parameters) (b Cinc C : ℝ) (hp : spatialRegime p b)
    (hent : KineticEntropyStatement (1/3) C)
    (hdec : Contrib.AFD.outsideDecrement p Cinc)
    (hn : NonzeroSectorsStatement p) (hheat : HeatSummabilityStatement p)
    (hvar : GibbsVariationStatement p)
    (hcell : CellEnergyStatement) (hnear : NearEnergyStatement)
    {J : ℕ} (hJ : J ≤ p.N) {O : Set Point} (hO : IsOpen O)
    {m : Masks} {σ : State p.geometry J} (hσ : stateValid (radius p) univ σ)
    (l : LocalizationData p.geometry J) (hl : localizationValid p O l)
    (hcount : ColorCountStatement p) (hm : masksValid p.geometry O m)
    (hrel : localizationRelation σ m l)
    {W : Point → ℝ} (hW : smallField W)
    (hcolor : (∑ j, l.weight j*(functional p W (l.inside j)+functional p W (l.outside j))) -
      p.T*colorEntropy l ≤ functional p W σ + expect σ (particleSum (maskCost m))) :
    shellA*radius p * (∑ j, l.weight j * expect (l.inside j) (pairCount p.geometry Finset.univ)) +
      shellA*p.alpha*b⁻¹^3 * (∑ j, l.weight j * expect (l.inside j)
        (fun X => (nearCount p.geometry Finset.univ (scale p b) X : ℝ))) -
      (Cinc+3)*p.alpha*expect σ (particleSum (fun x => m.inside x^2)) -
      expect σ (particleSum (maskCost m)) -
      (C*p.T*regionSize p.geometry O * (zeroMode p.geometry + Real.rpow p.T (3/2 : ℝ)) +
        p.T*registerConstant) ≤ functional p W σ - freeEnergy p J W := by
  have hs := sector_lower p b Cinc C hp hent hdec hn hheat hvar hcell hnear hJ hO l hl hW
  have hcounts := hcount J O m σ l hm hσ hrel hl
  have hentropy := mul_le_mul_of_nonneg_left hcounts.2 hp.1.2.2.2.1.le
  have hM : 0 ≤ ∑ j, (j.val : ℝ)*l.weight j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hl.1 j)
  have hloss : (Cinc*p.alpha+2*p.T+1)*(∑ j, (j.val : ℝ)*l.weight j) ≤
      (Cinc+3)*p.alpha*(∑ j, (j.val : ℝ)*l.weight j) := by
    apply mul_le_mul_of_nonneg_right _ hM
    nlinarith only [hp.2.1, hp.2.2.2.1]
  rw [← hcounts.1]
  change _ ≤ functional p W σ - freeEnergy p J W
  dsimp only [registerConstant] at *
  nlinarith only [hs, hentropy, hcolor, hloss]

end SFLean.Full.W.AFD37
