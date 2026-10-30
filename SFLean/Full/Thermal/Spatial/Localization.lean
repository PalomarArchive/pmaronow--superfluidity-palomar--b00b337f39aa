module

public import SFLean.Full.Thermal.Spatial.Definitions
public import OAI.Analysis.HardSphere.Geometry.ScalarPartitionIms

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Thermal.Spatial
open Energy

structure Masks where
  inside : Point → ℝ
  outside : Point → ℝ

def maskCost (m : Masks) (x : Point) : ℝ :=
  (∑ c : Fin 3, ‖fderiv ℝ m.inside x (Pi.single c 1)‖^2) +
  ∑ c : Fin 3, ‖fderiv ℝ m.outside x (Pi.single c 1)‖^2

def masksValid (g : Geometry) (O : Set Point) (m : Masks) : Prop :=
  (∃ L : NNReal, LipschitzWith L m.inside ∧ LipschitzWith L m.outside) ∧
  periodicReal g 1 (fun X => m.inside (X 0)) ∧
  periodicReal g 1 (fun X => m.outside (X 0)) ∧
  (∀ x, m.inside x ^ 2 + m.outside x ^ 2 = 1) ∧
  tsupport m.inside ⊆ O

structure LocalizationData (g : Geometry) (J : ℕ) where
  weight : Fin (J+1) → ℝ
  inside : (j : Fin (J+1)) → State g j.val
  outside : (j : Fin (J+1)) → State g (J-j.val)

def colorEntropy {g : Geometry} {J : ℕ} (l : LocalizationData g J) : ℝ :=
  -∑ j, l.weight j * Real.log (l.weight j)

def sectorFactor {J : ℕ} (m : Masks) (j : ℕ) (X : Config J) : ℝ :=
  ∏ i, if i.val < j then m.inside (X i) else m.outside (X i)

def sectorKernel {g : Geometry} {J : ℕ} (σ : State g J) (m : Masks)
    (j : ℕ) (X Y : Config J) : ℂ :=
  (Nat.choose J j : ℂ) * (sectorFactor m j X : ℂ) * stateKernel σ X Y * (sectorFactor m j Y : ℂ)

def localizationRelation {g : Geometry} {J : ℕ} (σ : State g J)
    (m : Masks) (l : LocalizationData g J) : Prop :=
  (∀ j, l.weight j = (Nat.choose J j : ℝ)*expect σ (fun X => sectorFactor m j.val X ^ 2)) ∧
  (∀ j, 0 < l.weight j →
    (∀ᵐ X ∂configLaw g j.val, ∀ᵐ Y ∂configLaw g j.val,
      Integrable (fun Z => sectorKernel σ m j.val
        (joinConfig (Nat.le_of_lt_succ j.isLt) X Z)
        (joinConfig (Nat.le_of_lt_succ j.isLt) Y Z)) (configLaw g (J-j.val)) ∧
      stateKernel (l.inside j) X Y = (∫ Z, sectorKernel σ m j.val
        (joinConfig (Nat.le_of_lt_succ j.isLt) X Z)
        (joinConfig (Nat.le_of_lt_succ j.isLt) Y Z) ∂configLaw g (J-j.val)) / (l.weight j : ℂ)) ∧
    (∀ᵐ X ∂configLaw g (J-j.val), ∀ᵐ Y ∂configLaw g (J-j.val),
      Integrable (fun Z => sectorKernel σ m j.val
        (joinConfig (Nat.le_of_lt_succ j.isLt) Z X)
        (joinConfig (Nat.le_of_lt_succ j.isLt) Z Y)) (configLaw g j.val) ∧
      stateKernel (l.outside j) X Y = (∫ Z, sectorKernel σ m j.val
        (joinConfig (Nat.le_of_lt_succ j.isLt) Z X)
        (joinConfig (Nat.le_of_lt_succ j.isLt) Z Y) ∂configLaw g j.val) / (l.weight j : ℂ)))

def localizationValid (p : Parameters) {J : ℕ} (O : Set Point)
    (l : LocalizationData p.geometry J) : Prop :=
  (∀ j, 0 ≤ l.weight j) ∧ (∑ j, l.weight j) = 1 ∧
  ∀ j, 0 < l.weight j →
    stateValid (radius p) O (l.inside j) ∧ finiteKinetic (l.inside j) ∧ finiteEntropy (l.inside j) ∧
    stateValid (radius p) univ (l.outside j) ∧ finiteKinetic (l.outside j) ∧ finiteEntropy (l.outside j)

def ColorDomainStatement (p : Parameters) : Prop :=
  ∀ J O m (σ : State p.geometry J), IsOpen O → masksValid p.geometry O m →
    stateValid (radius p) univ σ → finiteKinetic σ →
    ∃ l : LocalizationData p.geometry J, localizationRelation σ m l ∧ localizationValid p O l

def ColorEnergyStatement (p : Parameters) : Prop :=
  ∀ J O m (σ : State p.geometry J) l W,
    masksValid p.geometry O m → stateValid (radius p) univ σ → finiteKinetic σ →
    localizationRelation σ m l → localizationValid p O l → boundedField W →
    Integrable (particleSum (maskCost m)) (positionLaw σ) ∧
    functional p W σ + expect σ (particleSum (maskCost m)) + p.T*entropy σ =
      ∑ j, l.weight j * (functional p W (l.inside j) + functional p W (l.outside j) +
        p.T*(entropy (l.inside j)+entropy (l.outside j)))

def ColorEntropyStatement (p : Parameters) : Prop :=
  ∀ J O m (σ : State p.geometry J) l,
    masksValid p.geometry O m → stateValid (radius p) univ σ → finiteKinetic σ → finiteEntropy σ →
    localizationRelation σ m l → localizationValid p O l →
      entropy σ ≤ colorEntropy l + ∑ j, l.weight j*(entropy (l.inside j)+entropy (l.outside j))

def ColorCountStatement (p : Parameters) : Prop :=
  ∀ J O m (σ : State p.geometry J) l,
    masksValid p.geometry O m → stateValid (radius p) univ σ →
    localizationRelation σ m l → localizationValid p O l →
    (∑ j, (j.val : ℝ)*l.weight j) = expect σ (particleSum (fun x => m.inside x ^ 2)) ∧
    colorEntropy l ≤ -Real.log (1-Real.exp (-1)) + ∑ j, (j.val : ℝ)*l.weight j

def TwoColorStatement (p : Parameters) : Prop :=
  ∀ J O m (σ : State p.geometry J), IsOpen O → masksValid p.geometry O m →
    stateValid (radius p) univ σ → finiteKinetic σ → finiteEntropy σ →
    ∃ l : LocalizationData p.geometry J, localizationRelation σ m l ∧ localizationValid p O l ∧
      ∀ W, boundedField W →
      (∑ j, l.weight j*(functional p W (l.inside j)+functional p W (l.outside j))) -
        p.T*colorEntropy l ≤ functional p W σ + expect σ (particleSum (maskCost m))

theorem twoColor_assembly (p : Parameters) (hT : 0 ≤ p.T)
    (hd : ColorDomainStatement p) (he : ColorEnergyStatement p)
    (hs : ColorEntropyStatement p) : TwoColorStatement p := by
  intro J O m σ hO hm hσ hk hS
  obtain ⟨l, hl, hv⟩ := hd J O m σ hO hm hσ hk
  refine ⟨l, hl, hv, ?_⟩
  intro W hW
  have he' := (he J O m σ l W hm hσ hk hl hv hW).2
  have hs' := mul_le_mul_of_nonneg_left (hs J O m σ l hm hσ hk hS hl hv) hT
  have hsplit :
      (∑ j, l.weight j * (functional p W (l.inside j) + functional p W (l.outside j) +
        p.T*(entropy (l.inside j)+entropy (l.outside j)))) =
      (∑ j, l.weight j*(functional p W (l.inside j)+functional p W (l.outside j))) +
        p.T * ∑ j, l.weight j*(entropy (l.inside j)+entropy (l.outside j)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsplit] at he'
  nlinarith

end SFLean.Full.Thermal.Spatial
