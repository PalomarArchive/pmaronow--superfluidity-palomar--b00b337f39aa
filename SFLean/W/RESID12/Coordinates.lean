module

public import SFLean.W.RESID12.Slices
public import SFLean.W.THW021.ScalarInjectivity

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID12
open SFLean.Full.Thermal.Energy

def leftDirection {i J : ℕ} (hi : i ≤ J) (p : Direction i) : Direction J :=
  (Fin.cast (Nat.add_sub_of_le hi) (Fin.castAdd (J-i) p.1), p.2)

def rightDirection {i J : ℕ} (hi : i ≤ J) (p : Direction (J-i)) : Direction J :=
  (Fin.cast (Nat.add_sub_of_le hi) (Fin.natAdd i p.1), p.2)

def leftCoordinates {i J : ℕ} (hi : i ≤ J) : Config i × Config (J-i) → Config J :=
  fun Z => joinConfig hi Z.1 Z.2

def rightCoordinates {i J : ℕ} (hi : i ≤ J) : Config (J-i) × Config i → Config J :=
  fun Z => joinConfig hi Z.2 Z.1

theorem leftCoordinates_preserving (g : Geometry) {i J : ℕ} (hi : i ≤ J) :
    MeasurePreserving (leftCoordinates hi)
      ((configLaw g i).prod (configLaw g (J-i))) (configLaw g J) :=
  THW008.joinConfig_measurePreserving g hi

theorem rightCoordinates_preserving (g : Geometry) {i J : ℕ} (hi : i ≤ J) :
    MeasurePreserving (rightCoordinates hi)
      ((configLaw g (J-i)).prod (configLaw g i)) (configLaw g J) := by
  let := THW008.configLaw_sigmaFinite g i
  let := THW008.configLaw_sigmaFinite g (J-i)
  exact (leftCoordinates_preserving g hi).comp (Measure.measurePreserving_swap)

theorem leftCoordinates_embedding {i J : ℕ} (hi : i ≤ J) :
    MeasurableEmbedding (leftCoordinates hi) := by
  let e : Config i × Config (J-i) ≃ₜ Config J :=
    (Fin.appendHomeomorph (X := Point) i (J-i)).trans
      (Homeomorph.piCongrLeft (Y := fun _ : Fin J => Point) (finCongr (Nat.add_sub_of_le hi)))
  exact e.measurableEmbedding

theorem rightCoordinates_embedding {i J : ℕ} (hi : i ≤ J) :
    MeasurableEmbedding (rightCoordinates hi) :=
  (leftCoordinates_embedding hi).comp MeasurableEquiv.prodComm.measurableEmbedding

theorem directions_split {g : Geometry} {i J : ℕ} (hi : i ≤ J) (u : Jet g J) :
    (∑ p : Direction i, ‖u.2 (leftDirection hi p)‖ ^ 2) +
      (∑ p : Direction (J-i), ‖u.2 (rightDirection hi p)‖ ^ 2) = kinetic u := by
  rw [kinetic, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have he := Fin.sum_univ_add (fun k : Fin (i+(J-i)) =>
    ∑ c : Fin 3, ‖u.2 (Fin.cast (Nat.add_sub_of_le hi) k,c)‖ ^ 2)
  have hs := Equiv.sum_comp (finCongr (Nat.add_sub_of_le hi))
    (fun k : Fin J => ∑ c : Fin 3, ‖u.2 (k,c)‖ ^ 2)
  exact he.symm.trans hs

theorem leftKinetic_le {g : Geometry} {i J : ℕ} (hi : i ≤ J) (u : Jet g J) :
    (∑ p : Direction i, ‖u.2 (leftDirection hi p)‖ ^ 2) ≤ kinetic u := by
  have hn : 0 ≤ ∑ p : Direction (J-i), ‖u.2 (rightDirection hi p)‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  linarith [directions_split hi u]

theorem rightKinetic_le {g : Geometry} {i J : ℕ} (hi : i ≤ J) (u : Jet g J) :
    (∑ p : Direction (J-i), ‖u.2 (rightDirection hi p)‖ ^ 2) ≤ kinetic u := by
  have hn : 0 ≤ ∑ p : Direction i, ‖u.2 (leftDirection hi p)‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  linarith [directions_split hi u]

theorem selected_summable {g : Geometry} {J a : ℕ}
    (d : Direction a → Direction J) (w : ℕ → ℝ) (v : ℕ → Jet g J)
    (hw : ∀ n, 0 ≤ w n) (hk : Summable (fun n => w n * kinetic (v n)))
    (hd : ∀ u : Jet g J, (∑ p : Direction a, ‖u.2 (d p)‖ ^ 2) ≤ kinetic u) :
    Summable (fun n => w n * ∑ p : Direction a, ‖(v n).2 (d p)‖ ^ 2) :=
  Summable.of_nonneg_of_le
    (fun n => mul_nonneg (hw n) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
    (fun n => mul_le_mul_of_nonneg_left (hd (v n)) (hw n)) hk

end SFLean.Full.W.RESID12
