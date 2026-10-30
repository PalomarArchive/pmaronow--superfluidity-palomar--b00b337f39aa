module

public import SFLean.W.RESID228.SameColor

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID228
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.AFD27 SFLean.Full.W.THW071

theorem prod_erase_as_ite {I : Type*} [Fintype I] [DecidableEq I] (f : I → ℝ) (p : I) :
    (∏ i ∈ Finset.univ.erase p, f i) = ∏ i, if i = p then 1 else f i := by
  rw [← Finset.prod_erase_mul Finset.univ (fun i => if i = p then 1 else f i) (Finset.mem_univ p)]
  simp only [ite_true, mul_one]
  apply Finset.prod_congr rfl
  intro i hi
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
  simp only [ite_eq_right hi]

theorem colorFactor_append {a b : ℕ} (m : Masks) (X : Config a) (Y : Config b) :
    colorFactor m (firstLabels (a+b) a) (Fin.append X Y) =
      sameFactor m.inside X * sameFactor m.outside Y := by
  simp [colorFactor, firstLabels, Fin.prod_univ_add, sameFactor]

theorem colorDerivative_append_left {a b : ℕ} (m : Masks) (X : Config a) (Y : Config b)
    (p : Direction a) :
    colorDerivative m (firstLabels (a+b) a) (Fin.castAdd b p.1,p.2) (Fin.append X Y) =
      ((∏ i ∈ Finset.univ.erase p.1, m.inside (X i)) *
        fderiv ℝ m.inside (X p.1) (Pi.single p.2 1)) * sameFactor m.outside Y := by
  have hcross (i : Fin a) (k : Fin b) : Fin.castAdd b i ≠ Fin.natAdd a k := by
    intro h
    have hh := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hh
    have hi := i.isLt
    omega
  have hcross' (k : Fin b) (i : Fin a) : Fin.natAdd a k ≠ Fin.castAdd b i := (hcross i k).symm
  simp only [colorDerivative, prod_erase_as_ite]
  rw [Fin.prod_univ_add]
  simp [AFD27.choice, choiceDerivative, firstLabels, sameFactor, ← prod_erase_as_ite, mul_assoc,
    mul_left_comm, mul_comm, hcross']

theorem colorDerivative_append_right {a b : ℕ} (m : Masks) (X : Config a) (Y : Config b)
    (p : Direction b) :
    colorDerivative m (firstLabels (a+b) a) (Fin.natAdd a p.1,p.2) (Fin.append X Y) =
      ((∏ i ∈ Finset.univ.erase p.1, m.outside (Y i)) *
        fderiv ℝ m.outside (Y p.1) (Pi.single p.2 1)) * sameFactor m.inside X := by
  have hcross (i : Fin a) (k : Fin b) : Fin.castAdd b i ≠ Fin.natAdd a k := by
    intro h
    have hh := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hh
    have hi := i.isLt
    omega
  simp only [colorDerivative, prod_erase_as_ite]
  rw [Fin.prod_univ_add]
  simp [AFD27.choice, choiceDerivative, firstLabels, sameFactor, ← prod_erase_as_ite, mul_assoc,
    mul_comm, hcross]

end SFLean.Full.W.RESID228
