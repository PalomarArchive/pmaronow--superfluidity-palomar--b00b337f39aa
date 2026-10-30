module

public import SFLean.W.RESID11.MaskBlocks
public import SFLean.W.AFD27.ColorJets

@[expose] public section

noncomputable section

open Classical MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.RESID224

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.RESID11 SFLean.Full.W.AFD27 SFLean.Full.W.THW071

theorem prod_erase_as_prod {I : Type*} [Fintype I] [DecidableEq I]
    (f : I → ℝ) (q : I) :
    (∏ i ∈ Finset.univ.erase q, f i) = ∏ i, if i = q then 1 else f i := by
  rw [Finset.prod_ite]
  simp only [Finset.prod_const_one, one_mul]
  congr 1
  ext i
  simp [ne_comm]

theorem colorDerivative_right {J a b : ℕ} (h : a+b = J) (m : Masks)
    (Z : Config a) (X : Config b) (p : Direction b) :
    colorDerivative m (firstLabels J a) (Fin.cast h (Fin.natAdd a p.1),p.2)
      (Fin.append Z X ∘ Fin.cast h.symm) =
        blockFactor m.inside Z * (∏ k ∈ Finset.univ.erase p.1, m.outside (X k)) *
          fderiv ℝ m.outside (X p.1) (Pi.single p.2 1) := by
  subst J
  simp only [Fin.cast_refl, Function.comp_id]
  unfold colorDerivative
  rw [prod_erase_as_prod, Fin.prod_univ_add, prod_erase_as_prod]
  have hne (i : Fin a) : Fin.castAdd b i ≠ Fin.natAdd a p.1 := by
    intro h
    have := congrArg Fin.val h
    have := i.isLt
    simp only [Fin.val_castAdd, Fin.val_natAdd] at *
    omega
  simp (disch := omega) [AFD27.choice, choiceDerivative, firstLabels, blockFactor, hne]

end SFLean.Full.W.RESID224
