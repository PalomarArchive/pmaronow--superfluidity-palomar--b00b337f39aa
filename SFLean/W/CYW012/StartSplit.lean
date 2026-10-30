module

public import SFLean.Full.Cycles.ProductNodes

@[expose] public section

noncomputable section
open MeasureTheory Set
namespace SFLean.Full.W.CYW012
open SFLean.Full.Defs.Paths SFLean.Full.Cycles

theorem startLaw_pi (N : ℕ) (L : Length) :
    startLaw N L = Measure.pi (fun _ : Fin N =>
      euclideanLebesgue.restrict {x : R3 | ∀ c, x c ∈ Ico 0 L.val}) := by
  have hc : fundamentalCube N L =
      Set.univ.pi (fun _ : Fin N => {x : R3 | ∀ c, x c ∈ Ico 0 L.val}) := by
    ext X
    simp [fundamentalCube]
  unfold startLaw configurationLebesgue
  let : SigmaFinite euclideanLebesgue := by
    unfold euclideanLebesgue
    infer_instance
  rw [hc, Measure.restrict_pi_pi]

theorem StartProductSplitStatement_holds : StartProductSplitStatement := by
  intro N m r e L
  rw [startLaw_pi, startLaw_pi, startLaw_pi]
  let μ := euclideanLebesgue.restrict {x : R3 | ∀ c, x c ∈ Ico 0 L.val}
  have hμ : SigmaFinite μ := by
    dsimp [μ, euclideanLebesgue]
    infer_instance
  let := hμ
  have he : splitStart e =
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin r => R3)) ∘
      (MeasurableEquiv.piCongrLeft (fun _ : Fin m ⊕ Fin r => R3) e) := by
    funext X
    apply Prod.ext <;> funext j <;>
      simp [splitStart, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft,
        MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi, Equiv.piCongrLeft']
  rw [he]
  exact ((measurePreserving_sumPiEquivProdPi
    (fun _ : Fin m ⊕ Fin r => μ)).comp
      (measurePreserving_piCongrLeft (α := fun _ : Fin m ⊕ Fin r => R3)
        (fun _ => μ) e)).map_eq

end SFLean.Full.W.CYW012
