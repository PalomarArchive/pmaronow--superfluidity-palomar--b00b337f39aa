module

public import SFLean.Full.Cycles.CountingNodes

@[expose] public section

noncomputable section

namespace SFLean.Full.W.CYW003

open SFLean.Full.Cycles

theorem MarkedCycleCodingStatement_holds : SFLean.Full.Cycles.MarkedCycleCodingStatement := by
  classical
  intro hcode hsupport horbit hroot N m hm hmn
  obtain ⟨e, he⟩ := hsupport horbit hroot N m hm hmn
  have hc (S : {S : Finset (Fin N) // S.card = m}) :
      Nonempty (SingleCycle S.val ≃ Equiv.Perm (Fin (m - 1))) := by
    have hS : S.val.Nonempty := Finset.card_pos.mp (by omega)
    simpa only [S.property] using hcode N S.val hS
  let c := fun S => Classical.choice (hc S)
  let f : SupportedData N m ≃ CycleData N m :=
    Equiv.sigmaEquivProdOfEquiv (fun S =>
      Equiv.prodCongr (c S) (Equiv.refl (Equiv.Perm (Fin (N - m)))))
  refine ⟨e.trans f, ?_⟩
  intro p
  exact he p

end SFLean.Full.W.CYW003
