module

public import SFLean.Full.Contrib.CRM.Insertion
public import SFLean.W.DEDUP09.PlaneWaveMaps

@[expose] public section

noncomputable section

namespace SFLean.Full.W.CRM25

open SFLean.Full.Thermal.Energy

/-- Realize the prescribed insertion using the geometry-independent scalar maps. -/
theorem PlaneWaveMapsStatement_holds :
    SFLean.Full.Contrib.CRM.PlaneWaveMapsStatement := by
  intro p _ w hw j hj modes _
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  let f : FrameData p.geometry (n+1) :=
    ⟨modes, DEDUP09.insertionMap p.geometry (radius p) w hw n⟩
  refine ⟨f, rfl, ?_⟩
  intro m hm k _ u
  have hmn : m = n := by omega
  subst m
  exact DEDUP09.insertionMap_ae p.geometry (radius p) w hw n k u

end SFLean.Full.W.CRM25
