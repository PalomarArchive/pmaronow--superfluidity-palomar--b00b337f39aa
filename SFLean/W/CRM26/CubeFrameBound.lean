module

public import SFLean.Full.Contrib.CRM.Cube
public import SFLean.W.DEDUP10.PlaneWaveBound

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace SFLean.Full.W.CRM26

open SFLean.Full.Thermal.Energy

theorem CubeFrameBoundStatement_holds :
    SFLean.Full.Contrib.CRM.CubeFrameBoundStatement := by
  intro p hp L hbox w hw hb j hj f hlat hins
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hbox' : SFLean.Full.Contrib.DEDUP.FourierBox p.geometry L.val :=
    ⟨L.property, hbox⟩
  have hlat' : SFLean.Full.Contrib.DEDUP.LatticeAt L.val f.frequencies := by
    obtain ⟨l, _hl, hperiod, hfreq⟩ := hlat
    change l = L.val at hperiod
    subst l
    exact hfreq
  have hreal : ∀ k ∈ f.frequencies, ∀ v : Scalar p.geometry n,
      ∀ᵐ Y ∂configLaw p.geometry (n+1),
        f.insertion k v Y = v (Fin.tail Y) *
          (normalizedOrbital p.geometry (radius p) w (Fin.tail Y) (Y 0) : ℂ) *
            SFLean.Full.W.ARM22.phase k (Y 0) := by
    intro k hk v
    simpa only [Fin.cast_refl, Function.comp_id, SFLean.Full.W.ARM22.phase] using
      hins n rfl k hk v
  have hC : 0 ≤ 8*L.val^3/size p.geometry :=
    (div_pos (mul_pos (by norm_num) (pow_pos L.property 3)) hp.1.2).le
  intro u
  exact SFLean.Full.W.DEDUP10.adjoint_bound_of_synthesis
    f.frequencies f.insertion _ hC
    (SFLean.Full.W.DEDUP10.insertion_synthesis_norm_sq
      p.geometry hp.1.2 (radius p) w hw hb n L.val hbox' f hlat' hreal) u

end SFLean.Full.W.CRM26
