module

public import SFLean.W.RESID207.TensorCore
public import SFLean.W.RESID207.BufferedDomains

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.RESID207
open Thermal.Energy Thermal.Spatial

theorem SeparatedTensorDomainStatement_holds :
    SFLean.Full.Contrib.ACAL28.SeparatedTensorDomainStatement := by
  intro g r A n k u v hu hv hout hin hr
  let δ : ℝ := min ((1/8-r)/4) (1/64)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδgap : δ ≤ (1/8-r)/4 := min_le_left _ _
  have hδsmall : δ ≤ 1/64 := min_le_right _ _
  let a : ℝ := 1/8+δ
  let b : ℝ := 1/4-δ
  have ha : (1:ℝ)/8 < a := by dsimp [a]; linarith
  have hb : b < (1:ℝ)/4 := by dsimp [b]; linarith
  have hb0 : 0 ≤ b := by dsimp [b]; linarith
  have hsep : r < b-a := by dsimp [b, a]; linarith
  have hu' : u ∈ formDomain g r n (ACAL28.closedCentral g A b)ᶜ false :=
    outside_restriction g r n A hb0 hb
      (bosonicDomain_subset_labelled g r n univ hu) hout
  have hv' : v ∈ formDomain g r k (centralRegion g A a) false := by
    apply inside_restriction g r k A (by norm_num : (0:ℝ) ≤ 1/8) ha
      (bosonicDomain_subset_labelled g r k univ hv)
    filter_upwards [hin] with X hX hne i
    exact ACAL28.centralRegion_subset_closedCentral g A (1/8) (hX hne i)
  apply tensorJet_domain (u := u) (v := v) ?_ hu' hv'
  intro x hx y hy
  have hx' : x ∉ centralRegion g A b := fun h =>
    hx (ACAL28.centralRegion_subset_closedCentral g A b h)
  have he := THW079.centralRegion_separation g A a b y x hy hx'
  rw [THW079.distance_comm g y x] at he
  exact hsep.trans he

end SFLean.Full.W.RESID207
