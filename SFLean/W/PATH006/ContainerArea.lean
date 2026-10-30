module

public import SFLean.W.PATH006.ContainerBounds
public import SFLean.W.PATH006.AreaEvents

@[expose] public section

noncomputable section
open MeasureTheory
namespace SFLean.Full.W.PATH006
open SFLean.Full.Defs.Paths

theorem ContainerAreaStatement_holds : SFLean.Full.Defs.Paths.ContainerAreaStatement := by
  intro hB hM hI hD hV hE N L a Ω β o _hN _ha hΩ hbΩ _hne _hallowed hZ _hZtop
  refine ⟨measurable_area hB N o,
    container_area_memLp hB hM hI hD hV hE N L a Ω β o hΩ hbΩ hZ, ?_⟩
  filter_upwards [ae_container_good hB hM hI hD hV N L a Ω β o] with s hs
  exact area_origin N o s hs.1 hs.2

end SFLean.Full.W.PATH006
