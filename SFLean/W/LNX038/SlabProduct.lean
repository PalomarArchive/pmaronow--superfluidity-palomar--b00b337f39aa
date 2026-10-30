module

public import SFLean.W.LNX038.BridgeProduct

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.LNX038

open SFLean.Full.NCRI SFLean.Full.NCRI.Local

def rowEquiv (p : Parameters) : ConfigurationPath p.N ≃ᵐ (Row p → Path) where
  toFun := rowPaths
  invFun := joinRows p
  left_inv x := by ext t i; rfl
  right_inv z := by funext i; rfl
  measurable_toFun := (continuous_rowPaths p.N).measurable
  measurable_invFun := (continuous_joinRows p).measurable

theorem product_bridge_join (p : Parameters) (δ : Duration) (X Y : Row p → R3) :
    (Measure.pi (fun i => bridgeMeasure δ (X i) (Y i))).map (joinRows p) =
      SFLean.Full.Defs.Paths.euclideanBridge p.N δ X Y := by
  rw [← euclideanBridge_rows p.N δ X Y,
    Measure.map_map (continuous_joinRows p).measurable (continuous_rowPaths p.N).measurable]
  have he : joinRows p ∘ rowPaths = id := by
    funext x
    ext t i
    rfl
  rw [he, Measure.map_id]

theorem product_bridge_restrict (p : Parameters) (δ : Duration) (X Y : Row p → R3)
    (A : Set (ConfigurationPath p.N)) :
    ((Measure.pi (fun i => bridgeMeasure δ (X i) (Y i))).restrict
      ((joinRows p) ⁻¹' A)).map (joinRows p) =
      (SFLean.Full.Defs.Paths.euclideanBridge p.N δ X Y).restrict A := by
  have he := (rowEquiv p).symm.restrict_map
    (Measure.pi (fun i => bridgeMeasure δ (X i) (Y i))) A
  exact he.symm.trans (congrArg (fun μ => μ.restrict A) (product_bridge_join p δ X Y))

theorem rawSlab_product (p : Parameters) :
    rawSlab p = Measure.sum (fun π : Equiv.Perm (Row p) =>
      ((SFLean.Full.Defs.Paths.configurationLebesgue p.N).prod
        (SFLean.Full.Defs.Paths.configurationLebesgue p.N)).bind (fun yz =>
        symmetricKernel p (rest p) yz.2 yz.1 •
        (((Measure.pi (fun i => bridgeMeasure (delta p) (yz.1 i) (yz.2 (π i)))).restrict
          {z | joinRows p z ∈ SFLean.Full.Defs.Paths.containerSurvives p.N (side p) (r p) p.Ω}).map
          (fun z => (yz,(⟨π,π.bijective⟩,joinRows p z)))))) := by
  unfold rawSlab
  congr 1
  funext π
  congr 1
  funext yz
  congr 1
  rw [← product_bridge_restrict p (delta p) yz.1 (fun i => yz.2 (π i))]
  rw [Measure.map_map]
  · rfl
  · exact measurable_const.prodMk (measurable_const.prodMk measurable_id)
  · exact (continuous_joinRows p).measurable

end SFLean.Full.W.LNX038
