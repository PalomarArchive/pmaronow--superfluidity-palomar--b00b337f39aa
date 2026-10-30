module

public import SFLean.W.PATH030.MeasureTools

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.PATH030
open SFLean.Full.Defs.Paths SFLean.Full.Winding

theorem signed_torusBridge (hb : SignedBridgeStatement)
    (N : ℕ) (L : Length) (β : Duration) (S : SignedPermutation) (X Y : Start N) :
    (torusBridge N L β X Y).map (signedPath N L S) =
      torusBridge N L β (fun i => signedAction S (X i)) (fun i => signedAction S (Y i)) := by
  have hp := (continuous_projectedPath N L).measurable
  have hs := (continuous_signedPath N L S).measurable
  have he := (continuous_signedEuclideanPath N S).measurable
  unfold torusBridge
  rw [Measure.map_sum hs.aemeasurable]
  calc
    Measure.sum (fun k : Sector N =>
      ((euclideanBridge N β X (liftedEndpoint N L Y k)).map (projectedPath N L)).map
        (signedPath N L S)) =
      Measure.sum (fun k : Sector N =>
        (euclideanBridge N β (fun i => signedAction S (X i))
          (liftedEndpoint N L (fun i => signedAction S (Y i)) (signedSector N S k))).map
            (projectedPath N L)) := by
        congr 1
        funext k
        calc
          ((euclideanBridge N β X (liftedEndpoint N L Y k)).map (projectedPath N L)).map
              (signedPath N L S) =
            ((euclideanBridge N β X (liftedEndpoint N L Y k)).map
              (signedEuclideanPath N S)).map (projectedPath N L) := by
                rw [Measure.map_map hs hp, Measure.map_map hp he]
                congr 1
                funext x
                exact (projected_signedPath N L S x).symm
          _ = _ := by rw [hb N β S, signed_liftedEndpoint]
    _ = _ := Measure.sum_comp_equiv (signedSector N S)
      (fun k : Sector N => (euclideanBridge N β (fun i => signedAction S (X i))
        (liftedEndpoint N L (fun i => signedAction S (Y i)) k)).map (projectedPath N L))

def permutationKernel (N : ℕ) (L : Length) (β : Duration) (π : Equiv.Perm (Fin N))
    (X : Start N) : Measure (Sample N L) :=
  (torusBridge N L β X (fun i => X (π i))).map (fun x => (⟨π, π.bijective⟩, x))

theorem measurable_permutationKernel (N : ℕ) (L : Length) (β : Duration)
    (π : Equiv.Perm (Fin N)) : Measurable (permutationKernel N L β π) := by
  have hj : Measurable (fun X : Start N => (X, fun i => X (π i))) := by fun_prop
  have hK : Measurable (fun X : Start N => torusBridge N L β X (fun i => X (π i))) :=
    (measurable_torusBridge N L β).comp
      (f := fun X : Start N => (X, fun i => X (π i))) hj
  exact (Measure.measurable_map
    (fun x : ConfigurationPath N L => (⟨π, π.bijective⟩, x) : ConfigurationPath N L → Sample N L)
    (measurable_const.prodMk measurable_id)).comp
      (f := fun X : Start N => torusBridge N L β X (fun i => X (π i))) hK

theorem sector_sum_bind (N : ℕ) (L : Length) (β : Duration) (π : Equiv.Perm (Fin N)) :
    Measure.sum (fun k : Sector N => sectorLaw N L β π k) =
      (startLaw N L).bind (permutationKernel N L β π) := by
  have hp : Measurable
      (fun x : ConfigurationPath N L => (⟨π, π.bijective⟩, x) : ConfigurationPath N L → Sample N L) :=
    measurable_const.prodMk measurable_id
  unfold sectorLaw
  rw [← bind_sum_right _ _ (measurable_sectorKernel N L β π)]
  congr 1
  funext X
  unfold permutationKernel torusBridge
  rw [Measure.map_sum hp.aemeasurable]
  congr 1
  funext k
  rw [Measure.map_map hp (continuous_projectedPath N L).measurable]
  rfl

end SFLean.Full.W.PATH030
