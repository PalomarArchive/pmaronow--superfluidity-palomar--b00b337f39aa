module

public import SFLean.W.CC01.Cyc.Chains
public import SFLean.W.CC01.Cyc.Slices

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.CC01.Cyc
open SFLean.Full.Defs.Paths SFLean.Full.Cycles
open SFLean.Full.W.CYW010

attribute [local irreducible] torusBridge permutationPathLaw loopBridge

theorem chainLaw_zero (hK : EuclideanKernelMeasurableStatement)
    (L : Length) (β : Duration) (x z : R3) :
    chainLaw 0 L β x z = (scalarBridge L β x z).map (sliceBridge 0 L) := by
  rw [chainLaw, startLaw_zero,
    Measure.dirac_bind (measurable_chainKernel_fixed hK 0 L β x z)]
  rw [scalarBridge, Measure.map_map (continuous_sliceBridge 0 L).measurable
    (SFLean.Full.W.CYW011.continuous_particlePath 1 L 0).measurable]
  have he : sliceBridge 0 L ∘ (fun p => particlePath 1 L p 0) = id :=
    funext (sliceBridge_one L)
  rw [he, Measure.map_id]
  unfold chainKernel
  congr 1 <;> funext i <;> have hi : i = 0 := Fin.eq_zero i <;> subst i <;> rfl

theorem chainLaw_eq_slices (hK : EuclideanKernelMeasurableStatement)
    (n : ℕ) (L : Length) (β : Duration) (x z : R3) :
    chainLaw n L β x z =
      (scalarBridge L (multipleDuration (n + 1) (Nat.succ_pos n) β) x z).map (sliceBridge n L) := by
  induction n generalizing x z with
  | zero =>
    have ht : multipleDuration (0 + 1) (Nat.succ_pos 0) β = β := by
      apply Subtype.ext
      simp [multipleDuration]
    rw [ht]
    exact chainLaw_zero hK L β x z
  | succ n ih =>
    let t := multipleDuration (n + 1) (Nat.succ_pos n) β
    have hp := measurable_scalar_product hK L β t x z
    have hs := (continuous_stepSlice n L).measurable
    calc
      _ = (spatialLaw L).bind (fun y =>
        ((scalarBridge L β x y).prod (chainLaw n L β y z)).map prependPath) :=
          chainLaw_succ hK n L β x z
      _ = (spatialLaw L).bind (fun y =>
        ((scalarBridge L β x y).prod (scalarBridge L t y z)).map (stepSlice n L)) := by
          congr 1
          funext y
          rw [ih]
          letI := scalarBridge_finite L β x y
          letI := scalarBridge_finite L t y z
          rw [← Measure.map_id (μ := scalarBridge L β x y), Measure.map_prod_map (scalarBridge L β x y) (scalarBridge L t y z)
            measurable_id (continuous_sliceBridge n L).measurable,
            Measure.map_map (continuous_prependPath (n + 1) L).measurable
              (measurable_id.prodMap (continuous_sliceBridge n L).measurable), Measure.map_id]
          rfl
      _ = ((spatialLaw L).bind (fun y =>
        (scalarBridge L β x y).prod (scalarBridge L t y z))).map (stepSlice n L) :=
          (SFLean.Full.W.CYW010.map_bind _ hp hs).symm
      _ = ((scalarBridge L (addDuration β t) x z).map
        (SFLean.Full.W.SLW040.splitPair β t)).map (stepSlice n L) := by
          rw [scalarBridge_split hK]
      _ = _ := by
          rw [Measure.map_map hs (SFLean.Full.W.SLW040.continuous_splitPair β t).measurable]
          have he : stepSlice n L ∘ SFLean.Full.W.SLW040.splitPair β t = sliceBridge (n + 1) L :=
            funext (fun γ => (sliceBridge_step n L β γ).symm)
          rw [he]
          exact congrArg (fun τ : Duration =>
            (scalarBridge L τ x z).map (sliceBridge (n + 1) L)) (duration_step n β)

theorem rotate_cons (n : ℕ) (x : R3) (X : Start n) :
    (fun i : Fin (n + 1) => (Fin.cons x X : Start (n + 1)) (finRotate (n + 1) i)) =
      (Fin.snoc X x : Start (n + 1)) :=
  (Fin.snoc_eq_cons_rotate X x).symm

theorem permutationPathLaw_chain (hK : EuclideanKernelMeasurableStatement)
    (n : ℕ) (L : Length) (β : Duration) :
    permutationPathLaw (n + 1) L β (finRotate (n + 1)) =
      (spatialLaw L).bind (fun x => chainLaw n L β x x) := by
  letI := start_finite n L
  have hm := SFLean.Full.W.CYW011.measurable_permutationBridge hK
    (n + 1) L β (finRotate (n + 1))
  have hc : Measurable (fun p : R3 × Start n => (Fin.cons p.1 p.2 : Start (n + 1))) := by fun_prop
  have hprod : Measurable (fun p : R3 × Start n =>
      torusBridge (n + 1) L β (Fin.cons p.1 p.2)
        (fun i => (Fin.cons p.1 p.2 : Start (n + 1)) (finRotate (n + 1) i))) := hm.comp hc
  letI := spatialLaw_finite L
  rw [SFLean.Full.W.CYW011.permutationPathLaw_eq_bind hK, startLaw_cons,
    bind_map _ hc hm, bind_prod _ _ _ hprod]
  congr 1
  funext x
  unfold chainLaw chainKernel
  congr 1
  funext X
  rw [rotate_cons]

theorem loopBridge_scalar (hK : EuclideanKernelMeasurableStatement)
    (L : Length) (β : Duration) :
    loopBridge L β = (spatialLaw L).bind (fun x => scalarBridge L β x x) := by
  have hm := SFLean.Full.W.CYW011.measurable_permutationBridge hK 1 L β (Equiv.refl _)
  have hp := (SFLean.Full.W.CYW011.continuous_particlePath 1 L 0).measurable
  have hmap : Measurable (fun X : Start 1 =>
      (torusBridge 1 L β X X).map (fun p => particlePath 1 L p 0)) :=
    (Measure.measurable_map _ hp).comp hm
  unfold loopBridge
  rw [startLaw_one_scalar, bind_map _ (by fun_prop) hmap]
  rfl

theorem permutationPathLaw_slices (hK : EuclideanKernelMeasurableStatement)
    (m : ℕ) (hm : 0 < m) (L : Length) (β : Duration) :
    permutationPathLaw m L β (finRotate m) =
      (loopBridge L (multipleDuration m hm β)).map
        (SFLean.Full.W.CYW011.sliceLoop m hm L) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  have hk : Measurable (fun x : R3 => scalarBridge L (multipleDuration (n + 1) hm β) x x) :=
    (measurable_scalarBridge hK L _).comp (measurable_id.prodMk measurable_id)
  rw [permutationPathLaw_chain hK, loopBridge_scalar hK]
  rw [SFLean.Full.W.CYW010.map_bind _ hk (SFLean.Full.W.CYW011.continuous_sliceLoop _ _ L).measurable]
  congr 1
  funext x
  exact chainLaw_eq_slices hK n L β x x

end SFLean.Full.W.CC01.Cyc

namespace SFLean.Full.W.CC01

theorem CyclicBridgeConcatenationStatement_holds :
    SFLean.Full.Cycles.CyclicBridgeConcatenationStatement := by
  intro _ _ hK hc m hm L β
  exact (SFLean.Full.W.CYW011.cyclicBridgeConcatenation_iff_sliceLaw hK hc m hm L β).2
    (Cyc.permutationPathLaw_slices hK m hm L β)

end SFLean.Full.W.CC01
