module

public import SFLean.W.PATH030.StartLaw
public import SFLean.W.PATH030.TorusBridge

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.PATH030
open SFLean.Full.Defs.Paths SFLean.Full.Winding

theorem permutationKernel_signed (hb : SignedBridgeStatement)
    (hr : BridgeRepresentativeStatement) (N : ℕ) (L : Length) (β : Duration)
    (S : SignedPermutation) (π : Equiv.Perm (Fin N)) (X : Start N) :
    (permutationKernel N L β π X).map (signedSample N L S) =
      permutationKernel N L β π (reflectedStart N L S X) := by
  have hp : Measurable
      (fun x : ConfigurationPath N L => (⟨π, π.bijective⟩, x) : ConfigurationPath N L → Sample N L) :=
    measurable_const.prodMk measurable_id
  have he : torusBridge N L β (fun i => signedAction S (X i))
      (fun i => signedAction S (X (π i))) =
      torusBridge N L β (reflectedStart N L S X) (fun i => reflectedStart N L S X (π i)) :=
    hr N L β (fun i => signedAction S (X i)) (fun i => signedAction S (X (π i)))
      (reflectedStart N L S X) (fun i => reflectedStart N L S X (π i))
      (project_reflectedStart N L S X).symm
      (project_reflectedStart N L S (fun i => X (π i))).symm
  unfold permutationKernel
  rw [← he, ← signed_torusBridge hb N L β S X (fun i => X (π i)),
    Measure.map_map (measurable_signedSample N L S) hp,
    Measure.map_map hp (continuous_signedPath N L S).measurable]
  rfl

theorem sector_sum_signed (hb : SignedBridgeStatement) (hr : BridgeRepresentativeStatement)
    (N : ℕ) (L : Length) (β : Duration) (S : SignedPermutation) (π : Equiv.Perm (Fin N)) :
    (Measure.sum (fun k : Sector N => sectorLaw N L β π k)).map (signedSample N L S) =
      Measure.sum (fun k : Sector N => sectorLaw N L β π k) := by
  rw [sector_sum_bind]
  rw [map_bind_eq _ _ (measurable_permutationKernel N L β π) _ (measurable_signedSample N L S)]
  simp_rw [permutationKernel_signed hb hr N L β S π]
  rw [← bind_map_eq _ _ (reflectedStart_preserving N L S).measurable _
    (measurable_permutationKernel N L β π), (reflectedStart_preserving N L S).map_eq]

theorem SignedRawLawStatement_holds : SFLean.Full.Winding.SignedRawLawStatement := by
  intro hb hr hd N L a β S
  have hm := measurable_signedSample N L S
  let μ := Measure.sum (fun π : Equiv.Perm (Fin N) =>
    Measure.sum (fun k : Sector N => sectorLaw N L β π k))
  have hμ : μ.map (signedSample N L S) = μ := by
    dsimp only [μ]
    rw [Measure.map_sum hm.aemeasurable]
    congr 1
    funext π
    exact sector_sum_signed hb hr N L β S π
  have hset : MeasurableSet {s : Sample N L | s.2 ∈ survives N L a} :=
    (hd.1 N L a).2.measurableSet.preimage measurable_snd
  have hpre : (signedSample N L S) ⁻¹' {s : Sample N L | s.2 ∈ survives N L a} =
      {s : Sample N L | s.2 ∈ survives N L a} := by
    ext s
    exact signed_survives N L a S s.2
  have hrest : (μ.restrict {s : Sample N L | s.2 ∈ survives N L a}).map (signedSample N L S) =
      μ.restrict {s : Sample N L | s.2 ∈ survives N L a} := by
    calc
      (μ.restrict {s : Sample N L | s.2 ∈ survives N L a}).map (signedSample N L S) =
          (μ.restrict ((signedSample N L S) ⁻¹'
            {s : Sample N L | s.2 ∈ survives N L a})).map (signedSample N L S) := by rw [hpre]
      _ = (μ.map (signedSample N L S)).restrict {s : Sample N L | s.2 ∈ survives N L a} :=
        (Measure.restrict_map hm hset).symm
      _ = _ := by rw [hμ]
  change (((N.factorial : ℝ≥0∞)⁻¹ • μ.restrict
    {s : Sample N L | s.2 ∈ survives N L a}).map (signedSample N L S)) = _
  rw [Measure.map_smul _ hm.aemeasurable, hrest]
  rfl

end SFLean.Full.W.PATH030
