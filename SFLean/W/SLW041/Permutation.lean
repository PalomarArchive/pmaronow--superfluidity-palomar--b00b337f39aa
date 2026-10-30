module

public import SFLean.Full.Slabs.Refinements
public import SFLean.W.PATH013.Domains
public import SFLean.W.PATH028.Haar

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace SFLean.Full.W.SLW041
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

theorem configuration_permutation_preserving {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (N : ℕ) (π : Equiv.Perm (Fin N)) :
    MeasurePreserving (fun Y : Fin N → X => fun i => Y (π i))
      (Measure.pi (fun _ => μ)) (Measure.pi (fun _ => μ)) := by
  convert measurePreserving_piCongrLeft (fun _ : Fin N => μ) π.symm using 1
  funext Y i
  simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]

theorem allowed_permutation_preimage (N : ℕ) (L : Length) (a : ℝ)
    (π : Equiv.Perm (Fin N)) :
    (fun Y : Configuration N L => fun i => Y (π i)) ⁻¹' allowed N L a =
      allowed N L a := by
  ext Y
  constructor
  · intro h i j hij
    simpa only [π.apply_symm_apply] using
      h (π.symm i) (π.symm j) (π.symm.injective.ne hij)
  · intro h i j hij
    exact h (π i) (π j) (π.injective.ne hij)

theorem containerAllowed_permutation_preimage (N : ℕ) (L : Length) (a : ℝ)
    (Ω : Set R3) (π : Equiv.Perm (Fin N)) :
    (fun Y : Start N => fun i => Y (π i)) ⁻¹' containerAllowed N L a Ω =
      containerAllowed N L a Ω := by
  ext Y
  constructor
  · rintro ⟨hΩ, hd⟩
    constructor
    · intro i
      simpa only [π.apply_symm_apply] using hΩ (π.symm i)
    · intro i j hij
      simpa only [π.apply_symm_apply] using
        hd (π.symm i) (π.symm j) (π.symm.injective.ne hij)
  · rintro ⟨hΩ, hd⟩
    exact ⟨fun i => hΩ (π i), fun i j hij => hd (π i) (π j) (π.injective.ne hij)⟩

theorem torus_permutation_preserving (N : ℕ) (L : Length) (a : ℝ)
    (π : Equiv.Perm (Fin N)) :
    MeasurePreserving (fun Y : Configuration N L => fun i => Y (π i))
      (cutMeasure (torusGas N L a)) (cutMeasure (torusGas N L a)) := by
  letI : Fact (0 < L.val) := ⟨L.property⟩
  have hp : MeasurePreserving (fun Y : Configuration N L => fun i => Y (π i))
      (torusLebesgue N L) (torusLebesgue N L) := by
    rw [SFLean.Full.W.PATH028.torusLebesgue_eq_pi]
    exact configuration_permutation_preserving _ N π
  have hr := hp.restrict_preimage
    (SFLean.Full.W.PATH013.isOpen_allowed N L a).measurableSet
  rw [allowed_permutation_preimage] at hr
  exact hr

theorem container_permutation_preserving (N : ℕ) (L : Length) (a : ℝ)
    (Ω : Set R3) (x₀ : R3) (hΩ : IsOpen Ω) (π : Equiv.Perm (Fin N)) :
    MeasurePreserving (fun Y : Start N => fun i => Y (π i))
      (cutMeasure (containerGas N L a Ω x₀))
      (cutMeasure (containerGas N L a Ω x₀)) := by
  letI : SigmaFinite euclideanLebesgue := by unfold euclideanLebesgue; infer_instance
  have hr := (configuration_permutation_preserving euclideanLebesgue N π).restrict_preimage
    (SFLean.Full.W.PATH013.isOpen_containerAllowed N L a Ω hΩ).measurableSet
  rw [containerAllowed_permutation_preimage] at hr
  exact hr

theorem PermutationLebesgueStatement_holds :
    SFLean.Full.Slabs.PermutationLebesgueStatement := by
  constructor
  · intro N L a _ π
    exact torus_permutation_preserving N L a π
  · intro N L a Ω x₀ hs π
    exact container_permutation_preserving N L a Ω x₀ hs.2.2.1 π

end SFLean.Full.W.SLW041
