module

public import SFLean.W.SLW042.Averaging

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW042
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

theorem rawSlab_composition_from_bridges {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [T2Space X] [BorelSpace X] [RegularSpace X] [SecondCountableTopology X]
    (G : Gas N X)
    (hm : ∀ s, Measurable (fun c : Config N X × Config N X => G.bridge s c.1 c.2))
    (hf : ∀ s Y Z, IsFiniteMeasure (G.bridge s Y Z))
    (he : ∀ s Y Z, ∀ᵐ x ∂G.bridge s Y Z, x zeroTime = Y ∧ x oneTime = Z)
    (hS : MeasurableSet G.survival) (hsurv : ∀ x, x ∈ G.survival ↔ ∀ u, x u ∈ G.configurations)
    (hD : ∀ (π : Equiv.Perm (Fin N)) (U : Config N X),
      (fun i => U (π i)) ∈ G.configurations ↔ U ∈ G.configurations)
    (hR : ∀ s Y Z (π : Equiv.Perm (Fin N)), (G.bridge s Y Z).map (relabelPath π) =
      G.bridge s (fun i => Y (π i)) (fun i => Z (π i)))
    (hP : ∀ π : Equiv.Perm (Fin N),
      MeasurePreserving (fun U : Config N X => fun i => U (π i)) (cutMeasure G) (cutMeasure G))
    (hfree : ∀ (s t : Duration) (Y Z : Config N X), Y ∈ G.configurations → Z ∈ G.configurations →
      ((G.spatial.bind (fun U => ((G.bridge s Y U).prod (G.bridge t U Z)).map
        (fun p => binaryCat G s t (identityCode N,p.1) (identityCode N,p.2)))).map Prod.snd) =
          G.bridge (addDuration s t) Y Z)
    (s t : Duration) (Y Z : Config N X) (hY : Y ∈ G.configurations) (hZ : Z ∈ G.configurations) :
    (cutMeasure G).bind (fun U =>
      ((rawSlab G s (Y,U)).prod (rawSlab G t (U,Z))).map
        (fun p => binaryCat G s t p.1 p.2)) = rawSlab G (addDuration s t) (Y,Z) := by
  have hI (π : Equiv.Perm (Fin N)) (x : SlabPath N X) :
      relabelPath π x ∈ G.survival ↔ x ∈ G.survival := by
    simp only [hsurv]
    change (∀ u, (fun i => x u (π i)) ∈ G.configurations) ↔ ∀ u, x u ∈ G.configurations
    simp only [hD]
  apply rawSlab_composition G hm hf hS hR hI hP hD
  · intro r q U V hU hV
    apply killedBridge_composition G hm hf hS
      (fun s Y Z => (he s Y Z).mono (fun _ hx => hx.2))
      (fun x hx => (hsurv x).1 hx oneTime)
    · exact (freeBinary_formula G hm hf r q U V).symm.trans (hfree r q U V hU hV)
    · exact killing_from_bridge_endpoints G hm hf he hsurv hD r q U V
  · exact hY
  · exact hZ

theorem TwoSlabLawStatement_holds : SFLean.Full.Slabs.TwoSlabLawStatement := by
  constructor
  · intro N L a h s t Y Z hY hZ
    exact rawSlab_composition_from_bridges (torusGas N L a)
      (bridgeFamilyMeasurable.1 N L a h) (physical_bridge_finite.1 N L a h)
      (physical_bridge_endpoints.1 N L a h)
      (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.1 N L a).2.measurableSet
      (fun _ => Iff.rfl) (allowed_relabel N L a)
      (physical_bridge_relabel.1 N L a h) (permutationLebesgue.1 N L a h)
      (freeBinaryBridge.1 N L a h) s t Y Z hY hZ
  · intro N L a Ω x₀ h s t Y Z hY hZ
    exact rawSlab_composition_from_bridges (containerGas N L a Ω x₀)
      (bridgeFamilyMeasurable.2 N L a Ω x₀ h) (physical_bridge_finite.2 N L a Ω x₀ h)
      (physical_bridge_endpoints.2 N L a Ω x₀ h)
      (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.2 N L a Ω h.2.2.1).2.measurableSet
      (fun _ => Iff.rfl) (containerAllowed_relabel N L a Ω)
      (physical_bridge_relabel.2 N L a Ω x₀ h) (permutationLebesgue.2 N L a Ω x₀ h)
      (freeBinaryBridge.2 N L a Ω x₀ h) s t Y Z hY hZ

end SFLean.Full.W.SLW042
