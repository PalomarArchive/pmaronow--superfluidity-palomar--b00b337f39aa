module

public import SFLean.Full.Cycles.Measurability

@[expose] public section

/-! Two levels of the cycle-deletion factorization: labels, products, gluing. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Cycles
open SFLean.Full.Defs.Paths

abbrev SplitLabels (N m r : ℕ) := Fin N ≃ (Fin m ⊕ Fin r)

def splitStart {N m r : ℕ} (e : SplitLabels N m r) (X : Start N) : Start m × Start r :=
  (fun i => X (e.symm (.inl i)), fun j => X (e.symm (.inr j)))
def splitEuclideanPath {N m r : ℕ} (e : SplitLabels N m r) (x : ContainerPath N) :
    ContainerPath m × ContainerPath r :=
  (⟨fun u i => x u (e.symm (.inl i)), by fun_prop⟩,
   ⟨fun u j => x u (e.symm (.inr j)), by fun_prop⟩)
def splitTorusPath {N m r : ℕ} (L : Length) (e : SplitLabels N m r)
    (x : ConfigurationPath N L) : ConfigurationPath m L × ConfigurationPath r L :=
  (⟨fun u i => x u (e.symm (.inl i)), by fun_prop⟩,
   ⟨fun u j => x u (e.symm (.inr j)), by fun_prop⟩)

def StartProductSplitStatement : Prop :=
  ∀ (N m r : ℕ) (e : SplitLabels N m r) (L : Length),
    (startLaw N L).map (splitStart e) = (startLaw m L).prod (startLaw r L)

def EuclideanProductSplitStatement : Prop :=
  ∀ (N m r : ℕ) (e : SplitLabels N m r) (β : Duration) (X Y : Start N),
    (euclideanBridge N β X Y).map (splitEuclideanPath e) =
      (euclideanBridge m β (splitStart e X).1 (splitStart e Y).1).prod
        (euclideanBridge r β (splitStart e X).2 (splitStart e Y).2)

def TorusPermutationProductStatement : Prop :=
  StartProductSplitStatement → EuclideanProductSplitStatement →
  EuclideanKernelMeasurableStatement →
  ∀ (N m r : ℕ) (e : SplitLabels N m r) (L : Length) (β : Duration)
    (π : Equiv.Perm (Fin N)) (ρ : Equiv.Perm (Fin m)) (σ : Equiv.Perm (Fin r)),
    (∀ i, e (π i) = Sum.map ρ σ (e i)) →
    (permutationPathLaw N L β π).map (splitTorusPath L e) =
      (permutationPathLaw m L β ρ).prod (permutationPathLaw r L β σ)

def CycleSplitLabelsStatement : Prop :=
  OrbitEnumerationStatement →
  ∀ (N : ℕ) (π : Equiv.Perm (Fin N)) (i : Fin N),
    ∃ e : SplitLabels N (cycleLength π i) (N - cycleLength π i),
      (∀ j, e.symm (.inl j) = cycleLabels π i j) ∧
      (∀ j, e.symm (.inr j) = (complementLabels π i j).val) ∧
      ∀ j, e (π j) = Sum.map (finRotate (cycleLength π i))
        (complementPermutation π i) (e j)

/-- Iterated one-particle bridge concatenation, with its root retained. -/
def CyclicBridgeConcatenationStatement : Prop :=
  EuclideanBridgeSplitStatement → BridgeRepresentativeStatement →
  EuclideanKernelMeasurableStatement → JoinContinuityStatement →
  ∀ (m : ℕ) (hm : 0 < m) (L : Length) (β : Duration),
    (permutationPathLaw m L β (finRotate m)).map (joinLoop m L) =
      loopBridge L (multipleDuration m hm β)

def CycleProductLawStatement : Prop :=
  OrbitEnumerationStatement → CycleSplitLabelsStatement →
  StartProductSplitStatement → EuclideanProductSplitStatement → TorusPermutationProductStatement →
  EuclideanKernelMeasurableStatement → EuclideanBridgeSplitStatement →
  BridgeRepresentativeStatement → JoinContinuityStatement → CyclicBridgeConcatenationStatement →
  ∀ (N : ℕ) (L : Length) (β : Duration) (π : Equiv.Perm (Fin N)) (i : Fin N),
    (permutationPathLaw N L β π).map (fun x => (cycleLoop L π i x, deletePath L π i x)) =
      (loopBridge L (multipleDuration (cycleLength π i) (cycle_length_pos π i) β)).prod
        (permutationPathLaw (N - cycleLength π i) L β (complementPermutation π i))

end SFLean.Full.Cycles
