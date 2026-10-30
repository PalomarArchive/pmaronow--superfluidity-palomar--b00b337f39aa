module

public import SFLean.Full.Defs.Paths.Gaussian
public import Mathlib.MeasureTheory.Measure.GiryMonad

@[expose] public section

/-! Definition 3.7 (`def:id-path-measure`), lift-sector construction.
The permutation factor is written before normalization, literally 1/N!.
-/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SFLean.Full.Defs.Paths

def sectorLaw (N : ℕ) (L : Length) (β : Duration) (π : Equiv.Perm (Fin N))
    (k : Sector N) : Measure (Sample N L) :=
  (startLaw N L).bind (fun X =>
    (euclideanBridge N β X (liftedEndpoint N L (fun i => X (π i)) k)).map
      (fun x => (⟨π, π.bijective⟩, projectedPath N L x)))
def rawBose (N : ℕ) (L : Length) (a : ℝ) (β : Duration) : Measure (Sample N L) :=
  (N.factorial : ℝ≥0∞)⁻¹ •
    (Measure.sum (fun π : Equiv.Perm (Fin N) =>
      Measure.sum (fun k : Sector N => sectorLaw N L β π k))).restrict
        {s | s.2 ∈ survives N L a}
def partition (N : ℕ) (L : Length) (a : ℝ) (β : Duration) : ℝ≥0∞ :=
  rawBose N L a β univ
def bose (N : ℕ) (L : Length) (a : ℝ) (β : Duration) : Measure (Sample N L) :=
  (partition N L a β)⁻¹ • rawBose N L a β

def containerSectorLaw (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) (β : Duration)
    (π : Equiv.Perm (Fin N)) : Measure (ContainerSample N) :=
  ((configurationLebesgue N).restrict (containerAllowed N L a Ω)).bind (fun X =>
    (euclideanBridge N β X (fun i => X (π i))).map (fun x => (⟨π, π.bijective⟩, x)))
def rawContainerBose (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) (β : Duration) :
    Measure (ContainerSample N) :=
  (N.factorial : ℝ≥0∞)⁻¹ •
    (Measure.sum (fun π : Equiv.Perm (Fin N) => containerSectorLaw N L a Ω β π)).restrict
      {s | s.2 ∈ containerSurvives N L a Ω}
def containerPartition (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) (β : Duration) : ℝ≥0∞ :=
  rawContainerBose N L a Ω β univ
def containerBose (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) (β : Duration) :
    Measure (ContainerSample N) :=
  (containerPartition N L a Ω β)⁻¹ • rawContainerBose N L a Ω β

/-- Canonical representatives are used only to evaluate the lifted bridge sum. -/
def representative (N : ℕ) (L : Length) (X : Configuration N L) : Start N :=
  fun i => WithLp.toLp 2 (fun c => (QuotientAddGroup.equivIcoMod L.property 0 (X i c)).val)
def killedKernel (N : ℕ) (L : Length) (a : ℝ) (β : Duration)
    (X Y : Configuration N L) : ℝ≥0∞ :=
  torusBridge N L β (representative N L X) (representative N L Y) (survives N L a)
def symmetrizedKernel (N : ℕ) (L : Length) (a : ℝ) (β : Duration)
    (X Y : Configuration N L) : ℝ≥0∞ :=
  (N.factorial : ℝ≥0∞)⁻¹ *
    ∑ π : Equiv.Perm (Fin N), killedKernel N L a β X (fun i => Y (π i))
def overlap (N : ℕ) (L : Length) (a : ℝ) (β : Duration) (v : R3) : ℝ≥0∞ :=
  ∫⁻ X in allowed N L a, symmetrizedKernel N L a β X (translate N L (-v) X)
    ∂torusLebesgue N L

end SFLean.Full.Defs.Paths
