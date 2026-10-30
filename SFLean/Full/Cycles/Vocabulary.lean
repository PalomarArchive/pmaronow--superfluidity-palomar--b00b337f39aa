module

public import SFLean.Full.Defs.Paths.Observables
public import Mathlib.GroupTheory.Perm.Cycle.Factors
public import Mathlib.Data.Finset.Sort
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-! Canonical cycles on the frozen, rescaled path carrier, P:1732–1758.
Fixed points are one-particle cycles. Every cycle starts at its least label.
-/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Cycles
open SFLean.Full.Defs.Paths

abbrev Z3 := Fin 3 → ℤ
abbrev Loop (L : Length) := C(Time, Torus L)

def permutation {N : ℕ} (p : PermCode N) : Equiv.Perm (Fin N) :=
  Equiv.ofBijective p.val p.property

def orbit {N : ℕ} (π : Equiv.Perm (Fin N)) (i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (π.SameCycle i)

def cycleLength {N : ℕ} (π : Equiv.Perm (Fin N)) (i : Fin N) : ℕ :=
  (orbit π i).card

def roots {N : ℕ} (π : Equiv.Perm (Fin N)) : Finset (Fin N) :=
  Finset.univ.filter (fun i => ∀ j ∈ orbit π i, i ≤ j)

def cycleLabels {N : ℕ} (π : Equiv.Perm (Fin N)) (i : Fin N) :
    Fin (cycleLength π i) → Fin N := fun j => (π ^ j.val) i

def complementLabels {N : ℕ} (π : Equiv.Perm (Fin N)) (i : Fin N) :
    Fin (N - cycleLength π i) ≃ ↥(orbit π i)ᶜ :=
  ((orbit π i)ᶜ.orderIsoOfFin (by rw [Finset.card_compl]; simp [cycleLength])).toEquiv

def complementPermutation {N : ℕ} (π : Equiv.Perm (Fin N)) (i : Fin N) :
    Equiv.Perm (Fin (N - cycleLength π i)) :=
  let e := complementLabels π i
  let q : Equiv.Perm ↥(orbit π i)ᶜ := π.subtypePerm (by
    intro j
    simp only [Finset.mem_compl, orbit, Finset.mem_filter, Finset.mem_univ, true_and]
    exact not_congr Equiv.Perm.sameCycle_apply_right)
  e.trans (q.trans e.symm)

def cyclicEndpoints (m : ℕ) (L : Length) (x : ConfigurationPath m L) : Prop :=
  ∀ i, x oneTime i = x zeroTime (finRotate m i)

def segmentIndex (m : ℕ) (u : Time) : ℕ := min (m - 1) ⌊(m : ℝ) * u.val⌋₊

def segmentTime (m : ℕ) (u : Time) : Time :=
  ⟨max 0 (min 1 ((m : ℝ) * u.val - segmentIndex m u)),
    le_max_left _ _, (max_le_iff.mpr ⟨zero_le_one, min_le_left _ _⟩)⟩

def joinEval (m : ℕ) (L : Length) (x : ConfigurationPath m L) (u : Time) : Torus L :=
  if hm : 0 < m then x (segmentTime m u)
    ⟨segmentIndex m u, lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hm (by decide))⟩
  else 0

/-- Off the cyclic endpoint set the same fixed zero loop is always used. -/
def joinLoop (m : ℕ) (L : Length) (x : ConfigurationPath m L) : Loop L := by
  classical
  exact if cyclicEndpoints m L x then
    Classical.epsilon (fun γ : Loop L => ∀ u, γ u = joinEval m L x u)
  else 0

def cyclePath {N : ℕ} (L : Length) (π : Equiv.Perm (Fin N)) (i : Fin N)
    (x : ConfigurationPath N L) : ConfigurationPath (cycleLength π i) L :=
  ⟨fun u j => x u (cycleLabels π i j), by fun_prop⟩

def deletePath {N : ℕ} (L : Length) (π : Equiv.Perm (Fin N)) (i : Fin N)
    (x : ConfigurationPath N L) : ConfigurationPath (N - cycleLength π i) L :=
  ⟨fun u j => x u (complementLabels π i j).val, by fun_prop⟩

def cycleLoop {N : ℕ} (L : Length) (π : Equiv.Perm (Fin N)) (i : Fin N)
    (x : ConfigurationPath N L) : Loop L := joinLoop _ L (cyclePath L π i x)

def cycles (N : ℕ) (L : Length) (s : Sample N L) : Multiset (Σ _m : ℕ, Loop L) :=
  (roots (permutation s.1)).val.map
    (fun i => ⟨cycleLength (permutation s.1) i, cycleLoop L (permutation s.1) i s.2⟩)

def cycleSum (N : ℕ) (L : Length) (F : ∀ m : ℕ, Loop L → ℝ≥0∞)
    (s : Sample N L) : ℝ≥0∞ := ((cycles N L s).map (fun c => F c.1 c.2)).sum

def loopWinding (L : Length) (γ : Loop L) : R3 := L.val⁻¹ • displacement L γ
def integerPart (v : R3) : Z3 := fun c => ⌊v c⌋
def integerLoopWinding (L : Length) (γ : Loop L) : Z3 := integerPart (loopWinding L γ)
def integerWinding (N : ℕ) (L : Length) (s : Sample N L) : Z3 :=
  integerPart (winding N L s)
def windingCount (N : ℕ) (L : Length) (s : Sample N L) : ℕ :=
  ((cycles N L s).filter (fun c => integerLoopWinding L c.2 ≠ 0)).card

def multipleDuration (m : ℕ) (hm : 0 < m) (β : Duration) : Duration :=
  ⟨m * β.val, mul_pos (by exact_mod_cast hm) β.property⟩

def loopBridge (L : Length) (t : Duration) : Measure (Loop L) :=
  (startLaw 1 L).bind (fun X =>
    (torusBridge 1 L t X X).map (fun x => particlePath 1 L x 0))

def loopSector (L : Length) (t : Duration) (k : Z3) : Measure (Loop L) :=
  (startLaw 1 L).bind (fun X =>
    (euclideanBridge 1 t X (liftedEndpoint 1 L X (fun _ => k))).map
      (fun x => particlePath 1 L (projectedPath 1 L x) 0))

def permutationLaw (N : ℕ) (L : Length) (β : Duration)
    (π : Equiv.Perm (Fin N)) : Measure (Sample N L) :=
  Measure.sum (fun k : Sector N => sectorLaw N L β π k)
def permutationPathLaw (N : ℕ) (L : Length) (β : Duration)
    (π : Equiv.Perm (Fin N)) : Measure (ConfigurationPath N L) :=
  (permutationLaw N L β π).map Prod.snd
def survivingPermutationLaw (N : ℕ) (L : Length) (a : ℝ) (β : Duration)
    (π : Equiv.Perm (Fin N)) : Measure (ConfigurationPath N L) :=
  (permutationPathLaw N L β π).restrict (survives N L a)

def markedIntegral (N : ℕ) (L : Length) (a : ℝ) (β : Duration)
    (π : Equiv.Perm (Fin N)) (i : Fin N) (F : Loop L → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x, F (cycleLoop L π i x) ∂survivingPermutationLaw N L a β π

def MarkedCycle (N m : ℕ) :=
  {p : Equiv.Perm (Fin N) × Fin N // p.2 ∈ roots p.1 ∧ cycleLength p.1 p.2 = m}
def CycleData (N m : ℕ) :=
  {S : Finset (Fin N) // S.card = m} ×
    (Equiv.Perm (Fin (m - 1)) × Equiv.Perm (Fin (N - m)))
def remainderPermutation {N m : ℕ} (p : MarkedCycle N m) :
    Equiv.Perm (Fin (N - m)) := p.property.2 ▸ complementPermutation p.val.1 p.val.2

def Std (N : ℕ) (L : Length) (a : ℝ) : Prop :=
  1 ≤ N ∧ 0 < a ∧ (allowed N L a).Nonempty

end SFLean.Full.Cycles
