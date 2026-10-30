module

public import SFLean.Full.Normal.Vocabulary
public import SFLean.Imports.Normal.Bundle
public import SFLean.Statements.Normal.FixesV2
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

/-! A concrete L4 model. Only cycle extraction is supplied by the CYC package. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Normal
open SFLean.Full.Defs.Paths

abbrev Loop (L : Length) := C(Time, Torus L)
abbrev CycleMap := ∀ (N : ℕ) (L : Length), Sample N L → Multiset (Σ _m : ℕ, Loop L)
abbrev CommonSample := Σ p : ℕ × Length, Sample p.1 p.2

def embed (N : ℕ) (L : Length) (s : Sample N L) : CommonSample := ⟨(N, L), s⟩
def defaultSample (N : ℕ) (L : Length) : Sample N L :=
  (⟨id, Function.bijective_id⟩, 0)
def decode (N : ℕ) (L : Length) (s : CommonSample) : Sample N L := by
  classical
  exact if h : s.1 = (N, L) then
    cast (congrArg (fun p : ℕ × Length => Sample p.1 p.2) h) s.2 else defaultSample N L

def lengthOfReal (L : ℝ) : Length :=
  if h : 0 < L then ⟨L, h⟩ else ⟨1, zero_lt_one⟩
def durationOfReal (β : ℝ) : Duration :=
  if h : 0 < β then ⟨β, h⟩ else ⟨1, zero_lt_one⟩

def integerPart (v : R3) : Fin 3 → ℤ := fun c => ⌊v c⌋
def integerWinding (N : ℕ) (L : Length) (s : Sample N L) : Fin 3 → ℤ :=
  integerPart (winding N L s)
def integerLoopWinding (L : Length) (γ : Loop L) : Fin 3 → ℤ :=
  integerPart (L.val⁻¹ • displacement L γ)

def loopBridge (L : Length) (β : Duration) : Measure (Loop L) :=
  (startLaw 1 L).bind (fun X =>
    (torusBridge 1 L β X X).map (fun x => particlePath 1 L x 0))

def response (N : ℕ) (L a T : ℝ) : ℝ :=
  if hN : 0 < N then
    Operators.superfluidFraction N hN (lengthOfReal L) a (durationOfReal T) else 0

def gas (C : CycleMap) : SFLean.Normal.TorusGas where
  Ω := CommonSample
  adm := fun N L a => (allowed N (lengthOfReal L) a).Nonempty
  Z := fun N L a β => canonicalZ N (lengthOfReal L) a β
  μ := fun N L a β => (bose N (lengthOfReal L) a (durationOfReal β)).map
    (embed N (lengthOfReal L))
  W := fun N L _a _β s => integerWinding N (lengthOfReal L) (decode N (lengthOfReal L) s)
  fs := response
  Loop := fun _m L _β => Loop (lengthOfReal L)
  loopWind := fun _m L _β => integerLoopWinding (lengthOfReal L)
  bridge := fun m L β => if hm : 0 < m then
    loopBridge (lengthOfReal L)
      ⟨m * (durationOfReal β).val, mul_pos (by exact_mod_cast hm) (durationOfReal β).property⟩
    else 0
  cycles := fun N L _a _β s => C N (lengthOfReal L) (decode N (lengthOfReal L) s)

theorem decode_embed (N : ℕ) (L : Length) (s : Sample N L) :
    decode N L (embed N L s) = s := by
  unfold decode embed
  rw [dite_eq_left rfl]
  exact cast_eq _ s

theorem embed_measurable (N : ℕ) (L : Length) : Measurable (embed N L) := by
  intro A hA
  exact (MeasurableSpace.measurableSet_iInf.mp hA) (N, L)

theorem decode_measurable (N : ℕ) (L : Length) : Measurable (decode N L) := by
  classical
  intro A hA
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro p
  change MeasurableSet {s : Sample p.1 p.2 | decode N L ⟨p, s⟩ ∈ A}
  by_cases hp : p = (N, L)
  · subst p
    change MeasurableSet {s : Sample N L | decode N L (embed N L s) ∈ A}
    simpa only [decode_embed, Set.ofPred_mem_eq] using hA
  · simp only [decode, dite_eq_right hp]
    exact measurable_const hA

theorem lengthOfReal_coe (L : Length) : lengthOfReal L.val = L := by
  apply Subtype.ext
  simp [lengthOfReal, L.property]

theorem durationOfReal_coe (β : Duration) : durationOfReal β.val = β := by
  apply Subtype.ext
  simp [durationOfReal, β.property]

theorem domain_mono (C : CycleMap) : SFLean.Normal.DomainMonoStatement (gas C) := by
  intro N j L a hj hN
  obtain ⟨X, hX⟩ := hN
  refine ⟨fun i => X (Fin.castLE hj i), ?_⟩
  intro i k hik
  exact hX _ _ (fun h => hik (Fin.castLE_injective hj h))

theorem zero_domain (L : Length) (a : ℝ) : (allowed 0 L a).Nonempty := by
  refine ⟨fun i => Fin.elim0 i, ?_⟩
  intro i
  exact Fin.elim0 i

theorem canonicalZ_zero (L : Length) (a β : ℝ) : canonicalZ 0 L a β = 1 := by
  simp [canonicalZ, canonicalHeat]

end SFLean.Full.Normal
