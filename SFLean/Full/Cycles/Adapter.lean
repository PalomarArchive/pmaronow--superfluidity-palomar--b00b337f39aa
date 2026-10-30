module

public import SFLean.Full.Cycles.Measurability
public import SFLean.Imports.Normal.Ch04
public import SFLean.Statements.Normal.FixesV2

@[expose] public section

/-! A concrete adapter to L4's common sample carrier. The disjoint union has
the sigma measurable structure; no topological claim about that union is needed.
The response field is supplied separately because this package concerns cycles.
-/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Cycles
open SFLean.Full.Defs.Paths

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

def gas (response : ℕ → ℝ → ℝ → ℝ → ℝ) : SFLean.Normal.TorusGas where
  Ω := CommonSample
  adm := fun N L a => (allowed N (lengthOfReal L) a).Nonempty
  Z := fun N L a β => (partition N (lengthOfReal L) a (durationOfReal β)).toReal
  μ := fun N L a β => (bose N (lengthOfReal L) a (durationOfReal β)).map
    (embed N (lengthOfReal L))
  W := fun N L _a _β s => integerWinding N (lengthOfReal L) (decode N (lengthOfReal L) s)
  fs := response
  Loop := fun _m L _β => Loop (lengthOfReal L)
  loopWind := fun _m L _β => integerLoopWinding (lengthOfReal L)
  bridge := fun m L β => if hm : 0 < m then
    loopBridge (lengthOfReal L) (multipleDuration m hm (durationOfReal β)) else 0
  cycles := fun N L _a _β s => cycles N (lengthOfReal L) (decode N (lengthOfReal L) s)

theorem decode_embed (N : ℕ) (L : Length) (s : Sample N L) :
    decode N L (embed N L s) = s := by
  unfold decode embed
  rw [dif_pos rfl]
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
    simpa only [decode_embed, Set.setOf_mem_eq] using hA
  · simp only [decode, dif_neg hp]
    exact measurable_const hA

theorem lengthOfReal_pos (L : ℝ) (h : 0 < L) : (lengthOfReal L).val = L := by
  simp [lengthOfReal, h]
theorem durationOfReal_pos (β : ℝ) (h : 0 < β) : (durationOfReal β).val = β := by
  simp [durationOfReal, h]

theorem domain_mono (response : ℕ → ℝ → ℝ → ℝ → ℝ) :
    SFLean.Normal.DomainMonoStatement (gas response) := by
  intro N j L a hj hN
  obtain ⟨X, hX⟩ := hN
  refine ⟨fun i => X (Fin.castLE hj i), ?_⟩
  intro i k hik
  exact hX _ _ (fun h => hik (Fin.castLE_injective hj h))

theorem count_measurable_adapter (response : ℕ → ℝ → ℝ → ℝ → ℝ)
    (hc : CycleCountMeasurableStatement) : SFLean.Normal.CycleCountMeasurableStatement (gas response) := by
  intro N L a β _
  have hm := (hc N (lengthOfReal L)).comp (decode_measurable N (lengthOfReal L))
  exact ((measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp hm).aemeasurable

end SFLean.Full.Cycles
