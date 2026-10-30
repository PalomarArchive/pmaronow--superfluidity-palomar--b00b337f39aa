module

public import SFLean.Full.Area.SeriesNodes

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.W.ARW055
open SFLean.Full.Defs.Paths SFLean.Full.Area

def headExtension (m : ℕ) (z : Head m → ℝ) : Noise3 := by
  classical
  exact fun i j => if h : headIndex m j then z (i, ⟨j, h⟩) else 0

theorem continuous_headExtension (m : ℕ) : Continuous (headExtension m) := by
  classical
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  unfold headExtension
  split_ifs <;> fun_prop

theorem headExtension_base (m : ℕ) (ξ : Noise3) :
    coefficient (headExtension m (headCoordinates m ξ)) (.inl ()) =
      coefficient ξ (.inl ()) := by
  ext i
  simp [coefficient, headExtension, headCoordinates, headIndex]

theorem headExtension_level (m n : ℕ) (hn : n < m) (ξ : Noise3) (s : Time) :
    vectorLevel n (headExtension m (headCoordinates m ξ)) s = vectorLevel n ξ s := by
  ext i
  simp [vectorLevel, level, headExtension, headCoordinates, headIndex, hn]

def headValue (m : ℕ) (z : Head m → ℝ) (s : Time) : R3 :=
  s.val • coefficient (headExtension m z) (.inl ()) +
    ∑ n ∈ Finset.range m, vectorLevel n (headExtension m z) s

theorem continuous_headValue (m : ℕ) (s : Time) : Continuous (fun z => headValue m z s) := by
  have he := continuous_headExtension m
  unfold headValue coefficient vectorLevel level
  fun_prop

theorem headValue_coordinates (m : ℕ) (ξ : Noise3) (s : Time) :
    headValue m (headCoordinates m ξ) s =
      s.val • coefficient ξ (.inl ()) + ∑ n ∈ Finset.range m, vectorLevel n ξ s := by
  unfold headValue
  rw [headExtension_base]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  exact headExtension_level m n (Finset.mem_range.mp hn) ξ s

def headChord (m : ℕ) (z : Head m → ℝ) (k : Fin (2^m)) : R3 :=
  headValue m z (meshTime m (k.val+1)) - headValue m z (meshTime m k.val)

theorem continuous_headChord (m : ℕ) : Continuous (headChord m) := by
  apply continuous_pi
  intro k
  exact (continuous_headValue m _).sub (continuous_headValue m _)

theorem CoarseChordStatement_holds : CoarseChordStatement := by
  intro hgrid hseries m
  refine ⟨headChord m, (continuous_headChord m).measurable, ?_⟩
  filter_upwards [hgrid hseries] with ξ hξ
  funext k
  unfold chord headChord
  rw [hξ m ⟨k.val+1, by omega⟩, hξ m ⟨k.val, by omega⟩]
  rw [headValue_coordinates, headValue_coordinates]

end SFLean.Full.W.ARW055
