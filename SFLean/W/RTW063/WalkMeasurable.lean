module

public import SFLean.Full.Routes.DonorProofs
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators

namespace SFLean.Full.W.RTW063

open SFLean.Full.Routes

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_position (j : Fin 2) (s : ℕ) :
    Measurable (fun ω : Noise => position ω j s) := by
  unfold position
  exact Finset.measurable_sum _ fun i _ => noiseLaw_proved.2.2.2 j i

theorem measurable_ofInt (f : Ω → Fin 3 → ℤ)
    (hf : ∀ i, Measurable (fun ω => f ω i)) :
    Measurable (fun ω => ofInt (f ω)) :=
  (measurable_of_countable ofInt).comp (Measurable.of_eval hf)

theorem measurable_windingBase (K s : ℕ) :
    Measurable (fun ω : WindingSeed K => windingBase K ω s) := by
  unfold windingBase
  apply measurable_ofInt
  intro i
  fin_cases i
  · exact measurable_const
  · exact ((measurable_of_countable
      (fun r : Fin K × Fin K => (r.1.val : ℤ))).comp measurable_fst).add
      ((measurable_position 0 (min s (K-s))).comp measurable_snd).floor
  · exact ((measurable_of_countable
      (fun r : Fin K × Fin K => (r.2.val : ℤ))).comp measurable_fst).add
      ((measurable_position 1 (min s (K-s))).comp measurable_snd).floor

theorem measurable_areaRoot (H : ℕ) (x : Vertex) :
    Measurable (areaRoot H x) :=
  (measurable_of_countable (fun r : Fin 3 → Fin (H/2-(H+2)/3+1) =>
    ofInt fun i => intCoord x i + ((H+2)/3 : ℕ) + (r i).val)).comp measurable_fst

theorem measurable_perturb (n : ℕ) (j : Fin 2) (s : ℕ) :
    Measurable (fun ω : Noise => perturb n ω j s) := by
  exact ((measurable_position j (min s (n-s))).div_const 8).floor

theorem measurable_areaBase (H : ℕ) (b : Fin 4) (s : ℕ) :
    Measurable (fun ω : AreaSeed H => areaBase H ω b s) := by
  have hd : Measurable (fun ω : AreaSeed H => perturb (H/64) (ω.2 b) 0 s) :=
    (measurable_perturb (H/64) 0 s).comp ((measurable_pi_apply b).comp measurable_snd)
  have he : Measurable (fun ω : AreaSeed H => perturb (H/64) (ω.2 b) 1 s) :=
    (measurable_perturb (H/64) 1 s).comp ((measurable_pi_apply b).comp measurable_snd)
  unfold areaBase
  split_ifs <;> apply measurable_ofInt <;> intro i <;> fin_cases i
  all_goals first | exact measurable_const | exact he | exact hd.const_add _

theorem measurable_list_flatMap {α β : Type*} [Countable β]
    [MeasurableSpace (List β)] [MeasurableSingletonClass (List β)]
    (f : Ω → α → List β) (hf : ∀ a, Measurable (fun ω => f ω a)) (l : List α) :
    Measurable (fun ω => l.flatMap (f ω)) := by
  induction l with
  | nil => exact measurable_const
  | cons a l ih =>
    exact (measurable_of_countable (fun p : List β × List β => p.1 ++ p.2)).comp
      ((hf a).prodMk ih)

variable [MeasurableSpace (List Vertex)] [MeasurableSingletonClass (List Vertex)]

theorem measurable_segment (n : ℕ) (b : Ω → ℕ → Vertex)
    (hb : ∀ s, Measurable (fun ω => b ω s)) :
    Measurable (fun ω => segment n (b ω)) := by
  have harcs : ∀ s, Measurable (fun ω => (refine (b ω s) (b ω (s+1))).dropLast) := by
    intro s
    exact (measurable_of_countable (fun p : Vertex × Vertex =>
      (refine p.1 p.2).dropLast)).comp ((hb s).prodMk (hb (s+1)))
  exact (measurable_of_countable (fun p : List Vertex × Vertex => p.1 ++ [p.2])).comp
    ((measurable_list_flatMap _ harcs (List.range n)).prodMk (hb n))

theorem measurable_winding (K : ℕ) [MeasurableSpace (List (Cell K))] :
    Measurable (winding K) :=
  (measurable_of_countable (fun l : List Vertex => l.dropLast.map (project K))).comp
    (measurable_segment K (windingBase K) (measurable_windingBase K))

theorem measurable_areaSegment (H : ℕ) (x : Vertex) (b : Fin 4) :
    Measurable (fun ω : AreaSeed H => areaSegment H x ω b) :=
  (measurable_of_countable (fun p : Vertex × List Vertex => p.2.map (translate p.1))).comp
    ((measurable_areaRoot H x).prodMk
      (measurable_segment (H/64) (fun ω s => areaBase H ω b s)
        (measurable_areaBase H b)))

theorem measurable_polygon (H : ℕ) (x : Vertex) : Measurable (polygon H x) := by
  apply measurable_list_flatMap
  intro b
  exact (measurable_of_countable (List.dropLast : List Vertex → List Vertex)).comp
    (measurable_areaSegment H x b)

end SFLean.Full.W.RTW063
