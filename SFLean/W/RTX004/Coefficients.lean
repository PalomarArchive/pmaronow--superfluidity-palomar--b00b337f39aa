module

public import SFLean.W.RTW054.AreaAtoms
public import SFLean.W.RTW056.Measurability

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.RTX004

open SFLean.Full.Routes

def branchLevel (H : ℕ) (b : Fin 4) (s : ℕ) : ℤ :=
  if b = 0 then s else if b = 1 then (H/64 : ℕ) + (s : ℤ) else
    if b = 2 then 2*(H/64 : ℕ) - (s : ℤ) else (H/64 : ℕ) - (s : ℤ)

def branchOffset (H : ℕ) (b : Fin 4) (s : ℕ) : ℤ :=
  if b = 0 then -2*(s : ℤ) else if b = 1 then -2*(H/64 : ℕ) + 2*(s : ℤ) else
    if b = 2 then 2*(s : ℤ) else 2*(H/64 : ℕ) - 2*(s : ℤ)

def testCell (H : ℕ) (b : Fin 4) (s : ℕ) (r : Vertex) (w : Fin 2 → ℤ) : Vertex :=
  ofInt ![intCoord r 0 + branchLevel H b s,
    intCoord r 1 + branchOffset H b s + w 0, intCoord r 2 + w 1]

theorem sample_eq_testCell (H : ℕ) (x : Vertex) (v s : ℕ)
    (hv : v ≤ (H/64)/2) (hs : s ∈ ({v,H/64-v} : Finset ℕ))
    (b : Fin 4) (z : AreaSeed H × AreaSeed H) :
    translate (areaRoot H x z.1) (areaBase H z.1 b s) =
      testCell H b s (areaRoot H x z.1)
        (fun j => ⌊position (z.1.2 b) j v / 8⌋) := by
  have ht := SFLean.Full.W.RTW054.folded_time (H/64) v s hv hs
  apply congrArg Cell.mk
  funext i
  fin_cases b <;> fin_cases i <;>
    simp [areaBase, branchLevel, branchOffset, perturb, ht, intCoord, ofInt] <;>
      omega

theorem testCell_summation (H : ℕ) (b : Fin 4) (s : ℕ) (r : Vertex)
    (f : Vertex → ℝ) (C : ℝ)
    (hf : ∀ t : ℤ, Summable (fun w : Fin 2 → ℤ => f (ofInt ![t,w 0,w 1])) ∧
      (∑' w : Fin 2 → ℤ, f (ofInt ![t,w 0,w 1])) ≤ C) :
    Summable (fun w => f (testCell H b s r w)) ∧
      (∑' w, f (testCell H b s r w)) ≤ C := by
  let δ : Fin 2 → ℤ := ![intCoord r 1 + branchOffset H b s, intCoord r 2]
  let g : (Fin 2 → ℤ) → ℝ :=
    fun w => f (ofInt ![intCoord r 0 + branchLevel H b s,w 0,w 1])
  have he : (fun w => f (testCell H b s r w)) = fun w => g (δ+w) := by rfl
  rw [he]
  exact ⟨(Equiv.addLeft δ).summable_iff.mpr (hf _).1,
    ((Equiv.addLeft δ).tsum_eq g).le.trans (hf _).2⟩

theorem coefficient_measurable (H R Rc : ℕ) (x : Vertex) (u : ℕ)
    (b : Fin 4) (s : ℕ) (w : Fin 2 → ℤ) (f : List Vertex → Vertex → ℝ) :
    Measurable[(areaTests H R Rc x).past u]
      (fun z : AreaSeed H × AreaSeed H =>
        f (polygon H x z.2) (testCell H b s (areaRoot H x z.1) w)) := by
  have hr : Measurable[(areaTests H R Rc x).past u]
      (fun z : AreaSeed H × AreaSeed H => (z.1.1,z.2)) :=
    (comap_measurable _).mono le_sup_left le_rfl
  have hp : Measurable[(areaTests H R Rc x).past u, ⊤]
      (fun z : AreaSeed H × AreaSeed H => polygon H x z.2) :=
    (SFLean.Full.W.RTW056.measurable_polygon H x).comp hr.snd
  have hc : Measurable[(areaTests H R Rc x).past u]
      (fun z : AreaSeed H × AreaSeed H => testCell H b s (areaRoot H x z.1) w) :=
    (measurable_of_countable (fun r : Fin 3 → Fin (H/2 - (H+2)/3 + 1) =>
      testCell H b s (ofInt fun i => intCoord x i + ((H+2)/3 : ℕ) + (r i).val) w)).comp
        hr.fst
  exact (@measurable_of_countable (List Vertex × Vertex) ℝ
    (MeasurableSpace.prod ⊤ inferInstance) _ _ _ (fun p => f p.1 p.2)).comp
    (@Measurable.prodMk (AreaSeed H × AreaSeed H) _ (List Vertex) Vertex ⊤ _ _ _ hp hc)

theorem sample_test_measurable (H : ℕ) (x : Vertex) (b : Fin 4) (s : ℕ)
    (f : List Vertex → Vertex → ℝ) :
    Measurable (fun z : AreaSeed H × AreaSeed H =>
      f (polygon H x z.2) (translate (areaRoot H x z.1) (areaBase H z.1 b s))) := by
  have hp : Measurable[inferInstance, ⊤]
      (fun z : AreaSeed H × AreaSeed H => polygon H x z.2) :=
    (SFLean.Full.W.RTW056.measurable_polygon H x).comp measurable_snd
  have hc := (SFLean.Full.W.RTW056.measurable_area_sample H 0 1 x s b s
    (min_le_left _ _)).mono (SFLean.Full.W.RTW054.areaPast_le H 0 1 x s) le_rfl
  exact (@measurable_of_countable (List Vertex × Vertex) ℝ
    (MeasurableSpace.prod ⊤ inferInstance) _ _ _ (fun p => f p.1 p.2)).comp
    (@Measurable.prodMk (AreaSeed H × AreaSeed H) _ (List Vertex) Vertex ⊤ _ _ _ hp hc)

end SFLean.Full.W.RTX004
