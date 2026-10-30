module

public import SFLean.Full.Contrib.AFD.Dict
public import SFLean.Full.Contrib.AFD12.TraceNodes
public import SFLean.W.AFD12.GrandTrace
public import SFLean.W.AFD12.ScalarEntropy

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD12
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.AFD12

theorem state_family_heat_bound (h : BoseFamilyTraceStatement)
    {g : Geometry} (hg : geometryValid g) (r : ℝ) (j : ℕ) (O : Set Point)
    (hO : IsOpen O) (hvol : pointLaw g (physicalRegion g ∩ O) ≠ ⊤)
    (T : ℝ) (hT : 0 < T)
    (hfinite : ∀ m : ℕ, idealHeatSum g O (1/3) (T/(m+1 : ℝ)) ≠ ⊤)
    (hsum : Summable (idealGrandTerm g O (1/3) T))
    (σ : State g j) (hσ : stateValid r O σ)
    (s : Finset {k : ℕ // 0 < σ.weight k}) :
    (∑ k ∈ s, Real.exp (-((1/3 : ℝ)/T) * kinetic (σ.vector k.val))) ≤
      Real.exp ((j : ℝ) + ∑' m, idealGrandTerm g O (1/3) T m) := by
  classical
  let f : {k : ℕ // 0 < σ.weight k} ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  let S := s.map f
  have hm (k : ℕ) (hk : k ∈ S) : 0 < σ.weight k := by
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hk
    exact hi ▸ i.property
  have hh := h g hg r j O hO hvol T hT hfinite hsum S σ.vector
    (fun k hk => hσ.2.2.1 k (hm k hk))
    (fun k hk l hl hkl => hσ.2.2.2 k l (hm k hk) (hm l hl) hkl)
  simpa only [S, Finset.sum_map, f, Function.Embedding.coeFn_mk] using hh

/-- The state argument, including entropy finiteness, follows from a trace comparison. -/
theorem kineticEntropy_of_grand_trace {C : ℝ}
    (hgrand : IdealGrandTraceStatement (1/3) C)
    (hfamily : BoseFamilyTraceStatement) : KineticEntropyStatement (1/3) C := by
  intro ha g hg r j O σ hO hvol hσ hK T hT
  obtain ⟨hfinite, hsum, hgrandBound⟩ := hgrand ha g hg O hO hvol T hT
  obtain ⟨hS, hentropy⟩ := state_entropy_of_finite_heat hσ hK ((1/3 : ℝ)/T)
    ((j : ℝ) + ∑' m, idealGrandTerm g O (1/3) T m)
    (state_family_heat_bound hfamily hg r j O hO hvol T hT hfinite hsum σ hσ)
  refine ⟨hS, ?_⟩
  have hscaled := mul_le_mul_of_nonneg_left hentropy hT.le
  have hcancel : T * ((1/3 : ℝ)/T) = 1/3 := by field_simp
  rw [mul_add, mul_add, ← mul_assoc, hcancel] at hscaled
  have hgrandScaled := mul_le_mul_of_nonneg_left hgrandBound hT.le
  nlinarith

/-- The exact AFD leaf is reduced to the local heat and finite-family trace nodes. -/
theorem KineticEntropyStatement_of_residuals
    (hheat : LocalHeatStatement) (hfamily : BoseFamilyTraceStatement) :
    SFLean.Full.Contrib.AFD.KineticEntropyStatement := by
  obtain ⟨C, hC, hheat⟩ := hheat
  refine ⟨2*C, by positivity, ?_⟩
  exact kineticEntropy_of_grand_trace (idealGrandTrace_of_heat hC.le hheat) hfamily

end SFLean.Full.W.AFD12
