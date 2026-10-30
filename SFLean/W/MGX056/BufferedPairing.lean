module

public import SFLean.Full.Magnetic.GraphNodes
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-! Buffer exhaustion gives eventual equality of each path integrand and convergence of pairings. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX056
open SFLean.Full.Magnetic SFLean.Full.Defs

theorem buffered_mono (p : Problem) : Monotone (buffered p) := by
  intro m n hmn X hX
  exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < m + 1)
    (by exact_mod_cast Nat.add_le_add_right hmn 1)) hX

theorem buffered_survival_mono (p : Problem) :
    Monotone (β := Set (Path p)) (fun n : ℕ => survival (bufferedProblem p n)) := by
  intro m n hmn x hx s
  exact buffered_mono p hmn (hx s)

theorem buffered_survival_subset (hbuffer : R06BufferedGeometryStatement)
    (p : Problem) (hp : Valid p) (n : ℕ) :
    survival (bufferedProblem p n) ⊆ survival p := by
  intro x hx s
  exact ((hbuffer p hp).1 n).2.1 (subset_closure (hx s))

theorem buffered_pairing_indicator (hbuffer : R06BufferedGeometryStatement)
    (p : Problem) (hp : Valid p) (n : ℕ) (t : ℝ) (f g : Hilbert p) :
    pathPairing (bufferedProblem p n) t f g =
      (survival (bufferedProblem p n)).indicator (pathPairing p t f g) := by
  classical
  funext x
  by_cases hx : x ∈ survival (bufferedProblem p n)
  · have hx' := buffered_survival_subset hbuffer p hp n hx
    simp only [Set.indicator_of_mem hx, pathPairing, multiplier,
      Set.indicator_of_mem hx']
    rfl
  · simp [pathPairing, multiplier, hx]

theorem buffered_pairing_eventually_eq (hbuffer : R06BufferedGeometryStatement)
    (p : Problem) (hp : Valid p) (t : ℝ) (f g : Hilbert p) (x : Path p) :
    ∀ᶠ n in atTop,
      pathPairing (bufferedProblem p n) t f g x = pathPairing p t f g x := by
  classical
  by_cases hx : x ∈ survival p
  · have hxU : x ∈ ⋃ n, survival (bufferedProblem p n) := by
      rw [(hbuffer p hp).2.2]
      exact hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hxU
    filter_upwards [eventually_ge_atTop n] with m hnm
    rw [buffered_pairing_indicator hbuffer p hp m]
    exact indicator_of_mem (buffered_survival_mono p hnm hn) _
  · exact Eventually.of_forall fun n => by
      have hxn : x ∉ survival (bufferedProblem p n) :=
        fun hn => hx (buffered_survival_subset hbuffer p hp n hn)
      simp [pathPairing, multiplier, hx, hxn]

theorem buffered_pairing_tendsto (h8 : N8ConstructionStatement)
    (hbuffer : R06BufferedGeometryStatement) (p : Problem) (hp : Valid p)
    (t : ℝ) (ht : 0 ≤ t) (f g : Hilbert p) :
    Tendsto (fun n => inner ℂ f (transition (bufferedProblem p n) t g))
      atTop (𝓝 (inner ℂ f (transition p t g))) := by
  have hint := (h8 p hp t ht).1 f g
  have hintn (n : ℕ) := (h8 (bufferedProblem p n)
    ((hbuffer p hp).1 n).2.2 t ht).1 f g
  have hlim : Tendsto (fun n => ∫ x, pathPairing (bufferedProblem p n) t f g x
      ∂freeLaw p t) atTop (𝓝 (∫ x, pathPairing p t f g x ∂freeLaw p t)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖pathPairing p t f g x‖)
    · intro n
      exact (hintn n).1.aestronglyMeasurable
    · exact hint.1.norm
    · intro n
      exact Eventually.of_forall fun x => by
        rw [buffered_pairing_indicator hbuffer p hp n]
        exact norm_indicator_le_norm_self (s := survival (bufferedProblem p n))
          (f := pathPairing p t f g) (a := x)
    · exact Eventually.of_forall fun x =>
        tendsto_const_nhds.congr' ((buffered_pairing_eventually_eq hbuffer p hp t f g x).mono
          fun _ hn => hn.symm)
  convert hlim using 1
  · exact funext fun n => (hintn n).2
  · rw [hint.2]

theorem buffered_shifted_pairing_tendsto (h8 : N8ConstructionStatement)
    (hbuffer : R06BufferedGeometryStatement) (p : Problem) (hp : Valid p)
    (t : ℝ) (ht : 0 ≤ t) (f g : Hilbert p) :
    Tendsto (fun n => inner ℂ f (shiftedTransition (bufferedProblem p n) t g))
      atTop (𝓝 (inner ℂ f (shiftedTransition p t g))) := by
  simp only [shiftedTransition, smul_apply, inner_smul_right]
  exact (buffered_pairing_tendsto h8 hbuffer p hp t ht f g).const_mul _

end SFLean.Full.W.MGX056
