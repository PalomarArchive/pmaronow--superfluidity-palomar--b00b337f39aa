module

public import SFLean.Full.Contrib.ACAL19.HeatCompression
public import SFLean.W.AFD12.PositiveClose

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.RESID
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib

theorem PositiveBoseFamilyTraceStatement_of_BosonicHeatCompressionStatement
    (h : ACAL19.BosonicHeatCompressionStatement) :
    AFD12.PositiveBoseFamilyTraceStatement := by
  classical
  intro g hg r j hj O hO hvol T hT hfinite hsum s v hv ho
  let I : Set ℕ := {k | k ∈ s}
  let w : I → Jet g j := fun k => v k.val
  have hw : Orthonormal ℂ (fun k : I => (w k).1) := by
    rw [orthonormal_iff_ite]
    intro k l
    split_ifs with hkl
    · subst l
      rw [inner_self_eq_norm_sq_to_K]
      simp [w, (hv k.val k.property).2]
    · exact ho k.val k.property l.val l.property (fun he => hkl (Subtype.ext he))
  have hb := h (1/3) (by norm_num) g hg r j hj O hO hvol T hT hfinite hsum
    I w (fun k => (hv k.val k.property).1) hw Finset.univ
  have he : (∑ k : I, Real.exp (-(1/3 : ℝ) * kinetic (w k) / T)) =
      ∑ k ∈ s, Real.exp (-((1/3 : ℝ)/T) * kinetic (v k)) := by
    change (∑ k : {k // k ∈ s},
      Real.exp (-(1/3 : ℝ) * kinetic (v k.val) / T)) = _
    exact Finset.sum_bij (fun k _ => k.val) (fun k _ => k.property)
      (fun a _ b _ h => Subtype.ext h)
      (fun k hk => ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩)
      (fun k _ => by congr 1; ring)
  simpa only [he] using hb

theorem BoseFamilyTraceStatement_of_BosonicHeatCompressionStatement
    (h : ACAL19.BosonicHeatCompressionStatement) : AFD12.BoseFamilyTraceStatement :=
  AFD12.BoseFamilyTraceStatement_of_positive
    (PositiveBoseFamilyTraceStatement_of_BosonicHeatCompressionStatement h)

end SFLean.Full.W.RESID
