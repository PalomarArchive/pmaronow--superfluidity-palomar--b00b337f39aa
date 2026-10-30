module

public import SFLean.W.MGX085.Forms

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX085
open SFLean.Full.Magnetic

theorem weak_solution_stability (hint : N14IntegrabilityStatement)
    (hcoerc : N14CoercivityStatement) (p : Problem) (hp : Valid p)
    (V : State p → ℝ) (hV : Continuous V) (hb : ∀ X, |V X| ≤ p.bound)
    (f : Hilbert p) (u v : Jet p) (hu : WeakSolution p f u)
    (hv : WeakSolution (withPotential p V) f v) (g : Hilbert p)
    (hg : g =ᵐ[Operators.torusLaw p.N p.M] potentialError p V (Operators.scalar u)) :
    ‖Operators.scalar v - Operators.scalar u‖ ≤ ‖g‖ := by
  have hpV := valid_withPotential p hp V hV hb
  let w : Jet p := v - u
  have hw : w ∈ formDomain p := sub_mem_formDomain hv.1 hu.1
  have hwV : w ∈ formDomain (withPotential p V) := hw
  have hsub := shiftedPair_sub_right hint (withPotential p V) hpV w v u hwV hv.1 hu.1
  have hpot := shiftedPair_potential_difference hint p hp V hV hb w u hw hu.1 g hg
  have hpairp := hu.2 w hw
  have hpairV := hv.2 w hwV
  have hform : shiftedPair (withPotential p V) w w =
      -inner ℂ (Operators.scalar w) g := by
    calc
      shiftedPair (withPotential p V) w w =
          shiftedPair (withPotential p V) w v - shiftedPair (withPotential p V) w u := hsub
      _ = inner ℂ (Operators.scalar w) f -
          (shiftedPair p w u + inner ℂ (Operators.scalar w) g) :=
        congrArg₂ (fun a b : ℂ => a - b) hpairV hpot
      _ = -inner ℂ (Operators.scalar w) g := by rw [hpairp]; ring
  obtain ⟨_, _, hc, _⟩ := hcoerc hint (withPotential p V) hpV
  have hkin : 0 ≤ Operators.kinetic w := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hcw : (1/2 : ℝ) * Operators.kinetic w + ‖Operators.scalar w‖ ^ 2 ≤
      (shiftedPair (withPotential p V) w w).re := hc w hwV
  have hsq : ‖Operators.scalar w‖ ^ 2 ≤ ‖Operators.scalar w‖ * ‖g‖ := by
    calc
      ‖Operators.scalar w‖ ^ 2 ≤ (shiftedPair (withPotential p V) w w).re := by
        nlinarith
      _ ≤ ‖shiftedPair (withPotential p V) w w‖ := Complex.re_le_norm _
      _ = ‖inner ℂ (Operators.scalar w) g‖ := by rw [hform, norm_neg]
      _ ≤ ‖Operators.scalar w‖ * ‖g‖ := norm_inner_le_norm _ _
  have hn : ‖Operators.scalar w‖ ≤ ‖g‖ := by
    by_cases hz : ‖Operators.scalar w‖ = 0
    · rw [hz]
      exact norm_nonneg _
    · have hpos : 0 < ‖Operators.scalar w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      nlinarith
  simpa only [w, scalar_sub] using hn

theorem N15FormResolventLimitStatement_holds : N15FormResolventLimitStatement := by
  intro hres hint hcoerc p hp V hV f
  let r : ℕ → Hilbert p := fun n => resolvent (withPotential p (V n)) f
  obtain ⟨u, hu, huf, hpair⟩ := (hres p hp).2.2 f
  have hbound (n : ℕ) : ‖r n - resolvent p f‖ ≤
      ‖approximationError p hp V hV (Operators.scalar u) n‖ := by
    have hpV := valid_withPotential p hp (V n) (hV.1 n).1 (hV.1 n).2
    obtain ⟨v, hv, hvf, hvpair⟩ := (hres (withPotential p (V n)) hpV).2.2 f
    have h := weak_solution_stability hint hcoerc p hp (V n) (hV.1 n).1 (hV.1 n).2
      f u v ⟨hu, hpair⟩ ⟨hv, hvpair⟩ (approximationError p hp V hV (Operators.scalar u) n)
      (coe_approximationError p hp V hV (Operators.scalar u) n)
    exact (congrArg₂ (fun x y : Hilbert p => ‖x - y‖) hvf huf).symm.le.trans h
  change Tendsto r atTop (𝓝 (resolvent p f))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) hbound
    (tendsto_norm_approximationError p hp V hV (Operators.scalar u))

end SFLean.Full.W.MGX085
