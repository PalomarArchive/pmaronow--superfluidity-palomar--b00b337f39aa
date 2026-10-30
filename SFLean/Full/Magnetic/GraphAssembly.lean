module

public import SFLean.Full.Magnetic.GraphNodes

@[expose] public section

/-! The buffered graph inference is proved separately from its analytic leaves. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Magnetic
open SFLean.Full.Defs

theorem uniformHeatBound : N13UniformHeatBoundStatement := by
  intro hreflection hdefect h7 h8 hsem hbuffer p hp
  obtain ⟨C, hC, hreflect⟩ := hreflection h7 h8 p hp
  refine ⟨8 * Real.exp 1 + C, by positivity, ?_⟩
  intro n f h hh hh1
  obtain ⟨hnorm, hD⟩ := hdefect (bufferedProblem p n)
    (hsem _ ((hbuffer p hp.1).1 n).2.2) f h hh hh1
  have hn2 := (sq_le_sq₀ (norm_nonneg (laplace (bufferedProblem p n) f)) (norm_nonneg f)).2 hnorm
  calc
    heatDefect p h (laplace (bufferedProblem p n) f) ≤
        4 * magneticDefect (bufferedProblem p n) h (laplace (bufferedProblem p n) f) +
          C*h*‖laplace (bufferedProblem p n) f‖^2 := hreflect n _ h hh hh1
    _ ≤ 4 * (2 * Real.exp 1 * h * ‖f‖^2) + C*h*‖f‖^2 :=
      add_le_add (mul_le_mul_of_nonneg_left hD (by norm_num))
        (mul_le_mul_of_nonneg_left hn2 (mul_nonneg hC hh.le))
    _ = (8 * Real.exp 1 + C)*h*‖f‖^2 := by ring

theorem assemble_graph : N13GraphAssemblyStatement := by
  intro hheat hreflection hdefect hlift hsupport hlimit hclosed h7 h8 hsupp hsem hbuffer hlocal hlinear p hp f
  obtain ⟨C, hC, hbound⟩ := hheat hreflection hdefect h7 h8 hsem hbuffer p hp
  have hnorm (n : ℕ) : ‖laplace (bufferedProblem p n) f‖ ≤ ‖f‖ :=
    (hdefect _ (hsem _ ((hbuffer p hp.1).1 n).2.2) f 1 zero_lt_one le_rfl).1
  have hseq (n : ℕ) : ∃ v ∈ formDomain p,
      Operators.scalar v = laplace (bufferedProblem p n) f ∧
      ‖v‖^2 ≤ (1+C)*‖f‖^2 := by
    obtain ⟨v, hv, he, hb⟩ := hlift p (laplace (bufferedProblem p n) f) (C*‖f‖^2)
      (by positivity) (by
        intro h hh hh1
        nlinarith [hbound n f h hh hh1])
    have hsup := hsupport hsupp h8 hbuffer hsem p hp n f
    rw [← he] at hsup
    refine ⟨v, hlocal p hp.1 _ isClosed_closure ((hbuffer p hp.1).1 n).2.1 v hv hsup, he, ?_⟩
    have hn := hnorm n
    have hn2 := (sq_le_sq₀ (norm_nonneg (laplace (bufferedProblem p n) f)) (norm_nonneg f)).2 hn
    calc
      ‖v‖^2 ≤ ‖laplace (bufferedProblem p n) f‖^2 + C*‖f‖^2 := hb
      _ ≤ ‖f‖^2 + C*‖f‖^2 := by
        exact add_le_add hn2 (le_refl _)
      _ = (1+C)*‖f‖^2 := by ring
  choose v hmem hscalar hnormsq using hseq
  have hrad : 0 ≤ (1+C)*‖f‖^2 := by positivity
  have hvbound (n : ℕ) : ‖v n‖ ≤ Real.sqrt ((1+C)*‖f‖^2) := by
    have hs := Real.sq_sqrt hrad
    nlinarith [hnormsq n, Real.sqrt_nonneg ((1+C)*‖f‖^2), norm_nonneg (v n)]
  obtain ⟨w, hw, he, _⟩ := hclosed hlinear p hp.1 v (laplace p f)
    (Real.sqrt ((1+C)*‖f‖^2)) hmem hvbound (by
      simpa only [hscalar] using hlimit h8 hbuffer hsem p hp f)
  exact ⟨w, hw, he⟩

end SFLean.Full.Magnetic
