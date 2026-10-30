module

public import SFLean.Full.Magnetic.PotentialNodes
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Topology.Algebra.Support

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX085
open SFLean.Full.Magnetic

theorem formDomain_withPotential (p : Problem) (V : State p → ℝ) :
    formDomain (withPotential p V) = formDomain p := rfl

theorem valid_withPotential (p : Problem) (hp : Valid p) (V : State p → ℝ)
    (hV : Continuous V) (hbound : ∀ X, |V X| ≤ p.bound) :
    Valid (withPotential p V) :=
  ⟨hp.1, hp.2.1, hp.2.2.1, hV.measurable, hp.2.2.2.2.1,
    hbound, hp.2.2.2.2.2.2⟩

theorem torusDerivative_sub (p : Problem) {f g : State p → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Operators.Lift p.N => f (Operators.project p.N p.M Y)))
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Operators.Lift p.N => g (Operators.project p.N p.M Y)))
    (d : SFLean.Full.Defs.Paths.Direction p.N) :
    Operators.torusDerivative p.N p.M (f - g) d =
      Operators.torusDerivative p.N p.M f d - Operators.torusDerivative p.N p.M g d := by
  funext X
  simp only [Operators.torusDerivative, Pi.sub_apply]
  rw [fderiv_fun_sub (hf.differentiable (by simp)).differentiableAt
    (hg.differentiable (by simp)).differentiableAt]
  rfl

theorem sub_mem_smoothJets {p : Problem} {u v : Jet p}
    (hu : u ∈ smoothJets p) (hv : v ∈ smoothJets p) :
    u - v ∈ smoothJets p := by
  rcases hu with ⟨f, hfs, hfc, hfd, hf, hfg, rfl⟩
  rcases hv with ⟨g, hgs, hgc, hgd, hg, hgg, rfl⟩
  have hgrad : ∀ d, MemLp (Operators.torusDerivative p.N p.M (f - g) d) 2
      (Operators.torusLaw p.N p.M) := by
    intro d
    rw [torusDerivative_sub p hfs hgs]
    exact (hfg d).sub (hgg d)
  refine ⟨f - g, hfs.sub hgs, hfc.sub hgc,
    (tsupport_sub _ _).trans (union_subset hfd hgd), hf.sub hg, hgrad, ?_⟩
  apply PiLp.ext
  intro d
  cases d with
  | none => rfl
  | some d =>
      change (hfg d).toLp _ - (hgg d).toLp _ = (hgrad d).toLp _
      rw [← MemLp.toLp_sub]
      apply MemLp.toLp_congr
      exact Eventually.of_forall (congrFun (torusDerivative_sub p hfs hgs d).symm)

theorem sub_mem_formDomain {p : Problem} {u v : Jet p}
    (hu : u ∈ formDomain p) (hv : v ∈ formDomain p) : u - v ∈ formDomain p :=
  map_mem_closure₂ continuous_sub hu hv (fun _ hu _ hv => sub_mem_smoothJets hu hv)

theorem scalar_sub {p : Problem} (u v : Jet p) :
    Operators.scalar (u - v) = Operators.scalar u - Operators.scalar v := rfl

theorem gradient_sub {p : Problem} (u v : Jet p)
    (d : SFLean.Full.Defs.Paths.Direction p.N) :
    Operators.gradient (u - v) d = Operators.gradient u d - Operators.gradient v d := rfl

end SFLean.Full.W.MGX085
