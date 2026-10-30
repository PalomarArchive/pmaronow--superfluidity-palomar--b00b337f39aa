module

public import SFLean.W.NIX024.FormGradient
public import SFLean.W.NIX026.WeakGradient
public import SFLean.W.NIX039.WeakCalculus

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace SFLean.Full.W.CC01.Mult
open SFLean.Full.Operators SFLean.Full.Normal

theorem inner_test {n : ℕ} {L : Length} {f : Configuration n L → ℂ}
    (hf : MemLp f 2 (torusLaw n L)) (v : TorusL2 n L) :
    inner ℂ (asL2 (torusLaw n L) (fun Z => star (f Z))) v =
      ∫ Z, v Z * f Z ∂torusLaw n L := by
  have hs : MemLp (fun Z => star (f Z)) 2 (torusLaw n L) := hf.star
  rw [NIX026.asL2_eq_toLp hs, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hs.coeFn_toLp] with Z hZ
  simp only [RCLike.inner_apply, hZ, starRingEnd_apply, star_star]

theorem weak_gradient_of_core_map {n m : ℕ} {L : Length} {a : ℝ}
    (A : TorusJet n L →L[ℂ] TorusJet m L)
    (hA : ∀ v ∈ torusSmoothJets n L a,
      HasWeakGradient m L (fun Z => scalar (A v) Z) (gradient (A v)))
    {u : TorusJet n L} (hu : u ∈ torusFormDomain n L a) :
    HasWeakGradient m L (fun Z => scalar (A u) Z) (gradient (A u)) := by
  refine ⟨Lp.memLp _, ?_⟩
  intro τ hτ p
  have ht : MemLp τ 2 (torusLaw m L) := NIX026.continuous_memLp
    (OAI.HardSphere.continuous_of_continuous_lift hτ.continuous) 2
  have hd : MemLp (torusDerivative m L τ p) 2 (torusLaw m L) :=
    NIX026.continuous_memLp (OAI.HardSphere.continuous_coordDerivative hτ p) 2
  refine ⟨(Lp.memLp _).integrable_mul hd, (Lp.memLp _).integrable_mul ht, ?_⟩
  let t := asL2 (torusLaw m L) (fun Z => star (τ Z))
  let d := asL2 (torusLaw m L) (fun Z => star (torusDerivative m L τ p Z))
  have hc : IsClosed {v : TorusJet n L |
      inner ℂ d (scalar (A v)) + inner ℂ t (gradient (A v) p) = 0} :=
    isClosed_eq
      ((continuous_const.inner ((PiLp.continuous_apply 2 _ none).comp A.continuous)).add
        (continuous_const.inner ((PiLp.continuous_apply 2 _ (some p)).comp A.continuous)))
      continuous_const
  have hs : torusSmoothJets n L a ⊆ {v : TorusJet n L |
      inner ℂ d (scalar (A v)) + inner ℂ t (gradient (A v) p) = 0} := by
    intro v hv
    change inner ℂ d (scalar (A v)) + inner ℂ t (gradient (A v) p) = 0
    dsimp only [d, t]
    have hvweak := ((hA v hv).2 τ hτ p).2.2
    rw [inner_test hd, inner_test ht, hvweak, neg_add_cancel]
  have he := closure_minimal hs hc hu
  change inner ℂ d (scalar (A u)) + inner ℂ t (gradient (A u) p) = 0 at he
  dsimp only [d, t] at he
  rw [inner_test hd, inner_test ht] at he
  exact eq_neg_iff_add_eq_zero.mpr he

end SFLean.Full.W.CC01.Mult
