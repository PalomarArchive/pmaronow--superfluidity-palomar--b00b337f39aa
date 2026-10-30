module

public import SFLean.Full.Magnetic.KernelNodes
public import SFLean.W.OPW001.NamedLaw
public import SFLean.W.PATH028.Haar
public import SFLean.W.PATH025.KernelBorel
public import SFLean.W.PATH018.Split
public import SFLean.Full.Defs.Paths.LiftNodes
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX066
open SFLean.Full.Defs SFLean.Full.Magnetic

attribute [local irreducible] kernel Paths.euclideanBridge Paths.normalizedEuclideanBridge

theorem torusLaw_eq_paths (N : ℕ) (M : Length) :
    Operators.torusLaw N M = Paths.torusLebesgue N M := by
  rw [SFLean.Full.W.PATH028.torusLebesgue_eq_pi]
  simp only [Operators.torusLaw, SFLean.Full.W.OPW001.circleLaw_eq,
    SFLean.Full.W.PATH028.circleLebesgue]

theorem torusLaw_finite (N : ℕ) (M : Length) :
    IsFiniteMeasure (Operators.torusLaw N M) := by
  letI : ∀ i : Fin N, IsFiniteMeasure
      (Measure.pi (fun _ : Fin 3 => Operators.circleLaw M)) := by
    intro i
    letI : IsFiniteMeasure (Operators.circleLaw M) := by
      rw [SFLean.Full.W.OPW001.circleLaw_eq]
      infer_instance
    infer_instance
  unfold Operators.torusLaw
  infer_instance

theorem kernel_product_integrable
    (hbound : N16KernelBoundStatement) (hborel : N1BorelStatement)
    (hcell : R01CellStatement) (p : Problem) (hp : Valid p)
    (s t : Duration) (X Y : State p) (hX : X ∈ p.domain) (hY : Y ∈ p.domain) :
    IntegrableOn (fun Z => kernel p s X Z * kernel p t Z Y) p.domain
      (Operators.torusLaw p.N p.M) := by
  letI := torusLaw_finite p.N p.M
  have hs := hbound hborel hcell p hp s
  have ht := hbound hborel hcell p hp t
  have hm : Measurable (fun Z => kernel p s X Z * kernel p t Z Y) :=
    (hs.1.comp (measurable_const.prodMk measurable_id)).mul
      (ht.1.comp (measurable_id.prodMk measurable_const))
  apply Integrable.of_bound hm.aestronglyMeasurable
    ((Real.exp (s.val*p.bound) * Real.rpow (4*Real.pi*s.val) (-(3*(p.N : ℝ))/2)) *
      (Real.exp (t.val*p.bound) * Real.rpow (4*Real.pi*t.val) (-(3*(p.N : ℝ))/2)))
  filter_upwards [ae_restrict_mem hp.2.1.measurableSet] with Z hZ
  rw [norm_mul]
  exact mul_le_mul (hs.2 X Z hX hZ).2 (ht.2 Z Y hZ hY).2 (norm_nonneg _)
    (le_trans (norm_nonneg _) (hs.2 X Z hX hZ).2)

end SFLean.Full.W.MGX066
