module

public import SFLean.W.RESID206.Components
public import SFLean.W.RESID206.ProductSplit
public import SFLean.W.RESID15.Marginal

@[expose] public section

noncomputable section
open Classical MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID206
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.ACAL21

set_option maxHeartbeats 2000000 in
/-- The concrete one-coordinate kernel contraction is the product-basis trace. -/
theorem ProductKernelTraceStatement_holds :
    SFLean.Full.Contrib.ACAL21.ProductKernelTraceStatement := by
  intro g i I J _ _ a b c hc σ ρ hσ hρ hm x y
  have := THW008.configLaw_sigmaFinite g i
  have := THW008.configLaw_sigmaFinite g 1
  let f : ℕ → Config i × Config 1 → ℂ :=
    fun n Z => AFD25.densityVectors σ n (Fin.append Z.1 Z.2)
  have hf (n : ℕ) : StronglyMeasurable (f n) :=
    (Lp.stronglyMeasurable (AFD25.densityVectors σ n)).comp_measurable
      (THW008.append_measurePreserving g i 1).measurable
  have hLp (n : ℕ) : MemLp (f n) 2 ((configLaw g i).prod (configLaw g 1)) :=
    (Lp.memLp (AFD25.densityVectors σ n)).comp_measurePreserving
      (THW008.append_measurePreserving g i 1)
  have hu (n : ℕ) : (hLp n).toLp (f n) =
      splitVector g i 1 (AFD25.densityVectors σ n) := by
    apply Lp.ext
    exact (hLp n).coeFn_toLp.trans (splitVector_coe (AFD25.densityVectors σ n)).symm
  have hs : HasSum (fun n => ‖(hLp n).toLp (f n)‖ ^ 2) 1 := by
    simpa only [hu, (splitVector g i 1).norm_map] using AFD25.densityVectors_hasSum hσ
  let w : ℕ × J → Scalar g i := fun t =>
    component (configLaw g i) (configLaw g 1) b (f t.1) (hf t.1) (hLp t.1) t.2
  have hw : HasSum (fun t => ‖w t‖ ^ 2) 1 :=
    components_square (configLaw g i) (configLaw g 1) b f hf hLp hs
  have hk : ∀ᵐ X ∂configLaw g i, ∀ᵐ Y ∂configLaw g i,
      stateKernel ρ X Y = ∑' t, w t X * star (w t Y) := by
    filter_upwards [coordinateMarginal_append hm, split_density_kernel hσ,
      components_kernel (configLaw g i) (configLaw g 1) b f hf hLp hs]
      with X hmX hdX hcX
    filter_upwards [hmX, hdX, hcX] with Y hmY hdY hcY
    exact hmY.trans ((integral_congr_ae hdY).symm.trans hcY.symm)
  rw [RESID15.statePair_eq_gramPair w hw.summable hρ hk]
  have ht := RESID15.gramPair_summable w hw.summable (a x) (a y)
  rw [ht.tsum_prod, ← ht.tsum_comm]
  apply tsum_congr
  intro z
  rw [← AFD25.densityVectors_pair hσ]
  apply tsum_congr
  intro n
  have hcoeff (q : I) : inner ℂ (a q) (w (n,z)) =
      inner ℂ (c (q,z)) (AFD25.densityVectors σ n) := by
    change inner ℂ (a q)
      (component (configLaw g i) (configLaw g 1) b (f n) (hf n) (hLp n) z) = _
    calc
      _ = inner ℂ (RESID15.productVector (configLaw g i) (configLaw g 1) (a q) (b z))
          ((hLp n).toLp (f n)) :=
        component_pair (configLaw g i) (configLaw g 1) b (hf n) (hLp n) (a q) z
      _ = inner ℂ (splitVector g i 1 (c (q,z)))
          (splitVector g i 1 (AFD25.densityVectors σ n)) :=
        congrArg₂ (inner ℂ) (productRule_vector a b c hc q z).symm (hu n)
      _ = _ := (splitVector g i 1).inner_map_map _ _
  rw [hcoeff x, ← inner_conj_symm (w (n,z)) (a y), hcoeff y, inner_conj_symm]

end SFLean.Full.W.RESID206
