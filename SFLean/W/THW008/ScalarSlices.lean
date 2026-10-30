module

public import SFLean.W.THW008.L2Slice
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW008
open SFLean.Full.Thermal.Energy

def scalarSlice (g : Geometry) (i k : ℕ) (f : Scalar g (i+k)) (Y : Config k) : Scalar g i :=
  sliceL2 (configLaw g i) (fun Z : Config i × Config k => f (Fin.append Z.1 Z.2)) Y

theorem scalarSlice_stronglyMeasurable (g : Geometry) (i k : ℕ) (f : Scalar g (i+k)) :
    StronglyMeasurable (scalarSlice g i k f) := by
  letI := configLaw_sigmaFinite g i
  apply sliceL2_stronglyMeasurable
  exact (Lp.stronglyMeasurable f).comp_measurable (append_measurePreserving g i k).measurable

theorem scalarSlice_memLp_ae (g : Geometry) (i k : ℕ) (f : Scalar g (i+k)) :
    ∀ᵐ Y ∂configLaw g k, MemLp (fun X => f (Fin.append X Y)) 2 (configLaw g i) := by
  letI := configLaw_sigmaFinite g i
  letI := configLaw_sigmaFinite g k
  exact sliceL2_memLp_ae _ _
    ((Lp.stronglyMeasurable f).comp_measurable (append_measurePreserving g i k).measurable)
    ((Lp.memLp f).comp_measurePreserving (append_measurePreserving g i k))

theorem scalarSlice_coe (g : Geometry) (i k : ℕ) (f : Scalar g (i+k)) :
    ∀ᵐ Y ∂configLaw g k, ∀ᵐ X ∂configLaw g i,
      scalarSlice g i k f Y X = f (Fin.append X Y) := by
  letI := configLaw_sigmaFinite g i
  filter_upwards [scalarSlice_memLp_ae g i k f] with Y hY
  exact sliceL2_coe _ hY

theorem scalarSlice_integrable_norm_sq (g : Geometry) (i k : ℕ) (f : Scalar g (i+k)) :
    Integrable (fun Y => ‖scalarSlice g i k f Y‖^2) (configLaw g k) := by
  letI := configLaw_sigmaFinite g i
  letI := configLaw_sigmaFinite g k
  exact sliceL2_integrable_norm_sq _ _
    ((Lp.stronglyMeasurable f).comp_measurable (append_measurePreserving g i k).measurable)
    ((Lp.memLp f).comp_measurePreserving (append_measurePreserving g i k))

theorem scalarSlice_integral_norm_sq (g : Geometry) (i k : ℕ) (f : Scalar g (i+k)) :
    (∫ Y, ‖scalarSlice g i k f Y‖^2 ∂configLaw g k) = ‖f‖^2 := by
  letI := configLaw_sigmaFinite g i
  letI := configLaw_sigmaFinite g k
  calc
    _ = ∫ Z : Config i × Config k, ‖f (Fin.append Z.1 Z.2)‖^2
        ∂(configLaw g i).prod (configLaw g k) :=
      sliceL2_integral_norm_sq _ _
        (f := fun Z : Config i × Config k => f (Fin.append Z.1 Z.2))
        ((Lp.stronglyMeasurable f).comp_measurable (append_measurePreserving g i k).measurable)
        ((Lp.memLp f).comp_measurePreserving (append_measurePreserving g i k))
    _ = ∫ X, ‖f X‖^2 ∂configLaw g (i+k) :=
      (append_measurePreserving g i k).integral_comp
        (Fin.appendHomeomorph (X := Point) i k).measurableEmbedding (fun X => ‖f X‖^2)
    _ = ‖f‖^2 := (OAI.IndicatorStrong.norm_sq_integral f).symm

theorem scalarSlice_sub_ae (g : Geometry) (i k : ℕ) (f h : Scalar g (i+k)) :
    ∀ᵐ Y ∂configLaw g k,
      scalarSlice g i k (f-h) Y = scalarSlice g i k f Y - scalarSlice g i k h Y := by
  letI := configLaw_sigmaFinite g i
  letI := configLaw_sigmaFinite g k
  have hcoe := (append_measurePreserving g i k).quasiMeasurePreserving.ae (Lp.coeFn_sub f h)
  have hcoe' := Measure.ae_ae_of_ae_prod (μ := configLaw g k) (ν := configLaw g i)
    ((Measure.measurePreserving_swap (μ := configLaw g k) (ν := configLaw g i)).quasiMeasurePreserving.ae hcoe)
  filter_upwards [scalarSlice_memLp_ae g i k (f-h), scalarSlice_memLp_ae g i k f,
    scalarSlice_memLp_ae g i k h, hcoe'] with Y hY hf hh hc
  apply Lp.ext
  have h1 := sliceL2_coe (configLaw g i)
    (f := fun Z : Config i × Config k => (f-h) (Fin.append Z.1 Z.2)) (y := Y) hY
  have h2 := sliceL2_coe (configLaw g i)
    (f := fun Z : Config i × Config k => f (Fin.append Z.1 Z.2)) (y := Y) hf
  have h3 := sliceL2_coe (configLaw g i)
    (f := fun Z : Config i × Config k => h (Fin.append Z.1 Z.2)) (y := Y) hh
  filter_upwards [h1,h2,h3,hc,Lp.coeFn_sub (scalarSlice g i k f Y) (scalarSlice g i k h Y)]
    with X h1 h2 h3 hc hs
  change (f-h) (Fin.append X Y) = f (Fin.append X Y) - h (Fin.append X Y) at hc
  change (scalarSlice g i k f Y - scalarSlice g i k h Y) X =
    scalarSlice g i k f Y X - scalarSlice g i k h Y X at hs
  change scalarSlice g i k (f-h) Y X = _ at h1 ⊢
  rw [h1, hc, hs]
  exact congrArg₂ (· - ·) h2.symm h3.symm

theorem scalarSlice_memLp (g : Geometry) (i k : ℕ) (f : Scalar g (i+k)) :
    MemLp (scalarSlice g i k f) 2 (configLaw g k) :=
  (memLp_two_iff_integrable_sq_norm (scalarSlice_stronglyMeasurable g i k f).aestronglyMeasurable).mpr
    (scalarSlice_integrable_norm_sq g i k f)

end SFLean.Full.W.THW008
