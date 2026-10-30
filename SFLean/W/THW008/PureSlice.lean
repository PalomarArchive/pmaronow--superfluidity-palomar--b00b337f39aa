module

public import SFLean.W.THW008.SmoothSlices
public import SFLean.W.THW008.JetSlices

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW008
open SFLean.Full.Thermal.Energy

theorem scalarSlice_representative (g : Geometry) (i k : ℕ) (f : Config (i+k) → ℂ)
    (hf : MemLp f 2 (configLaw g (i+k))) :
    ∀ᵐ Y ∂configLaw g k,
      MemLp (fun X => f (Fin.append X Y)) 2 (configLaw g i) ∧
      ∀ᵐ X ∂configLaw g i,
        scalarSlice g i k (hf.toLp f) Y X = f (Fin.append X Y) := by
  letI := configLaw_sigmaFinite g i
  letI := configLaw_sigmaFinite g k
  have hcoe := (append_measurePreserving g i k).quasiMeasurePreserving.ae hf.coeFn_toLp
  have hcoe' := Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := configLaw g k) (ν := configLaw g i)).quasiMeasurePreserving.ae hcoe)
  filter_upwards [scalarSlice_memLp_ae g i k (hf.toLp f),
    scalarSlice_coe g i k (hf.toLp f), hcoe'] with Y hY hs hc
  have hc' : (fun X => hf.toLp f (Fin.append X Y)) =ᵐ[configLaw g i]
      (fun X => f (Fin.append X Y)) := hc
  exact ⟨(memLp_congr_ae hc').mp hY, Filter.EventuallyEq.trans hs hc'⟩

theorem jetSlice_mem_smoothCore_ae {g : Geometry} {r : ℝ} {i k : ℕ}
    {u : Jet g (i+k)} (hu : u ∈ smoothCore g r (i+k) univ true) :
    ∀ᵐ Y ∂configLaw g k, jetSlice g i k u Y ∈ smoothCore g r i univ true := by
  obtain ⟨f, hsm, hp, hc, hs, hb, hf, hd, rfl⟩ := hu
  have hdall := ae_all_iff.mpr (fun p : Direction i =>
    scalarSlice_representative g i k
      (derivative (i+k) f (Fin.castAdd k p.1,p.2)) (hd (Fin.castAdd k p.1,p.2)))
  filter_upwards [scalarSlice_representative g i k f hf, hdall] with Y hY hD
  have hdY (p : Direction i) :
      MemLp (derivative i (fun X => f (Fin.append X Y)) p) 2 (configLaw g i) := by
    rw [derivative_append hsm]
    exact (hD p).1
  have heq : jetSlice g i k
      (hf.toLp f, fun p => (hd p).toLp (derivative (i+k) f p)) Y =
      (hY.1.toLp (fun X => f (Fin.append X Y)),
        fun p => (hdY p).toLp (derivative i (fun X => f (Fin.append X Y)) p)) := by
    apply Prod.ext
    · apply Lp.ext
      exact Filter.EventuallyEq.trans hY.2 (MemLp.coeFn_toLp hY.1).symm
    · funext p
      apply Lp.ext
      have hrep : (fun X => (jetSlice g i k
          (hf.toLp f, fun p => (hd p).toLp (derivative (i+k) f p)) Y).2 p X) =ᵐ[configLaw g i]
          derivative i (fun X => f (Fin.append X Y)) p := by
        filter_upwards [(hD p).2] with X hX
        exact hX.trans (congrFun (derivative_append hsm Y p) X).symm
      exact Filter.EventuallyEq.trans hrep (MemLp.coeFn_toLp (hdY p)).symm
  rw [heq]
  apply smooth_slice_jet hsm hp ?_ hs (hb rfl) Y hY.1 hdY
  cases g <;> exact hc

theorem jetSlice_mem_formDomain_ae {g : Geometry} {r : ℝ} {i k : ℕ}
    {u : Jet g (i+k)} (hu : u ∈ formDomain g r (i+k) univ true) :
    ∀ᵐ Y ∂configLaw g k, jetSlice g i k u Y ∈ formDomain g r i univ true := by
  obtain ⟨w, hw, hwu⟩ := mem_closure_iff_seq_limit.mp hu
  obtain ⟨ns, hns, hconv⟩ := jetSlice_subsequence g i k hwu
  have hall := ae_all_iff.mpr (fun n => jetSlice_mem_smoothCore_ae (hw (ns n)))
  filter_upwards [hconv, hall] with Y hY hcore
  exact isClosed_closure.mem_of_tendsto hY
    (Filter.Eventually.of_forall fun n => subset_closure (hcore n))

theorem selectedKinetic_append (g : Geometry) (i k : ℕ) (u : Jet g (i+k)) :
    selectedKinetic (Finset.univ.filter (fun q : Fin (i+k) => q.val < i)) u =
      ∑ p : Direction i, ‖u.2 (Fin.castAdd k p.1,p.2)‖^2 := by
  rw [Fintype.sum_prod_type]
  unfold selectedKinetic
  rw [Finset.sum_filter, Fin.sum_univ_add]
  simp

theorem pureSlice_append (p : Parameters) (i k : ℕ) (u : Jet p.geometry (i+k))
    (hu : u ∈ formDomain p.geometry (radius p) (i+k) univ true) :
    ∃ v : Config k → Jet p.geometry i,
      AEStronglyMeasurable v (configLaw p.geometry k) ∧
      Integrable (fun Y => ‖(v Y).1‖^2) (configLaw p.geometry k) ∧
      Integrable (fun Y => kinetic (v Y)) (configLaw p.geometry k) ∧
      (∀ᵐ Y ∂configLaw p.geometry k,
        v Y ∈ formDomain p.geometry (radius p) i univ true ∧
        ∀ᵐ X ∂configLaw p.geometry i, (v Y).1 X = u.1 (Fin.append X Y)) ∧
      (∫ Y, ‖(v Y).1‖^2 ∂configLaw p.geometry k) = ‖u.1‖^2 ∧
      (∫ Y, kinetic (v Y) ∂configLaw p.geometry k) =
        selectedKinetic (Finset.univ.filter (fun q : Fin (i+k) => q.val < i)) u := by
  refine ⟨jetSlice p.geometry i k u,
    jetSlice_aestronglyMeasurable p.geometry i k u,
    scalarSlice_integrable_norm_sq p.geometry i k u.1,
    jetSlice_integrable_kinetic p.geometry i k u, ?_,
    scalarSlice_integral_norm_sq p.geometry i k u.1, ?_⟩
  · filter_upwards [jetSlice_mem_formDomain_ae hu, scalarSlice_coe p.geometry i k u.1]
      with Y hY hcoe
    exact ⟨hY, hcoe⟩
  · rw [jetSlice_integral_kinetic, selectedKinetic_append]

theorem pureSlice_of_add_eq (p : Parameters) (i k j : ℕ) (h : i+k = j)
    (u : Jet p.geometry j) (hu : u ∈ formDomain p.geometry (radius p) j univ true) :
    ∃ v : Config k → Jet p.geometry i,
      AEStronglyMeasurable v (configLaw p.geometry k) ∧
      Integrable (fun Y => ‖(v Y).1‖^2) (configLaw p.geometry k) ∧
      Integrable (fun Y => kinetic (v Y)) (configLaw p.geometry k) ∧
      (∀ᵐ Y ∂configLaw p.geometry k,
        v Y ∈ formDomain p.geometry (radius p) i univ true ∧
        ∀ᵐ X ∂configLaw p.geometry i,
          (v Y).1 X = u.1 (Fin.append X Y ∘ Fin.cast h.symm)) ∧
      (∫ Y, ‖(v Y).1‖^2 ∂configLaw p.geometry k) = ‖u.1‖^2 ∧
      (∫ Y, kinetic (v Y) ∂configLaw p.geometry k) =
        selectedKinetic (Finset.univ.filter (fun q : Fin j => q.val < i)) u := by
  subst j
  simpa only [Fin.cast_refl, Function.comp_id] using pureSlice_append p i k u hu

theorem PureSliceStatement_holds (p : Parameters) : PureSliceStatement p := by
  intro j i hi u hu
  exact pureSlice_of_add_eq p i (j-i) j (Nat.add_sub_of_le hi) u hu

end SFLean.Full.W.THW008
