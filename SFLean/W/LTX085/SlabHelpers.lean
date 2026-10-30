module

public import SFLean.W.SLW012.Common
public import SFLean.W.SLW018.BridgeMeasurable
public import SFLean.W.SLW029.Endpoints
public import SFLean.W.SLW032.Measurable
public import SFLean.W.SLW041.Trace
public import SFLean.W.SLW042.PhysicalBridges
public import SFLean.W.SLW050.MeasureFamilies
public import SFLean.Full.Torus.Vocabulary

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.LTX085
open SFLean.Full.Defs.Paths SFLean.Full.Torus

attribute [local irreducible] torusBridge

theorem measurable_kernel (N : ℕ) (L : Length) (a : ℝ) (δ : Duration) :
    Measurable (fun c : Configuration N L × Configuration N L =>
      symmetrizedKernel N L a δ c.1 c.2) := by
  have hb : Measurable (fun c : Configuration N L × Configuration N L =>
      torusBridge N L δ (representative N L c.1) (representative N L c.2)) :=
    (SLW018.measurable_torusBridge_family N L δ).comp
      (((SLW018.measurable_representative N L).comp measurable_fst).prodMk
        ((SLW018.measurable_representative N L).comp measurable_snd))
  have h := SLW032.measurable_kernelMass (SFLean.Full.Slabs.torusGas N L a) δ
    (SLW012.measurable_survives N L a) hb
  change Measurable (fun c : Configuration N L × Configuration N L =>
    SFLean.Full.Slabs.kernelMass (SFLean.Full.Slabs.torusGas N L a) δ (c.1,c.2)) at h
  simpa only [SLW041.torus_kernelMass_eq] using h

theorem killedKernel_zero (N : ℕ) (L : Length) (a : ℝ) (δ : Duration)
    (Y Z : Configuration N L) (hout : Y ∉ allowed N L a ∨ Z ∉ allowed N L a) :
    killedKernel N L a δ Y Z = 0 := by
  have he := SLW029.torus_endpoints N L δ Y Z
  have hn : ∀ᵐ x ∂torusBridge N L δ (representative N L Y) (representative N L Z),
      x ∉ survives N L a := by
    filter_upwards [he] with x hx hs
    rcases hout with hy | hz
    · exact hy (hx.1 ▸ hs zeroTime)
    · exact hz (hx.2 ▸ hs oneTime)
  simpa only [not_not, Set.ofPred_mem_eq, killedKernel] using (ae_iff.mp hn)

theorem kernel_zero (N : ℕ) (L : Length) (a : ℝ) (δ : Duration)
    (Y Z : Configuration N L) (hout : Y ∉ allowed N L a ∨ Z ∉ allowed N L a) :
    symmetrizedKernel N L a δ Y Z = 0 := by
  unfold symmetrizedKernel
  have hz (π : Equiv.Perm (Fin N)) :
      killedKernel N L a δ Y (fun i => Z (π i)) = 0 := by
    apply killedKernel_zero
    rcases hout with hy | hz
    · exact Or.inl hy
    · exact Or.inr (fun h => hz ((SLW042.allowed_relabel N L a π Z).mp h))
  simp only [hz, Finset.sum_const_zero, mul_zero]

def labelledFiber (p : SlabParams) (π : Equiv.Perm (Row p)) (c : Cuts p) :
    Measure (SlabSample p) :=
  (((torusBridge p.N (side p) (slabDuration p)
    (representative p.N (side p) c.1)
    (representative p.N (side p) (fun i => c.2 (π i)))).restrict
      (survives p.N (side p) (r p))).map
        (fun ω => (c, (⟨π, π.bijective⟩, ω))))

theorem measurable_labelledFiber (p : SlabParams) (π : Equiv.Perm (Row p)) :
    Measurable (labelledFiber p π) := by
  let B (c : Cuts p) :=
    ((torusBridge p.N (side p) (slabDuration p)
      (representative p.N (side p) c.1)
      (representative p.N (side p) (fun i => c.2 (π i)))).restrict
        (survives p.N (side p) (r p))).map
          (fun ω => ((⟨π, π.bijective⟩ : PermCode p.N), ω))
  have hb : Measurable B := by
    apply (Measure.measurable_map _ (measurable_const.prodMk measurable_id)).comp
    apply SLW012.measurable_measure_restrict _ (SLW012.measurable_survives _ _ _)
    exact (SLW018.measurable_torusBridge_family p.N (side p) (slabDuration p)).comp
      (f := fun c : Cuts p => (representative p.N (side p) c.1,
        representative p.N (side p) (fun i => c.2 (π i))))
      (((SLW018.measurable_representative _ _).comp measurable_fst).prodMk
        ((SLW018.measurable_representative _ _).comp
          (Measurable.of_eval fun i => (measurable_pi_apply (π i)).comp measurable_snd)))
  have (c : Cuts p) : IsFiniteMeasure (B c) := by
    have := SLW042.torusBridge_finite p.N (side p) (slabDuration p)
      (representative p.N (side p) c.1)
      (representative p.N (side p) (fun i => c.2 (π i)))
    dsimp only [B]
    infer_instance
  have h := SLW050.measurable_pair_finite B hb id measurable_id
  have he : (fun c => (B c).map (fun d => (c, d))) = labelledFiber p π := by
    funext c
    dsimp only [B]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  exact he ▸ h

def weightedFiber (p : SlabParams) (π : Equiv.Perm (Row p)) (c : Cuts p) :
    Measure (SlabSample p) :=
  symmetrizedKernel p.N (side p) (r p) (restDuration p) c.2 c.1 • labelledFiber p π c

theorem measurable_weightedFiber (p : SlabParams) (π : Equiv.Perm (Row p)) :
    Measurable (weightedFiber p π) := by
  apply Measure.measurable_of_measurable_coe
  intro E hE
  simp only [weightedFiber, Measure.smul_apply, smul_eq_mul]
  exact ((measurable_kernel _ _ _ _).comp (measurable_snd.prodMk measurable_fst)).mul
    ((Measure.measurable_coe hE).comp (measurable_labelledFiber p π))

theorem weightedFiber_zero (p : SlabParams) (π : Equiv.Perm (Row p)) (c : Cuts p)
    (hout : c ∉ allowed p.N (side p) (r p) ×ˢ allowed p.N (side p) (r p)) :
    weightedFiber p π c = 0 := by
  have hz : symmetrizedKernel p.N (side p) (r p) (restDuration p) c.2 c.1 = 0 := by
    apply kernel_zero
    by_cases hy : c.1 ∈ allowed p.N (side p) (r p)
    · exact Or.inl (fun hz => hout ⟨hy, hz⟩)
    · exact Or.inr hy
  simp only [weightedFiber, hz, zero_smul]

end SFLean.Full.W.LTX085
