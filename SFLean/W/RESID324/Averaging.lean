module

public import SFLean.W.RESID324.Support

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID324
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.RESID221

theorem boseKernel_permute_right (g : Geometry) (h : HeatKernelData g)
    (r : ℝ) (j : ℕ) (W : Point → ℝ) (t : ℝ)
    (X Y : Config j) (σ : Equiv.Perm (Fin j)) :
    boseKernel g h r j W t X (fun i => Y (σ i)) = boseKernel g h r j W t X Y := by
  unfold boseKernel
  congr 2
  exact Equiv.sum_comp (Equiv.mulLeft σ)
    (fun π : Equiv.Perm (Fin j) => h.labelled r j W t X (fun i => Y (π i)))

/-- Finite permutation averaging preserves square integrability. -/
theorem boseKernel_memLp (g : Geometry) (h : HeatKernelData g)
    (r : ℝ) (j : ℕ) (W : Point → ℝ) (t : ℝ) (X : Config j)
    (hrow : MemLp (fun Y => (h.labelled r j W t X Y : ℂ)) 2 (configLaw g j)) :
    MemLp (boseKernel g h r j W t X) 2 (configLaw g j) := by
  have hs := memLp_finsetSum' (s := Finset.univ)
    (fun π _ => hrow.comp_measurePreserving (THW018.reindex_measurePreserving g j π))
  convert hs.const_mul (((Nat.factorial j : ℝ)⁻¹ : ℝ) : ℂ) using 1
  funext Y
  simp [boseKernel, Complex.ofReal_sum]

/-- Averaging a supported labelled row gives a member of the actual Bose carrier. -/
theorem boseKernel_mem_carrier (g : Geometry) (hg : geometryValid g)
    (h : HeatKernelData g) (r : ℝ) (j : ℕ) (W : Point → ℝ) (t : ℝ) (X : Config j)
    (hsupp : ∀ᵐ Y ∂configLaw g j,
      Y ∉ allowed g r j univ → h.labelled r j W t X Y = 0)
    (hr : MemLp (boseKernel g h r j W t X) 2 (configLaw g j)) :
    hr.toLp (boseKernel g h r j W t X) ∈ scalarCarrier g r j true := by
  rw [THW018.CarrierDensityStatement_holds g hg r j true]
  constructor
  · have hp (π : Equiv.Perm (Fin j)) : ∀ᵐ Y ∂configLaw g j,
        Y ∉ allowed g r j univ → h.labelled r j W t X (fun i => Y (π i)) = 0 := by
      filter_upwards [(THW018.reindex_measurePreserving g j π).quasiMeasurePreserving.ae
        hsupp] with Y hY
      intro hYout
      exact hY (fun hin => hYout ((THW018.allowed_reindex g r j π Y).mp hin))
    filter_upwards [hr.coeFn_toLp, ae_all_iff.mpr hp] with Y hY hperm
    intro hYout
    rw [hY]
    simp [boseKernel, fun π => hperm π hYout]
  · intro _ π
    filter_upwards [hr.coeFn_toLp,
      (THW018.reindex_measurePreserving g j π).quasiMeasurePreserving.ae_eq_comp
        hr.coeFn_toLp] with Y hY hp
    exact hp.trans ((boseKernel_permute_right g h r j W t X Y π).trans hY.symm)

end SFLean.Full.W.RESID324
