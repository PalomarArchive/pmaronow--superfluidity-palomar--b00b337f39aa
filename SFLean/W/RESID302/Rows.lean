module

public import SFLean.W.RESID302.Regularity
public import SFLean.W.RESID302.Carrier

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID302
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib
open SFLean.Full.Contrib.CFD23

theorem average_coe {I : Type*} [Fintype I] (g : Geometry) (j : ℕ)
    (ρ : I → Equiv.Perm (Fin j)) (c : ℂ) (f : Config j → ℂ)
    (hf : MemLp f 2 (configLaw g j)) :
    (c • ∑ π : I, THW079.permutationCLM g (ρ π) (hf.toLp f)) =ᵐ[configLaw g j]
      (fun Y => c * ∑ π : I, f (fun i => Y (ρ π i))) := by
  have hπ (π : I) : THW079.permutationCLM g (ρ π) (hf.toLp f) =ᵐ[configLaw g j]
      (fun Y => f (fun i => Y (ρ π i))) :=
    (hf.comp_measurePreserving (THW018.reindex_measurePreserving g j (ρ π))).coeFn_toLp
  filter_upwards [Lp.coeFn_smul c (∑ π : I, THW079.permutationCLM g (ρ π) (hf.toLp f)),
    Lp.coeFn_fun_finsetSum Finset.univ
      (fun π : I => THW079.permutationCLM g (ρ π) (hf.toLp f)), ae_all_iff.mpr hπ]
    with Y hsmul hsum hperm
  simp only [Pi.smul_apply, smul_eq_mul] at hsmul
  rw [hsmul, hsum]
  congr 1
  exact Finset.sum_congr rfl (fun π _ => hperm π)

theorem projectedRow_eq_oldAverage (p : Parameters) (h : HeatKernelData p.geometry)
    (n : ℕ) (W : Point → ℝ) (X : Config (n+1))
    (hL : MemLp (fun Y => (h.labelled (radius p) (n+1) W (p.T⁻¹/2) X Y : ℂ))
      2 (configLaw p.geometry (n+1)))
    (hP : MemLp (projectedHalfKernel p h n W false X) 2 (configLaw p.geometry (n+1))) :
    projectedRow p h n W false X = oldAverage p.geometry n (hL.toLp _) := by
  rw [projectedRow, dite_eq_left hP, oldAverage_apply]
  apply Lp.ext
  filter_upwards [hP.coeFn_toLp,
    average_coe p.geometry (n+1) (ARM.fixZero n) (Nat.factorial n : ℂ)⁻¹ _ hL]
    with Y h1 h2
  rw [h1, h2]
  simp [projectedHalfKernel]

theorem projectedRow_eq_fullAverage (p : Parameters) (h : HeatKernelData p.geometry)
    (n : ℕ) (W : Point → ℝ) (X : Config (n+1))
    (hL : MemLp (fun Y => (h.labelled (radius p) (n+1) W (p.T⁻¹/2) X Y : ℂ))
      2 (configLaw p.geometry (n+1)))
    (hP : MemLp (projectedHalfKernel p h n W true X) 2 (configLaw p.geometry (n+1))) :
    projectedRow p h n W true X = THW018.symmetrizeScalar p.geometry (n+1) (hL.toLp _) := by
  rw [projectedRow, dite_eq_left hP, THW018.symmetrizeScalar_apply]
  apply Lp.ext
  filter_upwards [hP.coeFn_toLp,
    average_coe p.geometry (n+1) (fun π : Equiv.Perm (Fin (n+1)) => π)
      (Fintype.card (Equiv.Perm (Fin (n+1))) : ℂ)⁻¹ _ hL] with Y h1 h2
  rw [h1]
  convert h2.symm using 1
  · simp [projectedHalfKernel, Fintype.card_perm]
  · rfl

theorem projectedRow_mem_carrier (q : SUPC.Job) (hp : parametersValid (CFD.energy q))
    (n : ℕ) (b : Bool) (W : Point → ℝ) (hW : boundedField W) (X : Config (n+1)) :
    projectedRow (CFD.energy q) (containerFieldKernel q) n W b X ∈
      projectedCarrier (CFD.energy q).geometry (radius (CFD.energy q)) n b := by
  have ht : 0 < (CFD.energy q).T⁻¹ / 2 := div_pos (inv_pos.mpr hp.2.2.2.1) (by norm_num)
  let hL := labelled_memLp q hp (radius (CFD.energy q)) (n+1) W hW _ ht X
  have hc : hL.toLp _ ∈ scalarCarrier (CFD.energy q).geometry (radius (CFD.energy q))
      (n+1) false := by
    apply THW018.container_labelled_density _ hp.1
    filter_upwards [hL.coeFn_toLp] with Y hY
    intro hout
    rw [hY, labelled_zero_right q _ (n+1) W _ X Y hout, Complex.ofReal_zero]
  cases b
  · rw [projectedRow_eq_oldAverage _ _ _ _ _ hL (projected_memLp q hp n false W hW X)]
    exact oldAverage_carrier _ _ _ hc
  · rw [projectedRow_eq_fullAverage _ _ _ _ _ hL (projected_memLp q hp n true W hW X)]
    exact fullAverage_carrier _ _ _ hc

theorem ProjectedRowsStatement_holds : SFLean.Full.Contrib.CFD23.ProjectedRowsStatement := by
  intro q hp n _hn _hne b W hW
  exact ⟨projected_memLp q hp n b W hW,
    Eventually.of_forall (projectedRow_mem_carrier q hp n b W hW)⟩

end SFLean.Full.W.RESID302
