module

public import SFLean.Full.Contrib.CFD.Dict
public import SFLean.W.AFD15.GibbsVariation

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CFD15
open SFLean.Full.Thermal.Energy

/-- Finite orthonormal form families are bounded by the native minmax heat sum. -/
theorem finite_heat_sum_le_partition
    {p : Parameters} (hT : 0 < p.T) {j : ℕ} (hj : 0 < j)
    {W : Point → ℝ} (hW : boundedField W)
    {I : Type*} [Fintype I] (v : I → Jet p.geometry j)
    (hv : ∀ i, v i ∈ formDomain p.geometry (radius p) j univ true)
    (ho : Orthonormal ℂ (fun i => (v i).1)) :
    (∑ i, ENNReal.ofReal (Real.exp (-fieldEnergy W (v i) / p.T))) ≤
      partition p j W := by
  classical
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  have h := AFD15.native_finite_heat_trace hW p.T hT
    (fun i => v (e i)) (fun i => hv (e i)) (ho.comp e e.injective)
  rw [e.sum_comp (fun i => ENNReal.ofReal (Real.exp (-fieldEnergy W (v i) / p.T)))] at h
  simpa only [partition, ite_eq_right (Nat.ne_of_gt hj)] using h

/-- Restrict the state's supported orthonormal family to each finite subset. -/
theorem state_heat_sum_le_partition
    {p : Parameters} (hT : 0 < p.T) {j : ℕ} (hj : 0 < j)
    {W : Point → ℝ} (hW : boundedField W) {σ : State p.geometry j}
    (hσ : stateValid (radius p) univ σ) :
    (∑' i : {i : ℕ // 0 < σ.weight i},
      ENNReal.ofReal (Real.exp (-fieldEnergy W (σ.vector i.val) / p.T))) ≤
      partition p j W := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  have h := finite_heat_sum_le_partition hT hj hW
    (fun i : s => σ.vector i.val.val)
    (fun i => (hσ.2.2.1 i.val.val i.val.property).1)
    ((THW062.positive_spectral_vectors_orthonormal
      (THW062.spectralStateValid_of_stateValid hσ)).comp
        (fun i : s => i.val) Subtype.val_injective)
  rw [← Finset.sum_coe_sort s (fun i =>
    ENNReal.ofReal (Real.exp (-fieldEnergy W (σ.vector i.val) / p.T)))]
  exact h

theorem GibbsVariationStatement_holds :
    SFLean.Full.Contrib.CFD.GibbsVariationStatement := by
  intro p hp
  apply AFD15.gibbs_variation_of_state_heat p hp.2.2.2.1
  intro j hj W hW σ hσ
  exact state_heat_sum_le_partition hp.2.2.2.1 hj hW hσ

end SFLean.Full.W.CFD15
