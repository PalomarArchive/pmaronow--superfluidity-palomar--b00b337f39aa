module

public import SFLean.W.THX001.SpectralLower

@[expose] public section

noncomputable section

open Classical Set
open scoped Topology

namespace SFLean.Full.W.THX001

open SFLean.Full.Thermal.Energy

theorem minmax_lower_of_ordered_weak_eigenvectors
    {g : Geometry} {r : ℝ} {j : ℕ} {W : Point → ℝ}
    (hW : boundedField W) {a : ℕ → ℝ} {v : ℕ → Jet g j}
    (hv : Orthonormal ℂ (fun i => (v i).1))
    (hc : closure (Submodule.span ℂ (range (fun i => (v i).1)) : Set (Scalar g j)) =
      scalarCarrier g r j true)
    (ha : Monotone a) (he : ∀ i, weakEigenvector g r j W (a i) (v i)) (k : ℕ) :
    (a k : EReal) ≤ spectralLevel g r j W k := by
  unfold spectralLevel minmaxOn
  apply le_sInf
  rintro z ⟨E, hfd, hdim, hE, rfl⟩
  let _ := hfd
  obtain ⟨u, hu, hn, ht⟩ := exists_unit_tail E hE k hdim v
  have h := energy_lower_on_tail hW hv hc ha he k u (hE hu) ht
  have hbound : a k ≤ fieldEnergy W u := by
    simpa only [hn, one_pow, mul_one] using h
  exact (EReal.coe_le_coe_iff.mpr hbound).trans (le_sSup ⟨u, hu, hn, rfl⟩)

theorem MinmaxIdentificationStatement_holds (p : Parameters)
    (e : SpectralWitness p.geometry) :
    SFLean.Full.Thermal.Energy.MinmaxIdentificationStatement p e := by
  intro h j hj hne W hW k
  obtain ⟨ha, _, hv, hc, he⟩ := h j hj hne W hW
  exact le_antisymm
    (SFLean.Full.W.THW005.minmax_upper_of_ordered_weak_eigenvectors hW hv he ha k)
    (minmax_lower_of_ordered_weak_eigenvectors hW hv hc ha he k)

end SFLean.Full.W.THX001
