module

public import SFLean.Full.Contrib.ARM.Dict
public import SFLean.W.NIX014.Fourier
public import SFLean.W.OPW033.Enumeration
public import SFLean.W.OPW036.TorusHeatMajorant
public import SFLean.Full.Operators.Fix.Reuse.OPW043.MinmaxComparison
public import SFLean.W.THX001.FormBounds

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.ARM04
open SFLean.Full.Thermal.Energy

theorem transported_mem {j : ℕ} {L : OAI.HardSphere.Length} {r : ℝ}
    {u : Jet (.torus L) j} (hu : u ∈ formDomain (.torus L) r j univ true) :
    SFLean.Full.W.THW003.jetTransport j L u ∈ OAI.HardSphere.dirichletDomain j L r := by
  rw [← SFLean.Full.W.THW003.jetTransport_formDomain]
  exact ⟨u, bosonicDomain_subset_labelled (.torus L) r j univ hu, rfl⟩

theorem field_free_level (j : ℕ) (L : OAI.HardSphere.Length) (r : ℝ)
    (W : Point → ℝ) (M : ℝ) (hW : boundedField W) (hM : ∀ x, W x ≤ M)
    (e : ℕ ≃ (Direction j → ℤ))
    (he : Monotone (fun k => SFLean.Full.Operators.freeTorusEnergy j L (e k))) (k : ℕ) :
    ((SFLean.Full.Operators.freeTorusEnergy j L (e k) - (j : ℝ)*M : ℝ) : EReal) ≤
      spectralLevel (.torus L) r j W k := by
  let s : Jet (.torus L) j →ₗ[ℂ] Scalar (.torus L) j := LinearMap.fst ℂ _ _
  let F : Jet (.torus L) j →ₗ[ℂ] (Fin k → ℂ) := LinearMap.pi fun i =>
    (innerSL ℂ (SFLean.Full.W.NIX014.fourierBasis j L (e i.val))).toLinearMap.comp
      ((SFLean.Full.W.THW003.scalarTransport j L).toLinearMap.comp s)
  apply SFLean.Full.Operators.Fix.Reuse.OPW043.minmax_ge_of_finite_coordinates
    s (formDomain (.torus L) r j univ true) (fieldEnergy W) k
    (SFLean.Full.Operators.freeTorusEnergy j L (e k) - (j : ℝ)*M) F
    (SFLean.Full.W.THX001.form_scalar_injOn (.torus L) r j univ true)
  intro u hu hz
  have hz' : ∀ i : Fin k, inner ℂ (SFLean.Full.W.NIX014.fourierBasis j L (e i.val))
      (SFLean.Full.W.THW003.jetTransport j L u).1 = 0 := by
    intro i
    exact congrFun hz i
  have ht := SFLean.Full.W.NIX014.fourier_tail_lower (transported_mem hu) e he k hz'
  have ht' : SFLean.Full.Operators.freeTorusEnergy j L (e k) * ‖u.1‖^2 ≤ kinetic u := by
    change SFLean.Full.Operators.freeTorusEnergy j L (e k) *
      ‖(SFLean.Full.W.THW003.jetTransport j L u).1‖^2 ≤
      OAI.HardSphere.energy (SFLean.Full.W.THW003.jetTransport j L u) at ht
    rw [SFLean.Full.W.THW003.jetTransport_scalar,
      SFLean.Full.W.THW003.jetTransport_energy, LinearIsometryEquiv.norm_map] at ht
    exact ht
  have hp := SFLean.Full.W.THX001.potential_le hW hM u
  change (SFLean.Full.Operators.freeTorusEnergy j L (e k) - (j : ℝ)*M) * ‖u.1‖^2 ≤
    kinetic u - potential W u
  nlinarith

theorem heatWeight_le_exp {T c : ℝ} {E : EReal} (hT : 0 < T) (hE : (c : EReal) ≤ E) :
    heatWeight T E ≤ ENNReal.ofReal (Real.exp (-c/T)) := by
  have he : heatWeight T E = SFLean.Full.Operators.heatWeight T⁻¹ E := by
    simp only [heatWeight, SFLean.Full.Operators.heatWeight, div_eq_mul_inv,
      mul_neg, mul_comm]
  rw [he]
  simpa only [div_eq_mul_inv, mul_comm, neg_mul, mul_neg] using
    SFLean.Full.W.OPW036.heatWeight_le_of_coe_le (inv_nonneg.mpr hT.le) hE

theorem partition_le_free (p : Parameters) (L : OAI.HardSphere.Length)
    (hg : p.geometry = .torus L) (hT : 0 < p.T) (j : ℕ) (hj : 0 < j)
    (W : Point → ℝ) (M : ℝ) (hW : boundedField W) (hM : ∀ x, W x ≤ M) :
    partition p j W ≤ ENNReal.ofReal (Real.exp ((j : ℝ)*M/p.T)) *
      SFLean.Full.Operators.freeTorusHeat j L p.T⁻¹ := by
  obtain ⟨e, he⟩ := SFLean.Full.W.OPW033.FreeTorusEnumerationStatement_holds j hj L
  simp only [partition, ite_eq_right (Nat.ne_of_gt hj), hg]
  calc
    (∑' k, heatWeight p.T (spectralLevel (.torus L) (radius p) j W k)) ≤
        ∑' k, ENNReal.ofReal (Real.exp ((j : ℝ)*M/p.T)) *
          ENNReal.ofReal (Real.exp (-p.T⁻¹ * SFLean.Full.Operators.freeTorusEnergy j L (e k))) := by
      apply ENNReal.tsum_le_tsum
      intro k
      calc
        _ ≤ ENNReal.ofReal (Real.exp
            (-(SFLean.Full.Operators.freeTorusEnergy j L (e k) - (j : ℝ)*M)/p.T)) :=
          heatWeight_le_exp hT (field_free_level j L (radius p) W M hW hM e he k)
        _ = _ := by
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
          congr 2
          ring
    _ = ENNReal.ofReal (Real.exp ((j : ℝ)*M/p.T)) *
        SFLean.Full.Operators.freeTorusHeat j L p.T⁻¹ := by
      rw [ENNReal.tsum_mul_left]
      congr 1
      exact e.tsum_eq (fun k => ENNReal.ofReal
        (Real.exp (-p.T⁻¹ * SFLean.Full.Operators.freeTorusEnergy j L k)))

end SFLean.Full.W.ARM04
