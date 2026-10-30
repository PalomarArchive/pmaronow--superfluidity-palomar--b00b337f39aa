module

public import SFLean.Full.Torus.UpstreamContracts
public import SFLean.W.SLW027.SlotRelabel

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.LTX083
open SFLean.Full.Defs.Paths SFLean.Full.Torus

/-- The slab kernel mass is the literal symmetric killed kernel. -/
theorem torus_kernelMass_eq (N : ℕ) (L : Length) (a : ℝ) (δ : Duration)
    (X Y : Configuration N L) :
    SFLean.Full.Slabs.kernelMass (SFLean.Full.Slabs.torusGas N L a) δ (X,Y) =
      symmetrizedKernel N L a δ X Y := by
  rw [SFLean.Full.W.SLW027.rawSlab_mass]
  rfl

/-- Averaging terminal-slot labels gives the unlabelled path marginal. -/
theorem normalized_rawSlab_path (p : SlabParams) :
    ((p.N.factorial : ℝ≥0∞)⁻¹ • rawSlab p).map (fun z => z.2.2) =
      (torusLebesgue p.N (side p)).bind (fun X =>
        (torusLebesgue p.N (side p)).bind (fun Y =>
          symmetrizedKernel p.N (side p) (r p) (restDuration p) Y X •
            (torusBridge p.N (side p) (slabDuration p)
              (representative p.N (side p) X)
              (representative p.N (side p) Y)).restrict (survives p.N (side p) (r p)))) := by
  let G := SFLean.Full.Slabs.torusGas p.N (side p) (r p)
  let μ := torusLebesgue p.N (side p)
  let : SigmaFinite euclideanLebesgue := by unfold euclideanLebesgue; infer_instance
  let : SigmaFinite (configurationLebesgue p.N) := by unfold configurationLebesgue; infer_instance
  let : SFinite μ := by unfold μ torusLebesgue startLaw; infer_instance
  have hS := (SFLean.Full.W.SLW027.survives_open p.N (side p) (r p)).measurableSet
  let Kδ := SFLean.Full.W.SLW027.torusKernel p.N (side p) (slabDuration p)
  let Ks := SFLean.Full.W.SLW027.torusKernel p.N (side p) (restDuration p)
  let : ProbabilityTheory.IsSFiniteKernel Kδ :=
    SFLean.Full.W.SLW027.torusKernel_sfinite p.N (side p) (slabDuration p)
  let : ProbabilityTheory.IsSFiniteKernel Ks :=
    SFLean.Full.W.SLW027.torusKernel_sfinite p.N (side p) (restDuration p)
  let B := Kδ.restrict hS
  let : ProbabilityTheory.IsSFiniteKernel B := by dsimp [B]; infer_instance
  have hB (c : Cuts p) : B c =
      (torusBridge p.N (side p) (slabDuration p)
        (representative p.N (side p) c.1) (representative p.N (side p) c.2)).restrict
          (survives p.N (side p) (r p)) := by
    dsimp only [B]
    rw [ProbabilityTheory.Kernel.restrict_apply, SFLean.Full.W.SLW027.torusKernel_apply]
  let Rs := SFLean.Full.W.SLW027.rawKernel G Ks hS
  have hRs (c : Cuts p) : Rs c = SFLean.Full.Slabs.rawSlab G (restDuration p) c :=
    SFLean.Full.W.SLW027.rawKernel_apply G (restDuration p) Ks
      (SFLean.Full.W.SLW027.torusKernel_apply p.N (side p) (restDuration p)) hS c
  let w := SFLean.Full.Slabs.kernelMass G (restDuration p)
  have hw : Measurable w := by
    change Measurable (fun c => SFLean.Full.Slabs.rawSlab G (restDuration p) c univ)
    simpa only [hRs] using Rs.measurable_coe MeasurableSet.univ
  have hw_eq (c : Cuts p) : w c =
      symmetrizedKernel p.N (side p) (r p) (restDuration p) c.1 c.2 :=
    torus_kernelMass_eq p.N (side p) (r p) (restDuration p) c.1 c.2
  let F (π : Equiv.Perm (Row p)) (c : Cuts p) : Measure (SlabSample p) :=
    w (c.2,c.1) • (B (c.1, fun i => c.2 (π i))).map
      (fun x => (c, ((⟨π, π.bijective⟩ : PermCode p.N), x)))
  have hF (π : Equiv.Perm (Row p)) : Measurable (F π) := by
    apply SFLean.Full.W.SLW027.measure_family_smul (hw.comp measurable_swap)
    exact SFLean.Full.W.SLW027.kernel_map_parameter
      (B.comap (fun c : Cuts p => (c.1, fun i => c.2 (π i))) (by fun_prop))
      (fun z => (z.1, ((⟨π, π.bijective⟩ : PermCode p.N), z.2))) (by fun_prop)
  have hraw : rawSlab p = Measure.sum (fun π => (μ.prod μ).bind (F π)) := by
    unfold rawSlab
    congr 1
    funext π
    congr 1
    funext c
    dsimp only [F]
    rw [hw_eq, hB]
  let H (c : Cuts p) := w (c.2,c.1) • B c
  have hH : Measurable H :=
    SFLean.Full.W.SLW027.measure_family_smul (hw.comp measurable_swap) B.measurable
  have hpath : Measurable (fun z : SlabSample p => z.2.2) :=
    measurable_snd.comp measurable_snd
  ext E hE
  have hpre := hE.preimage hpath
  have hterm (π : Equiv.Perm (Row p)) : Measurable (fun c : Cuts p =>
      w (c.2,c.1) * B (c.1, fun i => c.2 (π i)) E) :=
    (hw.comp measurable_swap).mul ((B.measurable_coe hE).comp (by fun_prop))
  have hrawE : rawSlab p ((fun z : SlabSample p => z.2.2) ⁻¹' E) =
      ∑ π : Equiv.Perm (Row p), ∫⁻ c, w (c.2,c.1) *
        B (c.1, fun i => c.2 (π i)) E ∂μ.prod μ := by
    rw [hraw, Measure.sum_apply _ hpre, tsum_fintype]
    apply Finset.sum_congr rfl
    intro π _
    rw [Measure.bind_apply hpre (hF π).aemeasurable]
    apply lintegral_congr
    intro c
    dsimp only [F]
    rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply (by fun_prop) hpre]
    rfl
  calc
    _ = (p.N.factorial : ℝ≥0∞)⁻¹ *
        ∑ π : Equiv.Perm (Row p), ∫⁻ c, w (c.2,c.1) *
          B (c.1, fun i => c.2 (π i)) E ∂μ.prod μ := by
      rw [Measure.map_apply hpath hE, Measure.smul_apply, smul_eq_mul, hrawE]
    _ = ∫⁻ c, w (c.2,c.1) * ((p.N.factorial : ℝ≥0∞)⁻¹ *
        ∑ π : Equiv.Perm (Row p), B (c.1, fun i => c.2 (π i)) E) ∂μ.prod μ := by
      rw [← lintegral_finsetSum _ (fun π _ => hterm π),
        ← lintegral_const_mul _ (Finset.measurable_sum _ (fun π _ => hterm π))]
      apply lintegral_congr
      intro c
      rw [← Finset.mul_sum]
      ac_rfl
    _ = ∫⁻ Y, ∫⁻ Z, w (Z,Y) * B (Y,Z) E ∂μ ∂μ := by
      exact SFLean.Full.W.SLW027.slot_sum_integral μ B w hw
        (SFLean.Full.W.SLW027.torusLebesgue_permute (side p))
        (fun Y Z π => SFLean.Full.W.SLW027.kernelMass_first_permute G (restDuration p)
          (SFLean.Full.W.SLW027.torus_killed_permute (side p) (r p) (restDuration p)) Y Z π) E hE
    _ = (μ.bind (fun Y => μ.bind (fun Z => H (Y,Z)))) E := by
      simpa only [H, Measure.smul_apply, smul_eq_mul] using
        (SFLean.Full.W.SLW027.double_bind_apply μ H hH E hE).symm
    _ = _ := by
      congr 1
      congr 1
      funext Y
      congr 1
      funext Z
      dsimp only [H]
      rw [hw_eq, hB]

/-- Identify the normalized ordinary-slab path marginal with the public slab. -/
theorem SpecSlabMarginalStatement_holds : SFLean.Full.Torus.SpecSlabMarginalStatement := by
  intro p h
  have hpath : Measurable (fun z : SlabSample p => z.2.2) :=
    measurable_snd.comp measurable_snd
  have hn : ((p.N.factorial : ℝ≥0∞) * partition p.N (side p) (r p) p.β)⁻¹ =
      (partition p.N (side p) (r p) p.β)⁻¹ * (p.N.factorial : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.mul_inv (Or.inl (by exact_mod_cast Nat.factorial_ne_zero p.N))
      (Or.inl (by simp))]
    exact mul_comm _ _
  have hrest : restDuration p = SFLean.Full.Challenge.Stiffness.remainderTime p.β p.t h := by
    unfold restDuration
    rw [dite_eq_left (sub_pos.mpr h)]
    rfl
  have htwice : slabDuration p = SFLean.Full.Challenge.Stiffness.twice p.t := rfl
  rw [ordinarySlab, hn, ← smul_smul, Measure.map_smul _ hpath.aemeasurable,
    normalized_rawSlab_path]
  unfold SFLean.Full.Challenge.Stiffness.torusSlab
  rw [hrest, htwice]
  rfl

end SFLean.Full.W.LTX083
