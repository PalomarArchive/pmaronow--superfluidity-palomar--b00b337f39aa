module

public import SFLean.Full.Winding.KernelNodes

@[expose] public section

/-! Positive mass from the identity permutation and the zero lift sector. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.PATH023
open SFLean.Full.Defs.Paths SFLean.Full.Winding

theorem continuous_projectedPath (N : ℕ) (L : Length) :
    Continuous (projectedPath N L) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ContainerPath N × Time => projectConfiguration N L (p.1 p.2))
  unfold projectConfiguration project
  fun_prop

theorem project_representative (N : ℕ) (L : Length) (X : Configuration N L) :
    projectConfiguration N L (representative N L X) = X := by
  funext i c
  exact (QuotientAddGroup.equivIcoMod L.property 0).symm_apply_apply (X i c)

theorem endpointWeight_pos (N : ℕ) (β : Duration) (X Y : Start N) :
    0 < endpointWeight N β X Y := by
  apply pos_iff_ne_zero.mpr
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  apply ne_of_gt
  apply ENNReal.ofReal_pos.mpr
  unfold heatDensity
  exact mul_pos (Real.rpow_pos_of_pos
    (mul_pos (mul_pos (by norm_num) Real.pi_pos) β.property) _) (Real.exp_pos _)

theorem normalized_self_survival_pos
    (hdom : DomainMeasurableStatement) (hsmall : BridgeSmallBallStatement)
    (N : ℕ) (L : Length) (a : ℝ) (β : Duration) (X : Start N)
    (hX : projectConfiguration N L X ∈ allowed N L a) :
    0 < normalizedEuclideanBridge N β X X ((projectedPath N L) ⁻¹' survives N L a) := by
  have hopen : IsOpen ((projectedPath N L) ⁻¹' survives N L a) :=
    (hdom.1 N L a).2.preimage (continuous_projectedPath N L)
  have hconst : ContinuousMap.const Time X ∈ (projectedPath N L) ⁻¹' survives N L a :=
    fun _ => hX
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen _ hconst
  apply lt_of_lt_of_le (hsmall N β X ε hε)
  apply measure_mono
  intro x hx
  apply hball
  rw [Metric.mem_ball]
  apply (ContinuousMap.dist_lt_iff hε).2
  intro t
  apply (dist_pi_lt_iff hε).2
  intro i
  exact hx t i

theorem measurable_joint_selfPaths (N : ℕ) (β : Duration) :
    Measurable (fun p : Start N × (Direction N → Noise) =>
      euclideanPaths N β p.1 p.1 p.2) := by
  let F (p : Start N × (Direction N → C(Time, ℝ))) : ContainerPath N :=
    ⟨fun t i => WithLp.toLp 2 (fun c => p.1 i c +
      t.val * (p.1 i c - p.1 i c) + Real.sqrt (2 * β.val) * p.2 (i,c) t),
      by simp only [sub_self, mul_zero, add_zero]; fun_prop⟩
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : (Start N × (Direction N → C(Time, ℝ))) × Time =>
      fun i => WithLp.toLp 2 (fun c => p.1.1 i c +
        p.2.val * (p.1.1 i c - p.1.1 i c) + Real.sqrt (2 * β.val) * p.1.2 (i,c) p.2))
    simp only [sub_self, mul_zero, add_zero]
    fun_prop
  have hb : Measurable (fun p : Start N × (Direction N → Noise) =>
      fun d => bridge (p.2 d)) :=
    Measurable.of_eval fun d => measurable_bridge.comp
      ((measurable_pi_apply d).comp measurable_snd)
  exact hF.measurable.comp (measurable_fst.prodMk hb)

theorem exists_allowed_interior_representative
    (hdom : DomainMeasurableStatement) (N : ℕ) (L : Length) (a : ℝ)
    (hne : (allowed N L a).Nonempty) :
    ∃ X : Start N, projectConfiguration N L X ∈ allowed N L a ∧
      ∀ i c, X i c ∈ Ioo 0 L.val := by
  obtain ⟨Y, hY⟩ := hne
  let e : Start N ≃ₜ (Fin N → Fin 3 → ℝ) :=
    Homeomorph.piCongrRight (fun _ => PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ))
  let C : Set (Fin N → Fin 3 → ℝ) :=
    univ.pi (fun _ => univ.pi (fun _ => Ioo (0 : ℝ) L.val))
  have hc : e (representative N L Y) ∈ closure C := by
    simp only [C, closure_pi_set, closure_Ioo L.property.ne, mem_univ_pi]
    intro i c
    constructor
    · exact (QuotientAddGroup.equivIcoMod L.property 0 (Y i c)).property.1
    · change (QuotientAddGroup.equivIcoMod L.property 0 (Y i c)).val ≤ L.val
      have h := (QuotientAddGroup.equivIcoMod L.property 0 (Y i c)).property.2
      linarith
  have hp : Continuous (projectConfiguration N L) := by
    unfold projectConfiguration project
    fun_prop
  have ho : IsOpen (e.symm ⁻¹' (projectConfiguration N L ⁻¹' allowed N L a)) :=
    ((hdom.1 N L a).1.preimage hp).preimage e.symm.continuous
  have hm : e (representative N L Y) ∈
      e.symm ⁻¹' (projectConfiguration N L ⁻¹' allowed N L a) := by
    simpa only [mem_preimage, e.symm_apply_apply, project_representative] using hY
  obtain ⟨Z, hZ, hC⟩ := mem_closure_iff.mp hc _ ho hm
  exact ⟨e.symm Z, hZ, fun i c => hC i (mem_univ i) c (mem_univ c)⟩

theorem measurable_selfBridge (N : ℕ) (β : Duration) :
    Measurable (fun X : Start N => euclideanBridge N β X X) := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  let : IsProbabilityMeasure (independentNoise N) := by unfold independentNoise; infer_instance
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have hm : Measurable (fun X : Start N =>
      independentNoise N {ω | euclideanPaths N β X X ω ∈ s}) :=
    measurable_measure_prodMk_left ((measurable_joint_selfPaths N β) hs)
  have hw : Measurable (fun X : Start N => endpointWeight N β X X) := by
    simp only [endpointWeight, sub_self]
    exact measurable_const
  simp only [euclideanBridge, normalizedEuclideanBridge, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_euclideanPaths N β _ _) hs]
  exact hw.mul hm

theorem isOpen_cubeInterior (N : ℕ) (L : Length) :
    IsOpen {X : Start N | ∀ i c, X i c ∈ Ioo 0 L.val} := by
  have hc (i : Fin N) (c : Fin 3) : IsOpen {X : Start N | X i c ∈ Ioo 0 L.val} :=
    (isOpen_Ioo : IsOpen (Ioo (0 : ℝ) L.val)).preimage
      (by fun_prop : Continuous (fun X : Start N => X i c))
  simpa only [iInter_ofPred] using
    (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite (hc i))

theorem start_allowed_pos (hdom : DomainMeasurableStatement)
    (N : ℕ) (L : Length) (a : ℝ) (hne : (allowed N L a).Nonempty) :
    0 < startLaw N L (projectConfiguration N L ⁻¹' allowed N L a) := by
  let U : Set (Start N) := {X | projectConfiguration N L X ∈ allowed N L a ∧
    ∀ i c, X i c ∈ Ioo 0 L.val}
  have hp : Continuous (projectConfiguration N L) := by
    unfold projectConfiguration project
    fun_prop
  have ho : IsOpen U :=
    ((hdom.1 N L a).1.preimage hp).inter (isOpen_cubeInterior N L)
  have hn : U.Nonempty := exists_allowed_interior_representative hdom N L a hne
  let : Measure.IsOpenPosMeasure (configurationLebesgue N) := by
    unfold configurationLebesgue euclideanLebesgue
    infer_instance
  have hpos : 0 < configurationLebesgue N U := ho.measure_pos _ hn
  have hm : MeasurableSet (projectConfiguration N L ⁻¹' allowed N L a) :=
    ((hdom.1 N L a).1.preimage hp).measurableSet
  rw [startLaw, Measure.restrict_apply hm]
  exact hpos.trans_le (measure_mono (fun X hX =>
    ⟨hX.1, fun i c => ⟨(hX.2 i c).1.le, (hX.2 i c).2⟩⟩))

theorem identity_sector_survival_pos
    (hdom : DomainMeasurableStatement) (hsmall : BridgeSmallBallStatement)
    (N : ℕ) (L : Length) (a : ℝ) (β : Duration)
    (hne : (allowed N L a).Nonempty) :
    0 < sectorLaw N L β (Equiv.refl _) (0 : Sector N) {s | s.2 ∈ survives N L a} := by
  let π : Equiv.Perm (Fin N) := Equiv.refl _
  let f : ContainerPath N → Sample N L :=
    fun x => (⟨π, π.bijective⟩, projectedPath N L x)
  let q : Start N → Measure (Sample N L) := fun X => (euclideanBridge N β X X).map f
  let S : Set (Sample N L) := {s | s.2 ∈ survives N L a}
  have hs : MeasurableSet S := (hdom.1 N L a).2.measurableSet.preimage measurable_snd
  have hf : Measurable f := measurable_const.prodMk (continuous_projectedPath N L).measurable
  have hq : Measurable q := (Measure.measurable_map f hf).comp (measurable_selfBridge N β)
  have he (X : Start N) :
      liftedEndpoint N L (fun i => X ((Equiv.refl (Fin N)) i)) (0 : Sector N) = X := by
    ext i c
    simp [liftedEndpoint, integerVector]
  unfold sectorLaw
  simp_rw [he]
  change 0 < (startLaw N L).bind q S
  rw [Measure.bind_apply hs hq.aemeasurable]
  apply (lintegral_pos_iff_support ((Measure.measurable_coe hs).comp hq)).2
  apply (start_allowed_pos hdom N L a hne).trans_le
  apply measure_mono
  intro X hX
  change (euclideanBridge N β X X).map f S ≠ 0
  rw [Measure.map_apply hf hs, euclideanBridge, Measure.smul_apply, smul_eq_mul]
  exact mul_ne_zero (endpointWeight_pos N β X X).ne'
    (normalized_self_survival_pos hdom hsmall N L a β X hX).ne'

theorem NormalizerPositiveStatement_holds : SFLean.Full.Winding.NormalizerPositiveStatement := by
  intro hdom hsmall N L a β hstd
  have hp := identity_sector_survival_pos hdom hsmall N L a β hstd.2.2
  have hle : sectorLaw N L β (Equiv.refl _) (0 : Sector N) ≤
      Measure.sum (fun π : Equiv.Perm (Fin N) =>
        Measure.sum (fun k : Sector N => sectorLaw N L β π k)) :=
    (Measure.le_sum (fun k : Sector N => sectorLaw N L β (Equiv.refl _) k) 0).trans
      (Measure.le_sum (fun π : Equiv.Perm (Fin N) =>
        Measure.sum (fun k : Sector N => sectorLaw N L β π k)) (Equiv.refl _))
  unfold partition rawBose
  rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact mul_ne_zero (by simp) (hp.trans_le (hle _)).ne'

end SFLean.Full.W.PATH023
