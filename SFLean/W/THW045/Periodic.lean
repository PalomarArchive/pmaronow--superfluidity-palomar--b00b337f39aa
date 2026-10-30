module

public import SFLean.W.THW045.Grid
public import Mathlib.Analysis.Calculus.FDeriv.Add

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW045

open SFLean.Full.Thermal.Energy

theorem project_eq_translate {j : ℕ} (L : OAI.HardSphere.Length) (X Y : Config j)
    (h : OAI.HardSphere.project j L X = OAI.HardSphere.project j L Y) :
    ∃ z : Fin j → Fin 3 → ℤ, X = fun i c => Y i c + L.val * (z i c : ℝ) := by
  have hz (i : Fin j) (c : Fin 3) : ∃ n : ℤ, (n : ℝ) * L.val = X i c - Y i c := by
    have he : ((X i c - Y i c : ℝ) : AddCircle L.val) = 0 := by
      rw [QuotientAddGroup.mk_sub]
      exact sub_eq_zero.mpr (congrFun (congrFun h i) c)
    simpa only [zsmul_eq_mul] using (AddCircle.coe_eq_zero_iff L.val).mp he
  choose z hz using hz
  refine ⟨z, ?_⟩
  ext i c
  have he := hz i c
  linarith

theorem periodic_eq_representative {E : Type*} {j : ℕ}
    (L : OAI.HardSphere.Length) (f : Config j → E)
    (hf : ∀ (z : Fin j → Fin 3 → ℤ) X,
      f (fun i c => X i c + L.val * (z i c : ℝ)) = f X) (X : Config j) :
    f (OAI.HardSphere.representative j L (OAI.HardSphere.project j L X)) = f X := by
  obtain ⟨z, hz⟩ := project_eq_translate L X
    (OAI.HardSphere.representative j L (OAI.HardSphere.project j L X))
    (OAI.HardSphere.project_representative j L (OAI.HardSphere.project j L X)).symm
  nth_rw 2 [hz]
  exact (hf z _).symm

theorem measurable_representative (j : ℕ) (L : OAI.HardSphere.Length) :
    Measurable (OAI.HardSphere.representative j L) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro c
  exact (measurable_subtype_coe.comp
    (AddCircle.measurableEquivIco L.val 0).measurable).comp
      ((measurable_pi_apply c).comp (measurable_pi_apply i))

theorem project_preserving_cube (j : ℕ) (L : OAI.HardSphere.Length) (c : Point) :
    MeasurePreserving (OAI.HardSphere.project j L) (cubeLaw j c L.val)
      (volume : Measure (OAI.HardSphere.Configuration j L)) := by
  have hp (q : Fin 3) :
      MeasurePreserving (fun x : ℝ => (x : AddCircle L.val))
        (realLaw.restrict (Icc (c q) (c q + L.val)))
        (volume : Measure (AddCircle L.val)) := by
    rw [realLaw_eq_lebesgue]
    simpa only [restrict_Ioc_eq_restrict_Icc] using AddCircle.measurePreserving_mk L.val (c q)
  unfold cubeLaw
  simp_rw [cube_restrict_eq_pi, realLaw_eq_lebesgue] at *
  exact measurePreserving_pi _ _ (fun _ => measurePreserving_pi _ _ hp)

theorem project_preserving_torus (j : ℕ) (L : OAI.HardSphere.Length) :
    MeasurePreserving (OAI.HardSphere.project j L) (configLaw (.torus L) j)
      (volume : Measure (OAI.HardSphere.Configuration j L)) := by
  have hp : MeasurePreserving (fun x : ℝ => (x : AddCircle L.val))
      (realLaw.restrict (Ico 0 L.val)) (volume : Measure (AddCircle L.val)) := by
    rw [realLaw_eq_lebesgue, restrict_Ico_eq_restrict_Ioc]
    simpa only [zero_add] using AddCircle.measurePreserving_mk L.val 0
  unfold configLaw pointLaw
  rw [realLaw_eq_lebesgue] at *
  exact measurePreserving_pi _ _ (fun _ => measurePreserving_pi _ _ (fun _ => hp))

theorem lintegral_periodic_cube (j : ℕ) (L : OAI.HardSphere.Length) (c : Point)
    (f : Config j → ℝ≥0∞) (hm : Measurable f)
    (hf : ∀ (z : Fin j → Fin 3 → ℤ) X,
      f (fun i q => X i q + L.val * (z i q : ℝ)) = f X) :
    (∫⁻ X, f X ∂cubeLaw j c L.val) = ∫⁻ X, f X ∂configLaw (.torus L) j := by
  have hdesc : (fun X => f (OAI.HardSphere.representative j L
      (OAI.HardSphere.project j L X))) = f := funext (periodic_eq_representative L f hf)
  have hmeas := hm.comp (measurable_representative j L)
  have h₁ := (project_preserving_cube j L c).lintegral_comp hmeas
  have h₂ := (project_preserving_torus j L).lintegral_comp hmeas
  simpa only [Function.comp_def, hdesc] using h₁.trans h₂.symm

theorem periodic_derivative {j : ℕ} (L : OAI.HardSphere.Length) {f : Config j → ℂ}
    (hf : periodic (.torus L) j f) (p : Direction j)
    (z : Fin j → Fin 3 → ℤ) (X : Config j) :
    derivative j f p (fun i c => X i c + L.val * (z i c : ℝ)) = derivative j f p X := by
  have he : (fun Y : Config j => f (Y + fun i c => L.val * (z i c : ℝ))) = f :=
    funext (hf z)
  have hd := congrArg (fun F : Config j → ℂ => fderiv ℝ F X) he
  rw [fderiv_comp_add_right] at hd
  exact congrArg (fun A => A (Pi.single p.1 (Pi.single p.2 1))) hd

theorem periodic_cellIndex {K : ℕ} (L : OAI.HardSphere.Length) (hL : L.val = (K : ℝ))
    (z : Fin 3 → ℤ) (x : Point) :
    cellIndex (.torus L) (fun c => x c + L.val * (z c : ℝ)) = cellIndex (.torus L) x := by
  ext c
  change ⌊x c + L.val * (z c : ℝ) + 1 / 2⌋ % ⌊L.val⌋ = ⌊x c + 1 / 2⌋ % ⌊L.val⌋
  rw [hL]
  have he : x c + (K : ℝ) * (z c : ℝ) + 1 / 2 =
      (x c + 1 / 2) + (((K : ℤ) * z c : ℤ) : ℝ) := by push_cast; ring
  rw [he, Int.floor_add_intCast, Int.floor_natCast, Int.add_emod]
  simp

theorem periodic_pairCount {K : ℕ} (L : OAI.HardSphere.Length) (hL : L.val = (K : ℝ))
    {j : ℕ} (I : Finset (Fin j)) (z : Fin j → Fin 3 → ℤ) (X : Config j) :
    pairCount (.torus L) I (fun i c => X i c + L.val * (z i c : ℝ)) =
      pairCount (.torus L) I X := by
  unfold pairCount cellCount
  simp only [periodic_cellIndex L hL]

end SFLean.Full.W.THW045
