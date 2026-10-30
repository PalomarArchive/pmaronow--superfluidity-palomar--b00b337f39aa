module

public import SFLean.Full.Contrib.ARM.Insertion
public import SFLean.W.THW005.FormDomain
public import SFLean.W.THW005.FormPair
public import SFLean.W.THW021.ScalarInjectivity
public import SFLean.W.THW025.RetainedMarginal

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.ARM24
open SFLean.Full.Thermal.Energy

theorem boundedField_zero : boundedField (fun _ : Point => (0 : ℝ)) :=
  ⟨measurable_const, 0, le_rfl, fun _ => ⟨le_rfl, le_rfl⟩⟩

theorem energy_of_weak {g : Geometry} {j : ℕ} {W : Point → ℝ}
    {u : Jet g j} {e : ℝ} (hnorm : ‖u.1‖ = 1)
    (hweak : formPair W u u = (e : ℂ) * inner ℂ u.1 u.1) :
    fieldEnergy W u = e := by
  exact Complex.ofReal_injective (by
    simpa [SFLean.Full.W.THW005.formPair_self, inner_self_eq_norm_sq_to_K, hnorm] using hweak)

theorem distinguished_mem {g : Geometry} {r : ℝ} {n : ℕ} {u : Jet g (n+1)}
    (hu : u ∈ formDomain g r (n+1) univ false)
    (hsym : oldSymmetric g (n+1) u.1) : u ∈ distinguishedDomain g r n := by
  refine ⟨hu, ?_⟩
  intro π
  simpa only [Fin.cast_refl, Function.comp_id] using hsym n rfl π

theorem domain_zero_of_empty {g : Geometry} {r : ℝ} {j : ℕ}
    (hempty : ¬ nonzeroSector g r j) {u : Jet g j}
    (hu : u ∈ formDomain g r j univ true) : u = 0 := by
  have hs : u.1 = 0 := by
    by_contra hne
    apply hempty
    refine ⟨(‖u.1‖⁻¹ : ℂ) • u,
      (SFLean.Full.W.THW005.domainSubmodule g r j univ true).smul_mem _ hu, ?_⟩
    simp [Prod.smul_fst, norm_smul, Complex.norm_real,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  apply Prod.ext hs
  exact SFLean.Full.W.THW021.form_derivative_zero_of_scalar_zero g r j univ true u hu hs

theorem partition_zero_of_empty (p : Parameters) {j : ℕ} (hj : j ≠ 0)
    (hempty : ¬ nonzeroSector p.geometry (radius p) j) (W : Point → ℝ) :
    partition p j W = 0 := by
  have hlevel (k : ℕ) : spectralLevel p.geometry (radius p) j W k = ⊤ := by
    unfold spectralLevel minmaxOn
    have hset : {e | ∃ S : Submodule ℂ (Jet p.geometry j),
        FiniteDimensional ℂ S ∧ Module.finrank ℂ S = k+1 ∧
        (S : Set (Jet p.geometry j)) ⊆ formDomain p.geometry (radius p) j univ true ∧
        e = levelSup (fieldEnergy W) S} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro e ⟨S, _, hdim, hsub, _⟩
      have hbot : S = ⊥ := by
        apply le_antisymm _ bot_le
        intro u hu
        simpa only [Submodule.mem_bot] using domain_zero_of_empty hempty (hsub hu)
      subst S
      simp at hdim
    rw [hset, sInf_empty]
  simp [partition, hj, hlevel, heatWeight]

end SFLean.Full.W.ARM24
