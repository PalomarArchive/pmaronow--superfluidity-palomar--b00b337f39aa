module

public import SFLean.Full.Thermal.Sandwich.OperatorAdapters

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SFLean.Full.W.SDX040

open SFLean.Full.Thermal.Sandwich

variable {H F E D : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]

theorem adjoint_isometry_apply (j : F →ₗᵢ[ℂ] D) (f : F) :
    j.toContinuousLinearMap.adjoint (j f) = f := by
  have h := congrArg (fun T : F →L[ℂ] F => T f) j.adjoint_comp_self
  simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    one_apply_eq_self] using h

theorem isometry_adjoint_of_mem_range (j : F →ₗᵢ[ℂ] D) {d : D}
    (hd : d ∈ Set.range j) : j (j.toContinuousLinearMap.adjoint d) = d := by
  obtain ⟨f, rfl⟩ := hd
  rw [adjoint_isometry_apply]

/-- Bounded intertwiners also intertwine operator exponentials. -/
theorem exp_intertwining (k : F →L[ℂ] D) (a : F →L[ℂ] F)
    (A : D →L[ℂ] D) (h : k.comp a = A.comp k) :
    k.comp (NormedSpace.exp a) = (NormedSpace.exp A).comp k := by
  have hp : ∀ (n : ℕ) (f : F), k ((a ^ n) f) = (A ^ n) (k f) := by
    intro n
    induction n with
    | zero => intro f; simp
    | succ n ih =>
        intro f
        simp only [pow_succ, mul_apply_eq_comp, ih]
        rw [show k (a f) = A (k f) from
          congrArg (fun T : F →L[ℂ] D => T f) h]
  ext f
  have hs := k.hasSum ((ContinuousLinearMap.apply ℂ F f).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) a))
  have ht := (ContinuousLinearMap.apply ℂ D (k f)).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A)
  change k (NormedSpace.exp a f) = NormedSpace.exp A (k f)
  exact (hs.congr_fun (fun n => by
    simp only [ContinuousLinearMap.apply_apply, map_smul, hp])).unique ht

theorem SymmetricColorRestrictionStatement_holds
    (i : H →ₗᵢ[ℂ] E) (j : F →ₗᵢ[ℂ] D)
    (V : E →L[ℂ] D) (U : E →ₗᵢ[ℂ] D) (A : D →L[ℂ] D) :
    SFLean.Full.Thermal.Sandwich.SymmetricColorRestrictionStatement i j V U A := by
  intro hA hV hU hArange
  let m : H →L[ℂ] F := j.toContinuousLinearMap.adjoint.comp
    (U.toContinuousLinearMap.comp i.toContinuousLinearMap)
  have hm (f : H) : j (m f) = U (i f) :=
    isometry_adjoint_of_mem_range j (hU f)
  let u : H →ₗᵢ[ℂ] F :=
    { m.toLinearMap with
      norm_map' := fun f => by
        change ‖m f‖ = ‖f‖
        rw [← j.norm_map (m f), hm, U.norm_map, i.norm_map] }
  have hu : j.toContinuousLinearMap.comp u.toContinuousLinearMap =
      U.toContinuousLinearMap.comp i.toContinuousLinearMap := by
    ext f
    exact hm f
  let a : F →L[ℂ] F := j.toContinuousLinearMap.adjoint.comp
    (A.comp j.toContinuousLinearMap)
  have ha : j.toContinuousLinearMap.comp a = A.comp j.toContinuousLinearMap := by
    ext f
    exact isometry_adjoint_of_mem_range j (hArange f)
  have has : a.IsSymmetric := by
    intro f g
    change inner ℂ (j.toContinuousLinearMap.adjoint (A (j f))) g =
      inner ℂ f (j.toContinuousLinearMap.adjoint (A (j g)))
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
    exact hA (j f) (j g)
  have he : j.toContinuousLinearMap.comp (multiplier a 1) =
      (multiplier A 1).comp j.toContinuousLinearMap := by
    simpa only [multiplier, Complex.ofReal_one, one_smul] using
      exp_intertwining j.toContinuousLinearMap a A ha
  refine ⟨(multiplier a 1).comp u.toContinuousLinearMap, u, a, has, ?_, hu, ha, rfl⟩
  calc
    j.toContinuousLinearMap.comp ((multiplier a 1).comp u.toContinuousLinearMap) =
        (j.toContinuousLinearMap.comp (multiplier a 1)).comp u.toContinuousLinearMap :=
      (ContinuousLinearMap.comp_assoc _ _ _).symm
    _ = ((multiplier A 1).comp j.toContinuousLinearMap).comp
        u.toContinuousLinearMap := by rw [he]
    _ = V.comp i.toContinuousLinearMap := by
      rw [ContinuousLinearMap.comp_assoc, hu, ← ContinuousLinearMap.comp_assoc, ← hV]

end SFLean.Full.W.SDX040
