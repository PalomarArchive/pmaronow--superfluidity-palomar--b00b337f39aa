module

public import SFLean.Full.Contrib.ACAL.Energy
public import SFLean.W.THW021.ScalarInjectivity

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.DEDUP12
open SFLean.Full.Thermal.Energy

theorem smoothCore_one (g : Geometry) (r : ℝ) (O : Set Point) :
    smoothCore g r 1 O true = smoothCore g r 1 O false := by
  ext u
  constructor
  · rintro ⟨f, hf, hp, hc, hs, _, hLp, hd, hu⟩
    exact ⟨f, hf, hp, hc, hs, by simp, hLp, hd, hu⟩
  · rintro ⟨f, hf, hp, hc, hs, _, hLp, hd, hu⟩
    refine ⟨f, hf, hp, hc, hs, ?_, hLp, hd, hu⟩
    intro _ π X
    apply congrArg f
    funext i
    exact congrArg X (Subsingleton.elim _ _)

theorem formDomain_one (g : Geometry) (r : ℝ) (O : Set Point) :
    formDomain g r 1 O true = formDomain g r 1 O false := by
  simp only [formDomain, smoothCore_one]

theorem distinguishedDomain_zero (g : Geometry) (r : ℝ) :
    distinguishedDomain g r 0 = formDomain g r 1 univ true := by
  ext u
  constructor
  · intro hu
    rw [formDomain_one]
    exact hu.1
  · intro hu
    refine ⟨?_, ?_⟩
    · rwa [← formDomain_one]
    · intro π
      apply ae_of_all
      intro X
      apply congrArg u.1
      funext i
      exact Fin.cases rfl (fun k => Fin.elim0 k) i

theorem distinguishedPartition_one (p : Parameters) (W : Point → ℝ) :
    distinguishedPartition p 1 W = partition p 1 W := by
  simp [distinguishedPartition, partition, spectralLevel, distinguishedDomain_zero]

theorem positivePermutation_one (p : Parameters) (W : Point → ℝ)
    (f : FrameData p.geometry 1) : PositivePermutationStatement p 1 W f := by
  simpa only [PositivePermutationStatement, distinguishedPartition_one,
    Nat.cast_one, one_mul] using (le_rfl : partition p 1 W ≤ partition p 1 W)

theorem minmaxOn_eq_top_of_zero_domain {g : Geometry} {j : ℕ}
    (D : Set (Jet g j)) (q : Jet g j → ℝ)
    (hD : ∀ u ∈ D, u = 0) (k : ℕ) : minmaxOn D q k = ⊤ := by
  unfold minmaxOn
  have hs : {e | ∃ E : Submodule ℂ (Jet g j), FiniteDimensional ℂ E ∧
      Module.finrank ℂ E = k+1 ∧ (E : Set (Jet g j)) ⊆ D ∧ e = levelSup q E} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro e ⟨E, _, hdim, hsub, _⟩
    have hbot : E = ⊥ := by
      apply le_antisymm _ bot_le
      intro u hu
      simpa only [Submodule.mem_bot] using hD u (hsub hu)
    subst E
    simp at hdim
  rw [hs, sInf_empty]

theorem formDomain_zero_of_allowed_empty (g : Geometry) (r : ℝ) (j : ℕ)
    (hempty : allowed g r j univ = ∅) (b : Bool) (u : Jet g j)
    (hu : u ∈ formDomain g r j univ b) : u = 0 := by
  have hz : u.1 = 0 := by
    apply closure_minimal (t := {v : Jet g j | v.1 = 0}) ?_
      (isClosed_eq continuous_fst continuous_const) hu
    rintro v ⟨f, _, _, _, hs, _, hLp, _, rfl⟩
    have hf : f = 0 := tsupport_eq_empty_iff.mp (by
      apply subset_empty_iff.mp
      exact hempty ▸ hs)
    subst f
    exact hLp.toLp_zero
  apply Prod.ext hz
  exact SFLean.Full.W.THW021.form_derivative_zero_of_scalar_zero g r j univ b u hu hz

theorem positivePermutation_of_allowed_empty (p : Parameters) (j : ℕ)
    (hj : 1 ≤ j) (W : Point → ℝ) (f : FrameData p.geometry j)
    (hempty : allowed p.geometry (radius p) j univ = ∅) :
    PositivePermutationStatement p j W f := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hd (k : ℕ) : minmaxOn
      (distinguishedDomain p.geometry (radius p) n) (fieldEnergy W) k = ⊤ := by
    apply minmaxOn_eq_top_of_zero_domain
    intro u hu
    exact formDomain_zero_of_allowed_empty _ _ _ hempty false u hu.1
  change distinguishedPartition p (n+1) W ≤
    ((n+1 : ℕ) : ℝ≥0∞) * partition p (n+1) W
  rw [distinguishedPartition, ite_eq_right (Nat.succ_ne_zero n)]
  change (∑' k, heatWeight p.T (minmaxOn
    (distinguishedDomain p.geometry (radius p) n) (fieldEnergy W) k)) ≤ _
  simp only [hd, heatWeight, ↓reduceIte, tsum_zero]
  exact zero_le

end SFLean.Full.W.DEDUP12
