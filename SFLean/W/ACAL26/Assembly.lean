module

public import SFLean.W.ACAL26.Sums

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators Topology

namespace SFLean.Full.W.ACAL26
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

lemma filling_orbital_of_cells (g : Geometry) (hg : geometryValid g)
    (A : Finset Site) (hA : A.Nonempty) (hInt : interiorSites g A)
    (B E : ℝ) (hB : 0 ≤ B) (w : Site → Orbital)
    (hw : ∀ v ∈ A, orbitalValid g (w v))
    (hs : ∀ v ∈ A, tsupport (w v).value ⊆ centralRegion g {v} (1/8))
    (hb : ∀ v ∈ A, (w v).bound ≤ B) (he : ∀ v ∈ A, (w v).cost ≤ E) :
    ∃ u : Orbital, orbitalValid g u ∧ tsupport u.value ⊆ centralRegion g A (1/8) ∧
      u.bound ≤ B / (A.card : ℝ) ∧ u.cost ≤ E := by
  classical
  let n : ℝ := A.card
  have hn : 0 < n := by
    dsimp [n]
    exact_mod_cast hA.card_pos
  let a : ℝ := (Real.sqrt n)⁻¹
  have ha : a^2 = n⁻¹ := by
    dsimp [a]
    rw [inv_pow, Real.sq_sqrt hn.le]
  let f : Point → ℝ := fun x => ∑ v ∈ A, (w v).value x
  have hd : ∀ v ∈ A, Differentiable ℝ (w v).value :=
    fun v hv => (hw v hv).1.differentiable (by simp)
  have hdis : ∀ v ∈ A, ∀ u ∈ A, v ≠ u →
      Disjoint (tsupport (w v).value) (tsupport (w u).value) := by
    intro v hv u hu hne
    exact (central_singletons_disjoint g hg (hInt.1 v hv) (hInt.1 u hu) hne).mono
      (hs v hv) (hs u hu)
  have hzero (x : Point) : ∀ v ∈ A, ∀ u ∈ A, v ≠ u →
      (w v).value x = 0 ∨ (w u).value x = 0 := by
    intro v hv u hu hne
    by_cases hvx : (w v).value x = 0
    · exact Or.inl hvx
    · right
      by_contra hux
      exact Set.disjoint_left.mp (hdis v hv u hu hne)
        (subset_tsupport _ hvx) (subset_tsupport _ hux)
  have hfsq (x : Point) : f x ^ 2 = ∑ v ∈ A, (w v).value x ^ 2 :=
    sum_square_of_disjoint A (fun v => (w v).value x) (hzero x)
  have hfi : Integrable (fun x => f x ^ 2) (pointLaw g) := by
    simp_rw [hfsq]
    exact integrable_finsetSum A (fun v hv => (hw v hv).2.2.1)
  have hfm : (∫ x, f x ^ 2 ∂pointLaw g) = n := by
    simp_rw [hfsq]
    rw [integral_finsetSum A (fun v hv => (hw v hv).2.2.1)]
    calc
      _ = ∑ _v ∈ A, (1 : ℝ) := Finset.sum_congr rfl (fun v hv => (hw v hv).2.2.2.1)
      _ = n := by simp [n]
  have hf : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f :=
    ContDiff.sum (fun v hv => (hw v hv).1)
  have hdf : Differentiable ℝ f := hf.differentiable (by simp)
  have hfg (x : Point) : spatialGradient f x = ∑ v ∈ A, orbitalGradient (w v) x :=
    spatialGradient_sum A (fun v => (w v).value) hd hdis x
  have hgi : Integrable (spatialGradient f) (pointLaw g) := by
    change Integrable (fun x => spatialGradient f x) (pointLaw g)
    simp_rw [hfg]
    exact integrable_finsetSum A (fun v hv => (hw v hv).2.2.2.2.2.2.1)
  have hge : (∫ x, spatialGradient f x ∂pointLaw g) ≤ n * E := by
    simp_rw [hfg]
    rw [integral_finsetSum A (fun v hv => (hw v hv).2.2.2.2.2.2.1)]
    calc
      _ ≤ ∑ v ∈ A, E := Finset.sum_le_sum (fun v hv =>
        ((hw v hv).2.2.2.2.2.2.2).trans (he v hv))
      _ = n * E := by simp [n]
  let u : Orbital := ⟨fun x => a * f x, B / n, E⟩
  have hus : tsupport u.value ⊆ tsupport f := tsupport_mul_subset_right
  have hsA : tsupport f ⊆ centralRegion g A (1/8) := by
    apply tsupport_finset_sum_subset
    intro v hv x hx
    obtain ⟨q, hq, hxq⟩ := hs v hv hx
    have hqv : q = v := Finset.mem_singleton.mp hq
    subst q
    exact ⟨v, hv, hxq⟩
  have hug (x : Point) : orbitalGradient u x = a^2 * spatialGradient f x :=
    spatialGradient_const_mul a f hdf x
  refine ⟨u, ?_, hus.trans hsA, le_rfl, le_rfl⟩
  refine ⟨contDiff_const.mul hf, ?_, ?_, ?_, div_nonneg hB hn.le, ?_, ?_, ?_⟩
  · cases g with
    | torus L =>
      intro z x
      change a * (∑ v ∈ A, (w v).value (fun c => x c + L.val * (z c : ℝ))) =
        a * ∑ v ∈ A, (w v).value x
      congr 1
      exact Finset.sum_congr rfl (fun v hv => (hw v hv).2.1 z x)
    | container U =>
      constructor
      · have hfc : HasCompactSupport f := by
          have hfe : f = ∑ v ∈ A, (w v).value := by ext x; simp [f]
          rw [hfe]
          exact HasCompactSupport.finset_sum (fun v hv => (hw v hv).2.1.1)
        exact hfc.mul_left
      · apply hus.trans
        apply tsupport_finset_sum_subset
        intro v hv
        exact (hw v hv).2.1.2
  · change Integrable (fun x => (a * f x)^2) (pointLaw g)
    simp_rw [mul_pow]
    exact hfi.const_mul _
  · change (∫ x, (a * f x)^2 ∂pointLaw g) = 1
    simp_rw [mul_pow]
    rw [integral_const_mul, ha, hfm, inv_mul_cancel₀ hn.ne']
  · intro x
    change (a * f x)^2 ≤ B / n
    rw [mul_pow, ha, div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hn.le)
    exact sum_square_bound A (fun v => (w v).value x) hB
      (fun v hv => ((hw v hv).2.2.2.2.2.1 x).trans (hb v hv)) (hzero x)
  · change Integrable (fun x => orbitalGradient u x) (pointLaw g)
    simp_rw [hug]
    exact hgi.const_mul _
  · simp_rw [hug]
    rw [integral_const_mul, ha]
    calc
      _ ≤ n⁻¹ * (n * E) := mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr hn.le)
      _ = E := by rw [← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul]

end SFLean.Full.W.ACAL26
