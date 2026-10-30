module

public import SFLean.W.UFK18O.FieldCover
public import SFLean.W.UFK07S.Periodization

@[expose] public section

/-! Lattice periodization of the weighted cover mass and its convolution identity
over one fundamental cell. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK18O
open SFLean.Full.Contrib.BHYP SFLean.Full.Defs.Paths SFLean.Full.W.UFK07S

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : Operators.Length}

/-- The periodic field pulled back to the Euclidean cover. -/
def coverField (L : Operators.Length) (V : Periodic ι L → ℝ) : (ι → ℝ) → ℝ :=
  fun z => V (periodicProject ι L z)

omit [Fintype ι] [DecidableEq ι] in
theorem measurable_coverField (V : Periodic ι L → ℝ) (hV : Measurable V) :
    Measurable (coverField L V) :=
  hV.comp (by unfold periodicProject; fun_prop)

omit [Fintype ι] [DecidableEq ι] in
theorem coverField_bound (V : Periodic ι L → ℝ) (M : ℝ) (hbound : ∀ x, |V x| ≤ M)
    (z : ι → ℝ) : |coverField L V z| ≤ M := hbound _

theorem fieldMass_shift (κ : ι → ℝ) (G : Set (Periodic ι L)) (V : Periodic ι L → ℝ)
    (t : Duration) (x y : ι → ℝ) (k : ι → ℤ) :
    fieldMass κ (coverDomain L G) (coverField L V) t
        (liftEndpoint ι L x k) (liftEndpoint ι L y k) =
      fieldMass κ (coverDomain L G) (coverField L V) t x y := by
  have hd : coverDensity κ t (liftEndpoint ι L x k) (liftEndpoint ι L y k) =
      coverDensity κ t x y := by
    have he (i : ι) : liftEndpoint ι L y k i-liftEndpoint ι L x k i = y i-x i := by
      unfold liftEndpoint
      ring
    simp only [coverDensity, scalarDensity, he]
  unfold fieldMass
  rw [hd]
  congr 1
  unfold fieldExpectation
  apply lintegral_congr
  intro b
  have hp (u : Time) :
      rawPath κ t (liftEndpoint ι L x k) (liftEndpoint ι L y k) b u =
        liftEndpoint ι L (rawPath κ t x y b u) k := by
    funext i
    change x i+L.val*(k i : ℝ)+u.val*(y i+L.val*(k i : ℝ)-(x i+L.val*(k i : ℝ))) +
      Real.sqrt (2*κ i*t.val)*b i u =
        x i+u.val*(y i-x i)+Real.sqrt (2*κ i*t.val)*b i u+L.val*(k i : ℝ)
    ring
  have hc : (∀ u, rawPath κ t (liftEndpoint ι L x k) (liftEndpoint ι L y k) b u ∈
      coverDomain L G) ↔ (∀ u, rawPath κ t x y b u ∈ coverDomain L G) := by
    simp only [coverDomain, mem_preimage, hp, project_lift]
  unfold fieldWeight pathWeight
  split_ifs with h₁ h₂ h₂
  · simp only [coverField, hp, project_lift]
  · exact absurd (hc.mp h₁) h₂
  · exact absurd (hc.mpr h₂) h₁
  · rfl

def fieldLatticeSum (L : Operators.Length) (κ : ι → ℝ) (G : Set (Periodic ι L))
    (V : Periodic ι L → ℝ) (t : Duration) (x y : ι → ℝ) : ℝ≥0∞ :=
  ∑' k : ι → ℤ, fieldMass κ (coverDomain L G) (coverField L V) t x (liftEndpoint ι L y k)

attribute [local irreducible] fieldMass fieldExpectation fieldLatticeSum

theorem measurable_fieldLatticeSum (κ : ι → ℝ) (G : Set (Periodic ι L)) (hG : IsOpen G)
    (V : Periodic ι L → ℝ) (hV : Measurable V) (M : ℝ) (hbound : ∀ x, |V x| ≤ M)
    (t : Duration) :
    Measurable (fun p : (ι → ℝ) × (ι → ℝ) => fieldLatticeSum L κ G V t p.1 p.2) := by
  unfold fieldLatticeSum
  apply Measurable.tsum
  intro k
  exact (measurable_fieldMass κ _ (coverDomain_open hG) _ (measurable_coverField V hV) M
    (coverField_bound V M hbound) t).comp
    (show Measurable (fun p : (ι → ℝ) × (ι → ℝ) => (p.1,liftEndpoint ι L p.2 k)) from
      measurable_fst.prodMk (by unfold liftEndpoint; fun_prop))

theorem fieldLatticeSum_left_shift (κ : ι → ℝ) (G : Set (Periodic ι L))
    (V : Periodic ι L → ℝ) (t : Duration) (x y : ι → ℝ) (l : ι → ℤ) :
    fieldLatticeSum L κ G V t (liftEndpoint ι L x l) y = fieldLatticeSum L κ G V t x y := by
  unfold fieldLatticeSum
  calc
    _ = ∑' k : ι → ℤ, fieldMass κ (coverDomain L G) (coverField L V) t (liftEndpoint ι L x l)
        (liftEndpoint ι L y (k+l)) :=
      ((Equiv.addRight l).tsum_eq _).symm
    _ = _ := by
      apply tsum_congr
      intro k
      rw [← liftEndpoint_add, fieldMass_shift]

theorem fieldLatticeSum_convolution (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Periodic ι L)) (hG : IsOpen G)
    (V : Periodic ι L → ℝ) (hV : Measurable V) (M : ℝ) (hbound : ∀ x, |V x| ≤ M)
    (s t : Duration) (x y : ι → ℝ) :
    fieldLatticeSum L κ G V (addDuration s t) x y =
      ∫⁻ z, fieldLatticeSum L κ G V s x z * fieldLatticeSum L κ G V t z y ∂cellLaw ι L := by
  have hm (u : Duration) := measurable_fieldMass κ _ (coverDomain_open hG) _
    (measurable_coverField V hV) M (coverField_bound V M hbound) u
  have hl (u : Duration) := measurable_fieldLatticeSum κ G hG V hV M hbound u
  have hrow : Measurable (fun z : ι → ℝ =>
      fieldMass κ (coverDomain L G) (coverField L V) s x z * fieldLatticeSum L κ G V t z y) :=
    ((hm s).comp (show Measurable (fun z : ι → ℝ => (x,z)) from
      measurable_const.prodMk measurable_id)).mul
      ((hl t).comp (show Measurable (fun z : ι → ℝ => (z,y)) from
        measurable_id.prodMk measurable_const))
  have hterm (k : ι → ℤ) : Measurable (fun z : ι → ℝ =>
      fieldMass κ (coverDomain L G) (coverField L V) s x z *
        fieldMass κ (coverDomain L G) (coverField L V) t z (liftEndpoint ι L y k)) :=
    ((hm s).comp (show Measurable (fun z : ι → ℝ => (x,z)) from
      measurable_const.prodMk measurable_id)).mul
      ((hm t).comp (show Measurable (fun z : ι → ℝ => (z,liftEndpoint ι L y k)) from
        measurable_id.prodMk measurable_const))
  have hcellterm (k : ι → ℤ) : Measurable (fun z : ι → ℝ =>
      fieldMass κ (coverDomain L G) (coverField L V) s x (liftEndpoint ι L z k) *
        fieldLatticeSum L κ G V t z y) :=
    ((hm s).comp (show Measurable (fun z : ι → ℝ => (x,liftEndpoint ι L z k)) from
      measurable_const.prodMk (by unfold liftEndpoint; fun_prop))).mul
      ((hl t).comp (show Measurable (fun z : ι → ℝ => (z,y)) from
        measurable_id.prodMk measurable_const))
  calc
    _ = ∑' k : ι → ℤ, ∫⁻ z, fieldMass κ (coverDomain L G) (coverField L V) s x z *
        fieldMass κ (coverDomain L G) (coverField L V) t z (liftEndpoint ι L y k)
          ∂coverLaw ι := by
      unfold fieldLatticeSum
      simp_rw [fieldMass_convolution κ hκ _ (coverDomain_open hG) _
        (measurable_coverField V hV) M (coverField_bound V M hbound)]
    _ = ∫⁻ z, ∑' k : ι → ℤ, fieldMass κ (coverDomain L G) (coverField L V) s x z *
        fieldMass κ (coverDomain L G) (coverField L V) t z (liftEndpoint ι L y k)
          ∂coverLaw ι :=
      (lintegral_tsum fun k => (hterm k).aemeasurable).symm
    _ = ∫⁻ z, fieldMass κ (coverDomain L G) (coverField L V) s x z *
        fieldLatticeSum L κ G V t z y ∂coverLaw ι := by
      simp only [fieldLatticeSum, ENNReal.tsum_mul_left]
    _ = ∑' k : ι → ℤ, ∫⁻ z, fieldMass κ (coverDomain L G) (coverField L V) s x
        (liftEndpoint ι L z k) * fieldLatticeSum L κ G V t (liftEndpoint ι L z k) y
          ∂cellLaw ι L :=
      lintegral_cover_tiling ι L _ hrow
    _ = ∑' k : ι → ℤ, ∫⁻ z, fieldMass κ (coverDomain L G) (coverField L V) s x
        (liftEndpoint ι L z k) * fieldLatticeSum L κ G V t z y ∂cellLaw ι L := by
      simp_rw [fieldLatticeSum_left_shift]
    _ = ∫⁻ z, ∑' k : ι → ℤ, fieldMass κ (coverDomain L G) (coverField L V) s x
        (liftEndpoint ι L z k) * fieldLatticeSum L κ G V t z y ∂cellLaw ι L :=
      (lintegral_tsum fun k => (hcellterm k).aemeasurable).symm
    _ = _ := by simp only [fieldLatticeSum, ENNReal.tsum_mul_right]

end SFLean.Full.W.UFK18O
