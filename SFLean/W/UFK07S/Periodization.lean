module

public import SFLean.W.UFK07S.CoverConvolution
public import SFLean.W.UFK07S.Tiling

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators Classical

namespace SFLean.Full.W.UFK07S
open SFLean.Full.Contrib.BHYP SFLean.Full.Defs.Paths

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : Operators.Length}

def coverDomain (L : Operators.Length) (G : Set (Periodic ι L)) : Set (ι → ℝ) :=
  periodicProject ι L ⁻¹' G

theorem coverDomain_open {G : Set (Periodic ι L)} (hG : IsOpen G) :
    IsOpen (coverDomain L G) := hG.preimage (by unfold periodicProject; fun_prop)

theorem liftEndpoint_add (x : ι → ℝ) (k l : ι → ℤ) :
    liftEndpoint ι L (liftEndpoint ι L x k) l = liftEndpoint ι L x (k+l) := by
  funext i
  simp only [liftEndpoint, Pi.add_apply, Int.cast_add]
  ring

theorem coverKilledMass_shift (κ : ι → ℝ) (G : Set (Periodic ι L)) (t : Duration)
    (x y : ι → ℝ) (k : ι → ℤ) :
    coverKilledMass κ (coverDomain L G) t (liftEndpoint ι L x k) (liftEndpoint ι L y k) =
      coverKilledMass κ (coverDomain L G) t x y := by
  have hd : coverDensity κ t (liftEndpoint ι L x k) (liftEndpoint ι L y k) =
      coverDensity κ t x y := by
    have he (i : ι) : liftEndpoint ι L y k i-liftEndpoint ι L x k i = y i-x i := by
      unfold liftEndpoint
      ring
    simp only [coverDensity, scalarDensity, he]
  unfold coverKilledMass
  rw [hd]
  congr 1
  unfold coverExpectation
  apply lintegral_congr
  intro b
  have hp (u : Time) :
      rawPath κ t (liftEndpoint ι L x k) (liftEndpoint ι L y k) b u =
        liftEndpoint ι L (rawPath κ t x y b u) k := by
    funext i
    change x i+L.val*(k i : ℝ)+u.val*(y i+L.val*(k i : ℝ)-(x i+L.val*(k i : ℝ))) +
      Real.sqrt (2*κ i*t.val)*b i u = x i+u.val*(y i-x i)+Real.sqrt (2*κ i*t.val)*b i u+L.val*(k i : ℝ)
    ring
  simp only [survival, coverDomain, mem_preimage, hp, project_lift]

def latticeSum (L : Operators.Length) (κ : ι → ℝ) (G : Set (Periodic ι L)) (t : Duration)
    (x y : ι → ℝ) : ℝ≥0∞ :=
  ∑' k : ι → ℤ, coverKilledMass κ (coverDomain L G) t x (liftEndpoint ι L y k)

attribute [local irreducible] coverKilledMass coverExpectation latticeSum

theorem measurable_latticeSum (κ : ι → ℝ) (G : Set (Periodic ι L)) (hG : IsOpen G)
    (t : Duration) : Measurable (fun p : (ι → ℝ) × (ι → ℝ) => latticeSum L κ G t p.1 p.2) := by
  unfold latticeSum
  apply Measurable.tsum
  intro k
  exact (measurable_coverKilledMass κ _ (coverDomain_open hG) t).comp
    (show Measurable (fun p : (ι → ℝ) × (ι → ℝ) => (p.1,liftEndpoint ι L p.2 k)) from
      measurable_fst.prodMk (by unfold liftEndpoint; fun_prop))

theorem latticeSum_left_shift (κ : ι → ℝ) (G : Set (Periodic ι L)) (t : Duration)
    (x y : ι → ℝ) (l : ι → ℤ) :
    latticeSum L κ G t (liftEndpoint ι L x l) y = latticeSum L κ G t x y := by
  unfold latticeSum
  calc
    _ = ∑' k : ι → ℤ, coverKilledMass κ (coverDomain L G) t (liftEndpoint ι L x l)
        (liftEndpoint ι L y (k+l)) :=
      ((Equiv.addRight l).tsum_eq _).symm
    _ = _ := by
      apply tsum_congr
      intro k
      rw [← liftEndpoint_add, coverKilledMass_shift]

theorem latticeSum_convolution (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Periodic ι L)) (hG : IsOpen G) (s t : Duration) (x y : ι → ℝ) :
    latticeSum L κ G (addDuration s t) x y =
      ∫⁻ z, latticeSum L κ G s x z * latticeSum L κ G t z y ∂cellLaw ι L := by
  have hm (u : Duration) := measurable_coverKilledMass κ _ (coverDomain_open hG) u
  have hl (u : Duration) := measurable_latticeSum κ G hG u
  have hrow : Measurable (fun z : ι → ℝ =>
      coverKilledMass κ (coverDomain L G) s x z * latticeSum L κ G t z y) :=
    ((hm s).comp (show Measurable (fun z : ι → ℝ => (x,z)) from
      measurable_const.prodMk measurable_id)).mul
      ((hl t).comp (show Measurable (fun z : ι → ℝ => (z,y)) from
        measurable_id.prodMk measurable_const))
  have hterm (k : ι → ℤ) : Measurable (fun z : ι → ℝ =>
      coverKilledMass κ (coverDomain L G) s x z *
        coverKilledMass κ (coverDomain L G) t z (liftEndpoint ι L y k)) :=
    ((hm s).comp (show Measurable (fun z : ι → ℝ => (x,z)) from
      measurable_const.prodMk measurable_id)).mul
      ((hm t).comp (show Measurable (fun z : ι → ℝ => (z,liftEndpoint ι L y k)) from
        measurable_id.prodMk measurable_const))
  have hcellterm (k : ι → ℤ) : Measurable (fun z : ι → ℝ =>
      coverKilledMass κ (coverDomain L G) s x (liftEndpoint ι L z k) * latticeSum L κ G t z y) :=
    ((hm s).comp (show Measurable (fun z : ι → ℝ => (x,liftEndpoint ι L z k)) from
      measurable_const.prodMk (by unfold liftEndpoint; fun_prop))).mul
      ((hl t).comp (show Measurable (fun z : ι → ℝ => (z,y)) from
        measurable_id.prodMk measurable_const))
  calc
    _ = ∑' k : ι → ℤ, ∫⁻ z, coverKilledMass κ (coverDomain L G) s x z *
        coverKilledMass κ (coverDomain L G) t z (liftEndpoint ι L y k) ∂coverLaw ι := by
      unfold latticeSum
      simp_rw [coverKilledMass_convolution κ hκ _ (coverDomain_open hG)]
    _ = ∫⁻ z, ∑' k : ι → ℤ, coverKilledMass κ (coverDomain L G) s x z *
        coverKilledMass κ (coverDomain L G) t z (liftEndpoint ι L y k) ∂coverLaw ι :=
      (lintegral_tsum fun k => (hterm k).aemeasurable).symm
    _ = ∫⁻ z, coverKilledMass κ (coverDomain L G) s x z * latticeSum L κ G t z y ∂coverLaw ι := by
      simp only [latticeSum, ENNReal.tsum_mul_left]
    _ = ∑' k : ι → ℤ, ∫⁻ z, coverKilledMass κ (coverDomain L G) s x (liftEndpoint ι L z k) *
        latticeSum L κ G t (liftEndpoint ι L z k) y ∂cellLaw ι L :=
      lintegral_cover_tiling ι L _ hrow
    _ = ∑' k : ι → ℤ, ∫⁻ z, coverKilledMass κ (coverDomain L G) s x (liftEndpoint ι L z k) *
        latticeSum L κ G t z y ∂cellLaw ι L := by simp_rw [latticeSum_left_shift]
    _ = ∫⁻ z, ∑' k : ι → ℤ, coverKilledMass κ (coverDomain L G) s x (liftEndpoint ι L z k) *
        latticeSum L κ G t z y ∂cellLaw ι L :=
      (lintegral_tsum fun k => (hcellterm k).aemeasurable).symm
    _ = _ := by simp only [latticeSum, ENNReal.tsum_mul_right]

end SFLean.Full.W.UFK07S
