module

public import SFLean.W.RESID223.Factors
public import SFLean.Full.Contrib.RESID223.CoreApproximation

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Classical MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal

namespace SFLean.Full.W.RESID223

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.THW008 SFLean.Full.W.THW071 SFLean.Full.W.AFD27
open SFLean.Full.W.DEDUP16 SFLean.Full.Contrib.RESID223

theorem zero_region (g : Geometry) (r : ℝ) (O : Set Point) :
    formDomain g r 0 O true = formDomain g r 0 univ true := by
  have hA : allowed g r 0 O = allowed g r 0 univ := by
    ext X
    simp [allowed]
  simp only [formDomain, smoothCore, hA]

theorem colorJet_zero {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) (u : Jet g 0) : colorJet hm Finset.univ u = u := by
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [colorMultiplier_coe hm Finset.univ u.1] with X hX
    change colorMultiplier hm Finset.univ u.1 X = u.1 X
    simpa [colorFactor] using hX
  · funext p
    exact Fin.elim0 p.1

theorem all_inside_domain_of_coreApproximation
    (h : InsideMaskCoreApproximationStatement) {g : Geometry}
    (hg : geometryValid g) (r : ℝ) {O : Set Point} (hO : IsOpen O)
    {m : Masks} (hm : masksValid g O m) (i : ℕ) {u : Jet g i}
    (hu : u ∈ formDomain g r i univ true) :
    colorJet hm Finset.univ u ∈ formDomain g r i O true := by
  by_cases hi : i = 0
  · subst i
    rw [colorJet_zero, zero_region]
    exact hu
  · apply closure_minimal (s := smoothCore g r i univ true)
      (t := (colorJet hm Finset.univ) ⁻¹' formDomain g r i O true) ?_
      (isClosed_closure.preimage (colorJet hm Finset.univ).continuous) hu
    intro v hv
    obtain ⟨w, hw, hwlim⟩ := h g hg r O hO m hm i (Nat.pos_of_ne_zero hi) v hv
    exact isClosed_closure.mem_of_tendsto hwlim
      (Eventually.of_forall fun n => subset_closure (hw n))

theorem inside_append_domain_of_multiplier {g : Geometry} {r : ℝ}
    {O : Set Point} {m : Masks} (hm : masksValid g O m) (i k : ℕ)
    (hM : ∀ v ∈ formDomain g r i univ true,
      colorJet hm Finset.univ v ∈ formDomain g r i O true)
    {u : Jet g (i+k)} (hu : u ∈ formDomain g r (i+k) univ true) :
    ∀ᵐ Z ∂configLaw g k,
      jetSlice g i k (colorJet hm (firstLabels (i+k) i) u) Z ∈
        formDomain g r i O true := by
  filter_upwards [colored_slice_factorization hm i k u, jetSlice_mem_formDomain_ae hu]
    with Z he hZ
  rw [he]
  exact (SFLean.Full.W.THW019.formSubmodule g r i O true).smul_mem _
    (hM _ hZ)

theorem inside_domain_of_add_eq {g : Geometry} {r : ℝ} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) (i k J : ℕ) (heq : i+k = J)
    (hM : ∀ v ∈ formDomain g r i univ true,
      colorJet hm Finset.univ v ∈ formDomain g r i O true)
    (u : Jet g J) (hu : u ∈ formDomain g r J univ true) :
    ∀ᵐ Z ∂configLaw g k,
      coordinateJetSlice
        (fun W : Config i × Config k => Fin.append W.1 W.2 ∘ Fin.cast heq.symm)
        (fun a => Fin.cast heq (Fin.castAdd k a))
        (colorJet hm (firstLabels J i) u) Z ∈ formDomain g r i O true := by
  subst J
  simpa only [Fin.cast_refl, Function.comp_id, id_eq, coordinateJetSlice, coordinateSlice,
    jetSlice, hilbertSlice, sourceComponent, scalarSlice] using
    inside_append_domain_of_multiplier hm i k hM hu

theorem InsideSliceDomainStatement_of_residuals
    (h : InsideMaskCoreApproximationStatement) :
    SFLean.Full.Contrib.DEDUP16.InsideSliceDomainStatement := by
  intro g hg r J O hO m hm j u hu
  have hM : ∀ v ∈ formDomain g r j.val univ true,
      colorJet hm Finset.univ v ∈ formDomain g r j.val O true :=
    fun _ hv => all_inside_domain_of_coreApproximation h hg r hO hm j.val hv
  have hi : (fun a : Fin j.val => Fin.cast
      (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)) (Fin.castAdd (J-j.val) a)) =
      insideIndex j := by
    funext a
    apply Fin.ext
    rfl
  have hF : (fun W : Config j.val × Config (J-j.val) =>
      Fin.append W.1 W.2 ∘ Fin.cast
        (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)).symm) = insideCoordinates j := by
    rfl
  simpa only [hi, hF] using
    inside_domain_of_add_eq hm j.val (J-j.val) J
      (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)) hM u hu

end SFLean.Full.W.RESID223
