module

public import SFLean.W.RESID410S.SmoothCore
public import SFLean.W.RESID410.Close

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID410S
open SFLean.Full.Contrib SFLean.Full.Contrib.AFD SFLean.Full.Contrib.RESID319
open SFLean.Full.Thermal.Energy

theorem LabelledDomainTransportStatement_holds :
    SFLean.Full.Contrib.RESID410.LabelledDomainTransportStatement := by
  intro q _hp J D hD
  constructor
  · intro v hv
    rw [← extendJet_formDomain q J] at hv
    obtain ⟨z, hz, rfl⟩ := hv
    change labelledRestriction q J (labelledExtension q J (z none)) ∈ _
    rw [restriction_extension]
    exact ((hD.2 (uncoloured J)).1 (z none)).mpr ⟨z, hz, rfl⟩
  · intro z hz
    obtain ⟨u, hu, hs⟩ := ((hD.2 (uncoloured J)).1 z).mp hz
    refine ⟨extendJet q J u, ?_, ?_⟩
    · rw [← extendJet_formDomain q J]
      exact ⟨u, hu, rfl⟩
    · change labelledRestriction q J (labelledExtension q J (u none)) = z
      rw [restriction_extension, hs]

theorem linked_gradient (q : SUPT.Job) (hp : parametersValid (energy q)) (J : ℕ)
    (D : Fix2.SAND.SectorData (d := 3) (labelledGeometry q J))
    (hD : Fix2.SAND.DirichletLinked (labelledGeometry q J)
      (SUPT.torusCharts (SUPT.length q)) 3 D)
    (v : Jet (energy q).geometry J)
    (hv : v ∈ formDomain (energy q).geometry (radius (energy q)) J univ false)
    (p : Direction J) :
    labelledExtension q J (D.grad (uncoloured J) (labelledRestriction q J v.1) p) =
      v.2 p := by
  have hm := (LabelledDomainTransportStatement_holds q hp J D hD).1 v hv
  let z := Thermal.Sandwich.assembledJet (labelledGeometry q J) (uncoloured J)
    (labelledRestriction q J v.1) (D.grad (uncoloured J) (labelledRestriction q J v.1))
  have hz : z ∈ closure (Fix2.SAND.sectorSmoothCore (labelledGeometry q J)
      (SUPT.torusCharts (SUPT.length q)) (uncoloured J)) :=
    (hD.2 (uncoloured J)).2.1 _ hm
  have hmem : extendJet q J z ∈
      formDomain (energy q).geometry (radius (energy q)) J univ false := by
    rw [← extendJet_formDomain q J]
    exact ⟨z, hz, rfl⟩
  have he : extendJet q J z = v := ACAL28.form_jet_ext hmem hv
    (RESID410.labelled_extension_restriction q hp J v hv)
  exact congrArg (fun u : Jet (energy q).geometry J => u.2 p) he

theorem LabelledKineticTransportStatement_holds :
    SFLean.Full.Contrib.RESID410.LabelledKineticTransportStatement := by
  intro q hp J D hD v u hv hu
  have hv' := (LabelledDomainTransportStatement_holds q hp J D hD).1 v hv
  have hu' := (LabelledDomainTransportStatement_holds q hp J D hD).1 u hu
  rw [(hD.2 (uncoloured J)).2.2 _ hv' _ hu']
  simp only [Thermal.Sandwich.sectorKineticPair, Thermal.Sandwich.kineticCoefficient,
    uncoloured, Thermal.Sandwich.sectorGap, Complex.ofReal_one, one_mul,
    Finset.sum_const_zero, Complex.ofReal_zero, zero_mul, add_zero]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro c _
  have h := (labelledExtension q J).inner_map_map
    (D.grad (uncoloured J) (labelledRestriction q J v.1) (i,c))
    (D.grad (uncoloured J) (labelledRestriction q J u.1) (i,c))
  rw [linked_gradient q hp J D hD v hv, linked_gradient q hp J D hD u hu] at h
  exact h.symm

theorem LabelledWeakExtensionStatement_holds :
    SFLean.Full.Contrib.RESID4.LabelledWeakExtensionStatement :=
  RESID410.LabelledWeakExtensionStatement_of_residuals
    LabelledDomainTransportStatement_holds LabelledKineticTransportStatement_holds

end SFLean.Full.W.RESID410S
