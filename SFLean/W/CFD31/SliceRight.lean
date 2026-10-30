module

public import SFLean.W.CFD31.SlicePermute

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CFD31
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.DEDUP16 SFLean.Full.W.THW071

theorem append_cast_measurePreserving (g : Geometry) {i k J : ℕ} (h : i+k = J) :
    MeasurePreserving
      (fun W : Config i × Config k => Fin.append W.1 W.2 ∘ Fin.cast h.symm)
      ((configLaw g i).prod (configLaw g k)) (configLaw g J) := by
  subst J
  exact THW008.append_measurePreserving g i k

theorem right_mask_slice_mem_formDomain {g : Geometry} {r : ℝ} {i k : ℕ}
    {O : Set Point} {m : Masks} (hm : masksValid g O m) {u : Jet g (i+k)}
    (hu : u ∈ formDomain g r (i+k) univ true) :
    ∀ᵐ Z ∂configLaw g i,
      coordinateJetSlice (fun W : Config k × Config i => Fin.append W.2 W.1)
        (Fin.natAdd i) (AFD27.colorJet hm (firstLabels (i+k) i) u) Z ∈
          formDomain g r k univ true := by
  let := THW008.configLaw_sigmaFinite g i
  let := THW008.configLaw_sigmaFinite g k
  let h : k+i = i+k := Nat.add_comm k i
  let F : Config k × Config i → Config (i+k) :=
    fun W => Fin.append W.1 W.2 ∘ Fin.cast h.symm
  let F' : Config k × Config i → Config (i+k) := fun W => Fin.append W.2 W.1
  let π : Equiv.Perm (Fin (i+k)) := finAddFlip.trans (finCongr h)
  have hF : MeasurePreserving F ((configLaw g k).prod (configLaw g i))
      (configLaw g (i+k)) := append_cast_measurePreserving g h
  have hF' : MeasurePreserving F' ((configLaw g k).prod (configLaw g i))
      (configLaw g (i+k)) :=
    (THW008.append_measurePreserving g i k).comp Measure.measurePreserving_swap
  have hcoords (W : Config k × Config i) (t : Fin (i+k)) : F' W t = F W (π t) := by
    induction t using Fin.addCases with
    | left a => simp [F, F', π, Equiv.trans_apply]
    | right a => simp [F, F', π, Equiv.trans_apply]
  have hind : π ∘ Fin.natAdd i = fun a : Fin k => Fin.cast h (Fin.castAdd i a) := by
    funext a
    simp [π, Equiv.trans_apply]
  have hmask : (firstLabels (i+k) i).map π.toEmbedding = (firstLabels (i+k) k)ᶜ := by
    ext t
    obtain ⟨t, rfl⟩ := π.surjective t
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply, Finset.mem_compl]
    induction t using Fin.addCases with
    | left a =>
      simp [π, firstLabels, Equiv.trans_apply,
        Nat.not_lt_of_ge (Nat.le_add_right k a.val)]
    | right a =>
      simp [π, firstLabels, Equiv.trans_apply,
        Nat.not_lt_of_ge (Nat.le_add_right i a.val)]
  have hjet : AFD27.permuteJet g π (AFD27.colorJet hm (firstLabels (i+k) i) u) =
      AFD27.colorJet (swappedMasks_valid hm) (firstLabels (i+k) k) u := by
    rw [← AFD27.colorJet_permute, AFD27.formDomain_permuteJet hu, hmask,
      swapped_colorJet]
  have he := coordinateJetSlice_permute hF hF' π hcoords (Fin.natAdd i)
    (AFD27.colorJet hm (firstLabels (i+k) i) u)
  have hd := left_mask_slice_mem_formDomain_cast h (swappedMasks_valid hm) hu
  filter_upwards [he, hd] with Z heZ hdZ
  rw [heZ, hjet, hind]
  exact hdZ

theorem right_mask_slice_mem_formDomain_cast {g : Geometry} {r : ℝ} {i k J : ℕ}
    (h : i+k = J) {O : Set Point} {m : Masks} (hm : masksValid g O m)
    {u : Jet g J} (hu : u ∈ formDomain g r J univ true) :
    ∀ᵐ Z ∂configLaw g i,
      coordinateJetSlice
        (fun W : Config k × Config i => Fin.append W.2 W.1 ∘ Fin.cast h.symm)
        (fun a => Fin.cast h (Fin.natAdd i a))
          (AFD27.colorJet hm (firstLabels J i) u) Z ∈ formDomain g r k univ true := by
  subst J
  exact right_mask_slice_mem_formDomain hm hu

end SFLean.Full.W.CFD31
