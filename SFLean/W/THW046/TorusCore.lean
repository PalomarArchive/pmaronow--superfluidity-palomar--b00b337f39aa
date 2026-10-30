module

public import SFLean.W.THW046.NearCount
public import OAI.Analysis.HardSphere.Thermodynamics.NearGridScale
public import OAI.Analysis.HardSphere.Bridges.TorusLocalBridge

@[expose] public section

noncomputable section

open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW046

open SFLean.Full.Thermal.Energy

def torusLaw (L : OAI.HardSphere.Length) (j : ℕ) :
    Measure (OAI.HardSphere.Configuration j L) := MeasureTheory.MeasureSpace.volume

theorem realLaw_eq : realLaw = (MeasureTheory.MeasureSpace.volume : Measure ℝ) :=
  (stdOrthonormalBasis ℝ ℝ).addHaar_eq_volume

theorem project_preserving (L : OAI.HardSphere.Length) (j : ℕ) :
    MeasurePreserving (OAI.HardSphere.project j L) (configLaw (.torus L) j) (torusLaw L j) := by
  have h : MeasurePreserving (fun x : ℝ => (x : AddCircle L.val))
      ((MeasureTheory.MeasureSpace.volume : Measure ℝ).restrict (Ico 0 L.val))
      (MeasureTheory.MeasureSpace.volume : Measure (AddCircle L.val)) := by
    simpa only [zero_add, restrict_Ioc_eq_restrict_Icc, restrict_Ico_eq_restrict_Icc] using
      AddCircle.measurePreserving_mk L.val 0
  change MeasurePreserving (OAI.HardSphere.project j L)
    (Measure.pi (fun _ : Fin j => Measure.pi (fun _ : Fin 3 => realLaw.restrict (Ico 0 L.val))))
    (Measure.pi (fun _ : Fin j => Measure.pi (fun _ : Fin 3 =>
      (MeasureTheory.MeasureSpace.volume : Measure (AddCircle L.val)))))
  rw [realLaw_eq]
  exact measurePreserving_pi _ _ (fun _ : Fin j =>
    measurePreserving_pi _ _ (fun _ : Fin 3 => h))

theorem periodic_eq_of_project_eq {L : OAI.HardSphere.Length} {j : ℕ}
    {f : Config j → ℂ} (hf : periodic (.torus L) j f) (X Y : Config j)
    (hXY : OAI.HardSphere.project j L X = OAI.HardSphere.project j L Y) : f X = f Y := by
  have hz (i : Fin j) (c : Fin 3) : ∃ z : ℤ, Y i c = X i c + L.val * (z : ℝ) := by
    have h : Y i c - X i c ∈ AddSubgroup.zmultiples L.val :=
      QuotientAddGroup.eq_iff_sub_mem.mp (congrFun (congrFun hXY.symm i) c)
    obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp h
    refine ⟨z, ?_⟩
    rw [zsmul_eq_mul] at hz
    linarith
  choose z hz using hz
  have he : (fun i c => X i c + L.val * (z i c : ℝ)) = Y := by
    funext i c
    exact (hz i c).symm
  simpa only [he] using (hf z X).symm

def descend {L : OAI.HardSphere.Length} {j : ℕ} (f : Config j → ℂ) :
    OAI.HardSphere.Configuration j L → ℂ := f ∘ OAI.HardSphere.representative j L

theorem descend_project {L : OAI.HardSphere.Length} {j : ℕ}
    {f : Config j → ℂ} (hf : periodic (.torus L) j f) :
    (fun X => descend f (OAI.HardSphere.project j L X)) = f := by
  funext X
  exact periodic_eq_of_project_eq hf _ _ (OAI.HardSphere.project_representative j L _)

theorem descend_smooth {L : OAI.HardSphere.Length} {j : ℕ}
    {f : Config j → ℂ} (hf : periodic (.torus L) j f)
    (hs : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f) :
    ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun X => descend f (OAI.HardSphere.project j L X)) := by
  rwa [descend_project hf]

theorem descend_support {L : OAI.HardSphere.Length} {j : ℕ} {r : ℝ}
    {f : Config j → ℂ} (hf : periodic (.torus L) j f)
    (hs : tsupport f ⊆ allowed (.torus L) r j univ) :
    tsupport (descend f) ⊆ OAI.HardSphere.allowed j L r := by
  intro X hX
  change X ∈ closure (Function.support (descend f)) at hX
  have hx : OAI.HardSphere.representative j L X ∈ tsupport f := by
    have hp := (OAI.HardSphere.isOpenMap_project j L).preimage_closure_subset_closure_preimage
      (s := Function.support (descend f))
    have hpre : OAI.HardSphere.project j L ⁻¹' Function.support (descend f) =
        Function.support f := by
      rw [← Function.support_comp_eq_preimage]
      exact congrArg Function.support (descend_project hf)
    rw [hpre] at hp
    exact hp (by simpa only [mem_preimage, OAI.HardSphere.project_representative] using hX)
  intro i k hik
  have hd := (hs hx).2 i k (ne_of_lt hik)
  change r < OAI.HardSphere.torusDistance L
    (OAI.HardSphere.project j L (OAI.HardSphere.representative j L X) i)
    (OAI.HardSphere.project j L (OAI.HardSphere.representative j L X) k) at hd
  simpa only [OAI.HardSphere.project_representative] using hd

def descendTest {L : OAI.HardSphere.Length} {j : ℕ} {r : ℝ}
    {f : Config j → ℂ} (hf : periodic (.torus L) j f)
    (hs : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hz : tsupport f ⊆ allowed (.torus L) r j univ) : OAI.HardSphere.SmoothTest j L r where
  toFun := descend f
  smooth := descend_smooth hf hs
  compact := HasCompactSupport.of_compactSpace _
  support_allowed := descend_support hf hz
  memLp := (OAI.HardSphere.continuous_of_continuous_lift
    (descend_smooth hf hs).continuous).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  partial_memLp := fun p => (OAI.HardSphere.continuous_coordDerivative
    (descend_smooth hf hs) p).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem nearCount_project {L : OAI.HardSphere.Length} {j : ℕ}
    (I : Finset (Fin j)) (s : ℝ) (X : Config j) :
    nearCount (.torus L) I s X =
      (OAI.HardSphere.nearLabels (fun i => i ∈ I) s (OAI.HardSphere.project j L X)).card := by
  classical
  unfold nearCount OAI.HardSphere.nearLabels
  apply Finset.card_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).1⟩)
  · intro i hi
    obtain ⟨hi, k, hk, hki, hd⟩ := Finset.mem_filter.mp hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨k, hk⟩, ?_, ?_⟩
    · exact fun h => hki (congrArg Subtype.val h)
    · simpa only [distance, OAI.HardSphere.project, OAI.HardSphere.torusDistance,
        dist_comm] using hd
  · intro i hi k hk hik
    exact congrArg Subtype.val hik
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨k, hki, hd⟩ := hi
    have hmem : i.val ∈ I.filter
        (fun i => ∃ k ∈ I, k ≠ i ∧ distance (.torus L) (X i) (X k) ≤ 2*s) := by
      refine Finset.mem_filter.mpr ⟨i.property, k.val, k.property, ?_, ?_⟩
      · exact fun h => hki (Subtype.ext h)
      · simpa only [distance, OAI.HardSphere.project, OAI.HardSphere.torusDistance,
          dist_comm] using hd
    exact ⟨i.val, hmem, Subtype.ext rfl⟩

end SFLean.Full.W.THW046
