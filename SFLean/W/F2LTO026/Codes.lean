module

public import SFLean.Full.Fix2.LTOR.SurgeryBridge

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.F2LTO026
open SFLean.Full.Torus SFLean.Full.Fix2.LTOR

theorem encoding_family {c : Choices} {p : SlabParams} {A : SurgeryAdapter p}
    (h : EncodingAgreementV2 c p A) : (model A).MeasurableFamilyLaws := by
  rcases h with ⟨_, _, _, _, _, _, _, _, hf, _⟩
  exact hf

theorem encoding_structure {c : Choices} {p : SlabParams} {A : SurgeryAdapter p}
    (h : EncodingAgreementV2 c p A) : StructuralMatchingV2 (model A) := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, hs, _⟩
  exact hs

theorem encoding_scalars {c : Choices} {p : SlabParams} {A : SurgeryAdapter p}
    (h : EncodingAgreementV2 c p A) :
    (model A).cmp.Rint = 123 ∧ (model A).cmp.Cint = 247^3 ∧
    ((model A).cmp.zlo : ℝ) = zminus p ∧ ((model A).cmp.zhi : ℝ) = zplus p ∧
    ((model A).cmp.η1 : ℝ) = c.Ct * D p^(-1/4 : ℝ) ∧
    ((model A).cmp.ηglob : ℝ) = 247^3*p.m*p.M*c.Ct*D p^(-1/4 : ℝ) := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, hR, hC, _, _, hz, hz', hη, hη', _⟩
  exact ⟨hR, hC, hz, hz', hη, hη'⟩

theorem encoding_geometry {c : Choices} {p : SlabParams} {A : SurgeryAdapter p}
    (h : EncodingAgreementV2 c p A) (v w : Cell p) :
    (model A).geom.dist (A.cellEquiv v) (A.cellEquiv w) = cellDist p v w ∧
    ((model A).geom.face (A.cellEquiv v) (A.cellEquiv w) ↔ face p v w) := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hg, _⟩
  exact hg v w

theorem encoding_tables {c : Choices} {p : SlabParams} {A : SurgeryAdapter p}
    (h : EncodingAgreementV2 c p A) (E : Exposed p) (hE : attained p E) :
    (model A).rowLabels (A.expEquiv E) = (rows p E).image Fin.val ∧
    (model A).slotLabels (A.expEquiv E) = (slots p E).image Fin.val ∧
    ∀ i ∈ rows p E,
      (model A).codedAnchor (A.expEquiv E) i.val = A.cellEquiv (anchor p E i) ∧
      (model A).codedGroup (A.expEquiv E) i.val = groupIndex p E i ∧
      ∀ j ∈ slots p E,
        (model A).codedAccess (A.expEquiv E) i.val j.val = decide (accessibleV2 p E i j) ∧
        (model A).codedKernel ((A.expEquiv E, i.val), j.val) =
          (rowKernel p E i j).map A.pathEquiv ∧
        (model A).codedPermitted (A.expEquiv E) i.val j.val =
          A.pathEquiv '' permitted p E i j := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, ht, _⟩
  exact ht E hE

theorem encoding_checks {c : Choices} {p : SlabParams} {A : SurgeryAdapter p}
    (h : EncodingAgreementV2 c p A) (E : Exposed p) (hE : attained p E)
    (i k : Row p) (ω η : RowPath p) :
    (A.pathEquiv ω, A.pathEquiv η) ∈
      (model A).codedCheck (A.expEquiv E) i.val k.val ↔ pass p E i k ω η := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, ht, _⟩
  exact ht E hE i k ω η

theorem code_exists {I : Type} [Fintype I] {n : ℕ} (s : Finset (Fin n))
    (f : I → ℕ) (h : Finset.univ.image f = s.image Fin.val) (i : I) :
    ∃ j : s, j.val.val = f i := by
  have hi : f i ∈ s.image Fin.val := h ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hi
  exact ⟨⟨j, hj⟩, he⟩

def codeEquiv {I : Type} [Fintype I] {n : ℕ} (s : Finset (Fin n))
    (f : I → ℕ) (hf : Function.Injective f)
    (h : Finset.univ.image f = s.image Fin.val) : I ≃ s :=
  Equiv.ofBijective (fun i => (code_exists s f h i).choose) ⟨by
    intro i k hik
    apply hf
    exact (code_exists s f h i).choose_spec.symm.trans
      ((congrArg (fun j : s => j.val.val) hik).trans (code_exists s f h k).choose_spec), by
    intro j
    have hj : j.val.val ∈ Finset.univ.image f :=
      h ▸ Finset.mem_image.mpr ⟨j.val, j.property, rfl⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hj
    refine ⟨i, ?_⟩
    apply Subtype.ext
    apply Fin.ext
    exact (code_exists s f h i).choose_spec.trans hi⟩

theorem codeEquiv_val {I : Type} [Fintype I] {n : ℕ} (s : Finset (Fin n))
    (f : I → ℕ) (hf : Function.Injective f)
    (h : Finset.univ.image f = s.image Fin.val) (i : I) :
    (codeEquiv s f hf h i).val.val = f i :=
  (code_exists s f h i).choose_spec

def rowEquiv {c : Choices} {p : SlabParams} {A : SurgeryAdapter p}
    (h : EncodingAgreementV2 c p A) (E : Exposed p) (hE : attained p E) :
    (model A).I (A.expEquiv E) ≃ rows p E := by
  letI := (model A).rowFinite (A.expEquiv E)
  exact codeEquiv (rows p E) ((model A).rowCode (A.expEquiv E))
    ((encoding_family h).2.2.2.2.2.2.2.2.2 (A.expEquiv E)).1
    (((encoding_family h).2.2.2.2.2.2.2.2.2 (A.expEquiv E)).2.2.1.trans
      (encoding_tables h E hE).1)

def slotEquiv {c : Choices} {p : SlabParams} {A : SurgeryAdapter p}
    (h : EncodingAgreementV2 c p A) (E : Exposed p) (hE : attained p E) :
    (model A).J (A.expEquiv E) ≃ slots p E := by
  letI := (model A).slotFinite (A.expEquiv E)
  exact codeEquiv (slots p E) ((model A).slotCode (A.expEquiv E))
    ((encoding_family h).2.2.2.2.2.2.2.2.2 (A.expEquiv E)).2.1
    (((encoding_family h).2.2.2.2.2.2.2.2.2 (A.expEquiv E)).2.2.2.1.trans
      (encoding_tables h E hE).2.1)

theorem rowEquiv_val {c : Choices} {p : SlabParams} {A : SurgeryAdapter p}
    (h : EncodingAgreementV2 c p A) (E : Exposed p) (hE : attained p E)
    (i : (model A).I (A.expEquiv E)) :
    (rowEquiv h E hE i).val.val = (model A).rowCode (A.expEquiv E) i := by
  letI := (model A).rowFinite (A.expEquiv E)
  exact codeEquiv_val _ _ _ _ i

theorem slotEquiv_val {c : Choices} {p : SlabParams} {A : SurgeryAdapter p}
    (h : EncodingAgreementV2 c p A) (E : Exposed p) (hE : attained p E)
    (j : (model A).J (A.expEquiv E)) :
    (slotEquiv h E hE j).val.val = (model A).slotCode (A.expEquiv E) j := by
  letI := (model A).slotFinite (A.expEquiv E)
  exact codeEquiv_val _ _ _ _ j

theorem row_anchor {c : Choices} {p : SlabParams} {A : SurgeryAdapter p}
    (h : EncodingAgreementV2 c p A) (E : Exposed p) (hE : attained p E)
    (i : (model A).I (A.expEquiv E)) :
    ((model A).rows (A.expEquiv E)).anch i =
      A.cellEquiv (anchor p E (rowEquiv h E hE i).val) := by
  have hc := (encoding_family h).2.2.2.2.2.2.2.2.2 (A.expEquiv E)
  have ht := ((encoding_tables h E hE).2.2 _ (rowEquiv h E hE i).property).1
  rw [rowEquiv_val] at ht
  exact (hc.2.2.2.2.1 i).1.trans ht

theorem row_access {c : Choices} {p : SlabParams} {A : SurgeryAdapter p}
    (h : EncodingAgreementV2 c p A) (E : Exposed p) (hE : attained p E)
    (i : (model A).I (A.expEquiv E)) (j : (model A).J (A.expEquiv E)) :
    ((model A).rows (A.expEquiv E)).A i j =
      decide (accessibleV2 p E (rowEquiv h E hE i).val (slotEquiv h E hE j).val) := by
  have hc := (encoding_family h).2.2.2.2.2.2.2.2.2 (A.expEquiv E)
  have ht := (((encoding_tables h E hE).2.2 _ (rowEquiv h E hE i).property).2.2
    _ (slotEquiv h E hE j).property).1
  rw [rowEquiv_val, slotEquiv_val] at ht
  exact (hc.2.2.2.2.2.1 i j).1.trans ht

theorem row_kernel {c : Choices} {p : SlabParams} {A : SurgeryAdapter p}
    (h : EncodingAgreementV2 c p A) (E : Exposed p) (hE : attained p E)
    (i : (model A).I (A.expEquiv E)) (j : (model A).J (A.expEquiv E)) :
    ((model A).fiber (A.expEquiv E)).K i j =
      (rowKernel p E (rowEquiv h E hE i).val (slotEquiv h E hE j).val).map A.pathEquiv := by
  have hc := (encoding_family h).2.2.2.2.2.2.2.2.2 (A.expEquiv E)
  have ht := (((encoding_tables h E hE).2.2 _ (rowEquiv h E hE i).property).2.2
    _ (slotEquiv h E hE j).property).2.1
  rw [rowEquiv_val, slotEquiv_val] at ht
  exact (hc.2.2.2.2.2.1 i j).2.1.trans ht

theorem row_permitted {c : Choices} {p : SlabParams} {A : SurgeryAdapter p}
    (h : EncodingAgreementV2 c p A) (E : Exposed p) (hE : attained p E)
    (i : (model A).I (A.expEquiv E)) (j : (model A).J (A.expEquiv E)) :
    ((model A).fiber (A.expEquiv E)).permitted i j =
      A.pathEquiv '' permitted p E (rowEquiv h E hE i).val (slotEquiv h E hE j).val := by
  have hc := (encoding_family h).2.2.2.2.2.2.2.2.2 (A.expEquiv E)
  have ht := (((encoding_tables h E hE).2.2 _ (rowEquiv h E hE i).property).2.2
    _ (slotEquiv h E hE j).property).2.2
  rw [rowEquiv_val, slotEquiv_val] at ht
  exact (hc.2.2.2.2.2.1 i j).2.2.trans ht

theorem row_checks {c : Choices} {p : SlabParams} {A : SurgeryAdapter p}
    (h : EncodingAgreementV2 c p A) (E : Exposed p) (hE : attained p E)
    (i k : (model A).I (A.expEquiv E)) (ω η : RowPath p) :
    (A.pathEquiv ω, A.pathEquiv η) ∈ ((model A).fiber (A.expEquiv E)).ok i k ↔
      pass p E (rowEquiv h E hE i).val (rowEquiv h E hE k).val ω η := by
  have hc := (encoding_family h).2.2.2.2.2.2.2.2.2 (A.expEquiv E)
  rw [hc.2.2.2.2.2.2.1 i k]
  have ht := encoding_checks h E hE (rowEquiv h E hE i).val (rowEquiv h E hE k).val ω η
  rwa [rowEquiv_val, rowEquiv_val] at ht

def pathMeasurableEquiv {c : Choices} {p : SlabParams} {A : SurgeryAdapter p}
    (h : EncodingAgreementV2 c p A) : RowPath p ≃ᵐ (model A).Path where
  toEquiv := A.pathEquiv
  measurable_toFun := h.2.2.2.2.1
  measurable_invFun := h.2.2.2.2.2.1

end SFLean.Full.W.F2LTO026
