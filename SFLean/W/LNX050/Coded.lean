module

public import SFLean.W.LNX050.Reindex
public import SFLean.Statements.SkeletonB.Model

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace SFLean.Full.W.LNX050
open SFLean.Surgery SFLean.SkeletonB

def labelEquiv {I : Type} [Fintype I] (c : I → ℕ) (s : Finset ℕ)
    (hi : Function.Injective c) (hs : Finset.univ.image c = s) : I ≃ s :=
  Equiv.ofBijective (fun i => ⟨c i, by
      rw [← hs]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)
    ⟨fun _ _ h => hi (congrArg Subtype.val h), by
      intro j
      have hj : (j : ℕ) ∈ Finset.univ.image c := by simpa only [hs] using j.2
      obtain ⟨i, _, he⟩ := Finset.mem_image.mp hj
      exact ⟨i, Subtype.ext he⟩⟩

variable (S : SurgeryModel)

def rowEquiv (h : S.MeasurableFamilyLaws) (e : S.Exp) : S.I e ≃ S.rowLabels e :=
  labelEquiv (S.rowCode e) (S.rowLabels e)
    (h.2.2.2.2.2.2.2.2.2 e).1 (h.2.2.2.2.2.2.2.2.2 e).2.2.1

def slotEquiv (h : S.MeasurableFamilyLaws) (e : S.Exp) : S.J e ≃ S.slotLabels e :=
  labelEquiv (S.slotCode e) (S.slotLabels e)
    (h.2.2.2.2.2.2.2.2.2 e).2.1 (h.2.2.2.2.2.2.2.2.2 e).2.2.2.1

theorem rowEquiv_val (h : S.MeasurableFamilyLaws) (e : S.Exp) (i : S.I e) :
    (rowEquiv S h e i : ℕ) = S.rowCode e i := rfl

theorem slotEquiv_val (h : S.MeasurableFamilyLaws) (e : S.Exp) (i : S.J e) :
    (slotEquiv S h e i : ℕ) = S.slotCode e i := rfl

theorem rowEquiv_symm_val (h : S.MeasurableFamilyLaws) (e : S.Exp)
    (i : S.rowLabels e) : S.rowCode e ((rowEquiv S h e).symm i) = i := by
  simpa only [rowEquiv_val] using
    congrArg Subtype.val ((rowEquiv S h e).apply_symm_apply i)

theorem slotEquiv_symm_val (h : S.MeasurableFamilyLaws) (e : S.Exp)
    (i : S.slotLabels e) : S.slotCode e ((slotEquiv S h e).symm i) = i := by
  simpa only [slotEquiv_val] using
    congrArg Subtype.val ((slotEquiv S h e).apply_symm_apply i)

def codedRows (e : S.Exp) (ij : Finset ℕ × Finset ℕ) : RowData ij.1 ij.2 S.Cell ℕ :=
  ⟨fun i => S.codedAnchor e i, fun i => S.codedGroup e i,
    fun i j => S.codedAccess e i j, S.active, S.mst, S.M⟩

def codedFiber (e : S.Exp) (ij : Finset ℕ × Finset ℕ) : Fiber ij.1 ij.2 S.Path :=
  ⟨fun i j => S.codedKernel ((e,i),j), fun i j => S.codedPermitted e i j,
    fun i k => S.codedCheck e i k⟩

theorem reRows_coded (hM : S.MatchingLaws) (e : S.Exp) :
    reRows (rowEquiv S hM.1 e).symm (slotEquiv S hM.1 e).symm (S.rows e) =
      codedRows S e (S.rowLabels e, S.slotLabels e) := by
  have hc := hM.1.2.2.2.2.2.2.2.2.2 e
  have hMcopy := hM
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hr, _⟩ := hMcopy
  have ha : (S.rows e).anch ∘ (rowEquiv S hM.1 e).symm =
      fun i : S.rowLabels e => S.codedAnchor e i := by
    funext i
    rw [Function.comp_apply]
    rw [(hc.2.2.2.2.1 _).1, rowEquiv_symm_val]
  have hg : (S.rows e).grp ∘ (rowEquiv S hM.1 e).symm =
      fun i : S.rowLabels e => S.codedGroup e i := by
    funext i
    rw [Function.comp_apply]
    rw [(hc.2.2.2.2.1 _).2, rowEquiv_symm_val]
  have hA : (fun i j => (S.rows e).A ((rowEquiv S hM.1 e).symm i)
      ((slotEquiv S hM.1 e).symm j)) =
      fun (i : S.rowLabels e) (j : S.slotLabels e) => S.codedAccess e i j := by
    funext i j
    rw [(hc.2.2.2.2.2.1 _ _).1, rowEquiv_symm_val, slotEquiv_symm_val]
  unfold reRows codedRows
  rw [ha, hg, hA, (hr e).1, (hr e).2.1, (hr e).2.2.1]

theorem reFiber_coded (h : S.MeasurableFamilyLaws) (e : S.Exp) :
    reFiber (rowEquiv S h e).symm (slotEquiv S h e).symm (S.fiber e) =
      codedFiber S e (S.rowLabels e, S.slotLabels e) := by
  have hc := h.2.2.2.2.2.2.2.2.2 e
  have hk : (fun i j => (S.fiber e).K ((rowEquiv S h e).symm i)
      ((slotEquiv S h e).symm j)) =
      fun (i : S.rowLabels e) (j : S.slotLabels e) => S.codedKernel ((e,i),j) := by
    funext i j
    rw [(hc.2.2.2.2.2.1 _ _).2.1, rowEquiv_symm_val, slotEquiv_symm_val]
  have hp : (fun i j => (S.fiber e).permitted ((rowEquiv S h e).symm i)
      ((slotEquiv S h e).symm j)) =
      fun (i : S.rowLabels e) (j : S.slotLabels e) => S.codedPermitted e i j := by
    funext i j
    rw [(hc.2.2.2.2.2.1 _ _).2.2, rowEquiv_symm_val, slotEquiv_symm_val]
  have hcheck : (fun i k => (S.fiber e).ok ((rowEquiv S h e).symm i)
      ((rowEquiv S h e).symm k)) =
      fun (i k : S.rowLabels e) => S.codedCheck e i k := by
    funext i k
    rw [hc.2.2.2.2.2.2.1, rowEquiv_symm_val, rowEquiv_symm_val]
  unfold reFiber codedFiber
  rw [hk, hp, hcheck]

def codedState (hM : S.MatchingLaws) (x : S.X) :
    State (S.rowLabels (S.exposed x)) (S.slotLabels (S.exposed x)) S.Path :=
  ⟨reMatching (rowEquiv S hM.1 (S.exposed x)).symm
    (slotEquiv S hM.1 (S.exposed x)).symm (S.decode x).matching,
    (S.decode x).paths ∘ (rowEquiv S hM.1 (S.exposed x)).symm⟩

theorem codedState_paths (hM : S.MatchingLaws) (hcon : S.ConstructionLaws)
    (x : S.X) (i : S.rowLabels (S.exposed x)) :
    (codedState S hM x).paths i = S.pathsCode x i := by
  have hc := hM.1.2.2.2.2.2.2.2.2.2 (S.exposed x)
  have hp := (hc.2.2.2.2.2.2.2 (S.decode x)
    ((rowEquiv S hM.1 (S.exposed x)).symm i)).2
  rw [hcon.2.2 x, rowEquiv_symm_val] at hp
  exact hp.symm

theorem codedState_matching (hM : S.MatchingLaws) (hcon : S.ConstructionLaws)
    (x : S.X) (i : S.rowLabels (S.exposed x)) :
    ((codedState S hM x).matching i : ℕ) = S.matchingCode x i := by
  have hc := hM.1.2.2.2.2.2.2.2.2.2 (S.exposed x)
  have hp := (hc.2.2.2.2.2.2.2 (S.decode x)
    ((rowEquiv S hM.1 (S.exposed x)).symm i)).1
  rw [hcon.2.2 x, rowEquiv_symm_val] at hp
  change ((slotEquiv S hM.1 (S.exposed x))
    ((S.decode x).matching ((rowEquiv S hM.1 (S.exposed x)).symm i)) : ℕ) = _
  rw [slotEquiv_val]
  exact hp.symm

theorem codedLikelihood (hM : S.MatchingLaws) (x : S.X) (Γ : S.Skel) (a : ℕ) :
    likelihoodENN S.geom
      (codedRows S (S.exposed x) (S.rowLabels (S.exposed x), S.slotLabels (S.exposed x)))
      (codedFiber S (S.exposed x) (S.rowLabels (S.exposed x), S.slotLabels (S.exposed x)))
      S.router a Γ (codedState S hM x).matching (codedState S hM x).paths =
    likelihoodENN S.geom (S.rows (S.exposed x)) (S.fiber (S.exposed x)) S.router a Γ
      (S.decode x).matching (S.decode x).paths := by
  have hf := hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (S.exposed x)
  have ht := reLikelihood (rowEquiv S hM.1 (S.exposed x)).symm
    (slotEquiv S hM.1 (S.exposed x)).symm S.geom (S.rows (S.exposed x))
    (S.fiber (S.exposed x)) hf.2.1 hf.2.2.2.2.1 S.router a Γ
      (S.decode x).matching (S.decode x).paths
  rw [reRows_coded S hM, reFiber_coded S hM.1] at ht
  exact ht

abbrev LabelStratum (ij : Finset ℕ × Finset ℕ) :=
  {e : S.Exp // (S.rowLabels e, S.slotLabels e) = ij}

def fixedState (hM : S.MatchingLaws) {ij : Finset ℕ × Finset ℕ} (x : S.X)
    (h : (S.rowLabels (S.exposed x), S.slotLabels (S.exposed x)) = ij) :
    State ij.1 ij.2 S.Path :=
  Eq.mp (congrArg (fun ij : Finset ℕ × Finset ℕ => State ij.1 ij.2 S.Path) h)
    (codedState S hM x)

theorem fixedState_paths (hM : S.MatchingLaws) (hcon : S.ConstructionLaws)
    {ij : Finset ℕ × Finset ℕ} (x : S.X)
    (h : (S.rowLabels (S.exposed x), S.slotLabels (S.exposed x)) = ij) (i : ij.1) :
    (fixedState S hM x h).paths i = S.pathsCode x i := by
  cases h
  exact codedState_paths S hM hcon x i

theorem fixedState_matching (hM : S.MatchingLaws) (hcon : S.ConstructionLaws)
    {ij : Finset ℕ × Finset ℕ} (x : S.X)
    (h : (S.rowLabels (S.exposed x), S.slotLabels (S.exposed x)) = ij) (i : ij.1) :
    ((fixedState S hM x h).matching i : ℕ) = S.matchingCode x i := by
  cases h
  exact codedState_matching S hM hcon x i

theorem fixedState_likelihood (hM : S.MatchingLaws) {ij : Finset ℕ × Finset ℕ}
    (x : S.X) (h : (S.rowLabels (S.exposed x), S.slotLabels (S.exposed x)) = ij)
    (Γ : S.Skel) (a : ℕ) :
    likelihoodENN S.geom (codedRows S (S.exposed x) ij) (codedFiber S (S.exposed x) ij)
      S.router a Γ (fixedState S hM x h).matching (fixedState S hM x h).paths =
    likelihoodENN S.geom (S.rows (S.exposed x)) (S.fiber (S.exposed x)) S.router a Γ
      (S.decode x).matching (S.decode x).paths := by
  cases h
  exact codedLikelihood S hM x Γ a

theorem codedKernel_finite (hM : S.MatchingLaws) (ij : Finset ℕ × Finset ℕ)
    (e : LabelStratum S ij) (i : ij.1) (j : ij.2) :
    IsFiniteMeasure (S.codedKernel ((e.1,i),j)) := by
  rcases e with ⟨e, he⟩
  cases he
  have hf := hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 e
  have hc := hM.1.2.2.2.2.2.2.2.2.2 e
  have hfin := hf.2.1 ((rowEquiv S hM.1 e).symm i) ((slotEquiv S hM.1 e).symm j)
  rw [(hc.2.2.2.2.2.1 _ _).2.1, rowEquiv_symm_val, slotEquiv_symm_val] at hfin
  exact hfin

end SFLean.Full.W.LNX050
