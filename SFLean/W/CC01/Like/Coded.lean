module

public import SFLean.W.CC01.Like.Reindex
public import SFLean.Statements.SkeletonB.Surgery

@[expose] public section

noncomputable section
open MeasureTheory Finset Function
open scoped ENNReal Classical

namespace SFLean.Full.W.CC01.Like
open SFLean.Surgery SFLean.SkeletonB

def codeEquiv {A : Type} [Fintype A] (c : A → ℕ) (s : Finset ℕ)
    (hinj : Injective c) (hs : univ.image c = s) : A ≃ s :=
  Equiv.ofBijective (fun i => ⟨c i, by rw [← hs]; exact mem_image.mpr ⟨i, mem_univ i, rfl⟩⟩)
    ⟨fun _ _ h => hinj (congrArg Subtype.val h), by
      intro i
      have hi : (i : ℕ) ∈ univ.image c := by rw [hs]; exact i.2
      obtain ⟨j, _, hj⟩ := mem_image.mp hi
      exact ⟨j, Subtype.ext hj⟩⟩

variable (S : SurgeryModel)

def rowEquiv (hc : S.MeasurableFamilyLaws) (E : S.Exp) : S.I E ≃ S.rowLabels E :=
  let h := hc.2.2.2.2.2.2.2.2.2 E
  codeEquiv (S.rowCode E) (S.rowLabels E) h.1 h.2.2.1

def slotEquiv (hc : S.MeasurableFamilyLaws) (E : S.Exp) : S.J E ≃ S.slotLabels E :=
  let h := hc.2.2.2.2.2.2.2.2.2 E
  codeEquiv (S.slotCode E) (S.slotLabels E) h.2.1 h.2.2.2.1

@[simp] theorem rowEquiv_val (hc : S.MeasurableFamilyLaws) (E : S.Exp) (i : S.I E) :
    (rowEquiv S hc E i : ℕ) = S.rowCode E i := rfl

@[simp] theorem slotEquiv_val (hc : S.MeasurableFamilyLaws) (E : S.Exp) (j : S.J E) :
    (slotEquiv S hc E j : ℕ) = S.slotCode E j := rfl

abbrev Stratum (ij : Finset ℕ × Finset ℕ) :=
  {E : S.Exp // (S.rowLabels E, S.slotLabels E) = ij}

def tableRows (ij : Finset ℕ × Finset ℕ) (E : S.Exp) : RowData ij.1 ij.2 S.Cell ℕ :=
  ⟨fun i => S.codedAnchor E i, fun i => S.codedGroup E i,
    fun i j => S.codedAccess E i j, S.active, S.mst, S.M⟩

def tableFiber (ij : Finset ℕ × Finset ℕ) (E : S.Exp) : Fiber ij.1 ij.2 S.Path :=
  ⟨fun i j => S.codedKernel ((E, i), j), fun i j => S.codedPermitted E i j,
    fun i k => S.codedCheck E i k⟩

theorem rows_ext {A B C D : Type} (R T : RowData A B C D)
    (ha : R.anch = T.anch) (hg : R.grp = T.grp) (hA : R.A = T.A)
    (hl : R.Λact = T.Λact) (hs : R.mstar = T.mstar) (hM : R.M = T.M) : R = T := by
  cases R; cases T; simp_all

theorem fiber_ext {A B P : Type} [MeasurableSpace P] (F H : Fiber A B P)
    (hK : F.K = H.K) (hp : F.permitted = H.permitted) (ho : F.ok = H.ok) : F = H := by
  cases F; cases H; simp_all

theorem rows_pull (hS : S.MatchingLaws) (E : S.Exp) :
    S.rows E = pullRows (rowEquiv S hS.1 E) (slotEquiv S hS.1 E)
      (tableRows S (S.rowLabels E, S.slotLabels E) E) := by
  obtain ⟨_, _, _, _, har, hij, _, _⟩ := hS.1.2.2.2.2.2.2.2.2.2 E
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hd, _⟩ := hS
  specialize hd E
  apply rows_ext
  · exact funext fun i => (har i).1
  · exact funext fun i => (har i).2
  · exact funext fun i => funext fun j => (hij i j).1
  · exact hd.1
  · exact hd.2.2.1
  · exact hd.2.1

theorem fiber_pull (hc : S.MeasurableFamilyLaws) (E : S.Exp) :
    S.fiber E = pullFiber (rowEquiv S hc E) (slotEquiv S hc E)
      (tableFiber S (S.rowLabels E, S.slotLabels E) E) := by
  obtain ⟨_, _, _, _, _, hij, ho, _⟩ := hc.2.2.2.2.2.2.2.2.2 E
  apply fiber_ext
  · exact funext fun i => funext fun j => (hij i j).2.1
  · exact funext fun i => funext fun j => (hij i j).2.2
  · exact funext fun i => funext fun k => ho i k

theorem table_finite (hS : S.MatchingLaws) (ij : Finset ℕ × Finset ℕ)
    (E : Stratum S ij) (i : ij.1) (j : ij.2) :
    IsFiniteMeasure ((tableFiber S ij E.1).K i j) := by
  rcases E with ⟨E, he⟩
  cases he
  obtain ⟨k, rfl⟩ := (rowEquiv S hS.1 E).surjective i
  obtain ⟨l, rfl⟩ := (slotEquiv S hS.1 E).surjective j
  have hdata := hS
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hf, _, _⟩ := hdata
  specialize hf E
  simpa only [fiber_pull S hS.1 E, pullFiber] using hf.2.1 k l

theorem table_check (hS : S.MatchingLaws) (ij : Finset ℕ × Finset ℕ)
    (E : Stratum S ij) (i k : ij.1) (hik : i ≠ k) :
    MeasurableSet ((tableFiber S ij E.1).ok i k) := by
  rcases E with ⟨E, he⟩
  cases he
  obtain ⟨j, rfl⟩ := (rowEquiv S hS.1 E).surjective i
  obtain ⟨l, rfl⟩ := (rowEquiv S hS.1 E).surjective k
  have hdata := hS
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hf, _, _⟩ := hdata
  specialize hf E
  have h := hf.2.2.2.2.1 j l (fun h => hik (congrArg (rowEquiv S hS.1 E) h))
  simpa only [fiber_pull S hS.1 E, pullFiber] using h

def codedState (hc : S.MeasurableFamilyLaws) (x : S.X) :
    State (S.rowLabels (S.exposed x)) (S.slotLabels (S.exposed x)) S.Path :=
  ⟨matching (rowEquiv S hc (S.exposed x)) (slotEquiv S hc (S.exposed x))
    (S.decode x).matching, (S.decode x).paths ∘ (rowEquiv S hc (S.exposed x)).symm⟩

theorem coded_paths (hc : S.MeasurableFamilyLaws)
    (hr : ∀ x, S.embed (S.exposed x) (S.decode x) = x) (x : S.X)
    (i : S.rowLabels (S.exposed x)) :
    (codedState S hc x).paths i = S.pathsCode x i := by
  obtain ⟨j, rfl⟩ := (rowEquiv S hc (S.exposed x)).surjective i
  obtain ⟨_, _, _, _, _, _, _, hread⟩ := hc.2.2.2.2.2.2.2.2.2 (S.exposed x)
  have h := (hread (S.decode x) j).2
  rw [hr x] at h
  simpa [codedState] using h.symm

theorem coded_matching (hc : S.MeasurableFamilyLaws)
    (hr : ∀ x, S.embed (S.exposed x) (S.decode x) = x) (x : S.X)
    (i : S.rowLabels (S.exposed x)) :
    ((codedState S hc x).matching i : ℕ) = S.matchingCode x i := by
  obtain ⟨j, rfl⟩ := (rowEquiv S hc (S.exposed x)).surjective i
  obtain ⟨_, _, _, _, _, _, _, hread⟩ := hc.2.2.2.2.2.2.2.2.2 (S.exposed x)
  have h := (hread (S.decode x) j).1
  rw [hr x] at h
  simpa [codedState] using h.symm

def fixedState (hc : S.MeasurableFamilyLaws) {ij : Finset ℕ × Finset ℕ}
    (x : S.X) (h : (S.rowLabels (S.exposed x), S.slotLabels (S.exposed x)) = ij) :
    State ij.1 ij.2 S.Path :=
  Eq.mp (congrArg (fun ij : Finset ℕ × Finset ℕ => State ij.1 ij.2 S.Path) h)
    (codedState S hc x)

theorem fixed_paths (hc : S.MeasurableFamilyLaws)
    (hr : ∀ x, S.embed (S.exposed x) (S.decode x) = x)
    {ij : Finset ℕ × Finset ℕ} (x : S.X)
    (h : (S.rowLabels (S.exposed x), S.slotLabels (S.exposed x)) = ij) (i : ij.1) :
    (fixedState S hc x h).paths i = S.pathsCode x i := by
  cases h
  exact coded_paths S hc hr x i

theorem fixed_matching (hc : S.MeasurableFamilyLaws)
    (hr : ∀ x, S.embed (S.exposed x) (S.decode x) = x)
    {ij : Finset ℕ × Finset ℕ} (x : S.X)
    (h : (S.rowLabels (S.exposed x), S.slotLabels (S.exposed x)) = ij) (i : ij.1) :
    ((fixedState S hc x h).matching i : ℕ) = S.matchingCode x i := by
  cases h
  exact coded_matching S hc hr x i

theorem fixed_likelihood (hS : S.MatchingLaws) {ij : Finset ℕ × Finset ℕ}
    (x : S.X) (h : (S.rowLabels (S.exposed x), S.slotLabels (S.exposed x)) = ij)
    (a : ℕ) (Γ : S.Skel) :
    likelihoodENN S.geom (S.rows (S.exposed x)) (S.fiber (S.exposed x)) S.router
      a Γ (S.decode x).matching (S.decode x).paths =
    likelihoodENN S.geom (tableRows S ij (S.exposed x)) (tableFiber S ij (S.exposed x))
      S.router a Γ (fixedState S hS.1 x h).matching (fixedState S hS.1 x h).paths := by
  cases h
  let E := S.exposed x
  let e := rowEquiv S hS.1 E
  let f := slotEquiv S hS.1 E
  let R := tableRows S (S.rowLabels E, S.slotLabels E) E
  let F := tableFiber S (S.rowLabels E, S.slotLabels E) E
  have hp : (codedState S hS.1 x).paths ∘ e = (S.decode x).paths := by
    funext i
    simp [codedState, e, E]
  have ht := likelihood_pull e f R F
    (table_check S hS _ ⟨E, rfl⟩) (table_finite S hS _ ⟨E, rfl⟩)
    S.geom S.router a Γ (S.decode x).matching (codedState S hS.1 x).paths
  rw [hp, ← rows_pull S hS E, ← fiber_pull S hS.1 E] at ht
  exact ht

end SFLean.Full.W.CC01.Like
