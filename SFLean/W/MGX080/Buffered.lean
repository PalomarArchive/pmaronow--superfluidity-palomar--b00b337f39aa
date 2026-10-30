module

public import SFLean.Full.Magnetic.OpenSetNodes
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology

namespace SFLean.Full.W.MGX080
open SFLean.Full.Magnetic SFLean.Full.Defs

theorem zero_not_mem_cell (N : ℕ) (M : Length) (hN : 1 ≤ N) :
    (0 : Paths.Configuration N M) ∉ cell N M := by
  let : Fact (0 < M.val) := ⟨M.property⟩
  rintro ⟨Y, hY, he⟩
  let i : Fin N := ⟨0, hN⟩
  have hz : ((Y i 0 : ℝ) : AddCircle M.val) = 0 :=
    congrArg (fun X : Paths.Configuration N M => X i 0) he
  have hYi := hY i 0
  have he0 := (AddCircle.coe_eq_zero_iff_of_mem_Ico ⟨hYi.1.le, hYi.2⟩).mp hz
  exact hYi.1.ne' he0

theorem domain_compl_nonempty (p : Problem) (hp : Valid p) : p.domainᶜ.Nonempty := by
  refine ⟨0, ?_⟩
  intro h
  exact zero_not_mem_cell p.N p.M hp.1 (hp.2.2.1 (subset_closure h))

theorem buffer_pos (n : ℕ) : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity

theorem buffered_subset (p : Problem) (n : ℕ) : buffered p n ⊆ p.domain := by
  intro X hX
  by_contra hn
  have hz := Metric.infDist_zero_of_mem (s := p.domainᶜ) hn
  have h := (buffer_pos n).trans hX
  rw [hz] at h
  exact (lt_irrefl 0) h

theorem buffered_open (p : Problem) (n : ℕ) : IsOpen (buffered p n) :=
  isOpen_lt continuous_const (Metric.continuous_infDist_pt p.domainᶜ)

theorem closure_buffered_subset (p : Problem) (n : ℕ) :
    closure (buffered p n) ⊆ p.domain := by
  have hle : closure (buffered p n) ⊆
      {X | (1 : ℝ) / ((n : ℝ) + 1) ≤ Metric.infDist X p.domainᶜ} :=
    closure_minimal (fun X h => (show (1 : ℝ) / ((n : ℝ) + 1) <
      Metric.infDist X p.domainᶜ from h).le)
      (isClosed_le continuous_const (Metric.continuous_infDist_pt _))
  intro X hX
  by_contra hn
  have h := (buffer_pos n).trans_le (hle hX)
  rw [Metric.infDist_zero_of_mem hn] at h
  exact (lt_irrefl 0) h

theorem buffered_valid (p : Problem) (hp : Valid p) (n : ℕ) :
    Valid (bufferedProblem p n) := by
  refine ⟨hp.1, buffered_open p n, ?_, hp.2.2.2.1, hp.2.2.2.2.1,
    hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, ?_⟩
  · exact (closure_buffered_subset p n).trans
      (subset_closure.trans hp.2.2.1)
  · intro X hX
    exact hp.2.2.2.2.2.2.2 X (buffered_subset p n hX)

theorem iUnion_buffered (p : Problem) (hp : Valid p) :
    (⋃ n, buffered p n) = p.domain := by
  apply Subset.antisymm
  · exact iUnion_subset (buffered_subset p)
  · intro X hX
    have hd : 0 < Metric.infDist X p.domainᶜ :=
      (hp.2.1.isClosed_compl.notMem_iff_infDist_pos (domain_compl_nonempty p hp)).mp
        (not_not.mpr hX)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hd
    exact mem_iUnion.mpr ⟨n, hn⟩

theorem iUnion_survival_buffered (p : Problem) (hp : Valid p) :
    (⋃ n, survival (bufferedProblem p n)) = survival p := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact fun s => buffered_subset p n (hn s)
  · intro x hx
    have hc : IsCompact (range x) := isCompact_range x.continuous
    obtain ⟨r, hr, hbound⟩ := hc.exists_forall_le'
      (Metric.continuous_infDist_pt p.domainᶜ).continuousOn
      (show ∀ X ∈ range x, 0 < Metric.infDist X p.domainᶜ from by
        rintro X ⟨s, rfl⟩
        exact (hp.2.1.isClosed_compl.notMem_iff_infDist_pos
          (domain_compl_nonempty p hp)).mp (not_not.mpr (hx s)))
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
    refine mem_iUnion.mpr ⟨n, ?_⟩
    intro s
    exact hn.trans_le (hbound (x s) (mem_range_self s))

theorem R06BufferedGeometryStatement_holds : R06BufferedGeometryStatement := by
  intro p hp
  exact ⟨fun n => ⟨buffered_open p n, closure_buffered_subset p n, buffered_valid p hp n⟩,
    iUnion_buffered p hp, iUnion_survival_buffered p hp⟩

end SFLean.Full.W.MGX080
