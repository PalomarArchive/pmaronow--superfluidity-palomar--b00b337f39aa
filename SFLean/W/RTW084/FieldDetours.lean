module

public import SFLean.W.RTW084.FieldTests

@[expose] public section

noncomputable section
open MeasureTheory
open scoped Classical

namespace SFLean.Full.W.RTW084
open SFLean.Full.Routes

theorem measurable_list_filter {Ω A : Type*} [MeasurableSpace Ω] [Countable A]
    [MeasurableSpace (List A)] [MeasurableSingletonClass (List A)]
    (p : Ω → A → Prop) [∀ ω, DecidablePred (p ω)]
    (hp : ∀ a, Measurable fun ω => p ω a) (L : List A) :
    Measurable fun ω => L.filter (p ω) := by
  classical
  induction L with
  | nil => exact measurable_const
  | cons a L ih =>
    have hc := (measurable_of_countable (List.cons a)).comp ih
    have hm : Measurable fun ω =>
        if p ω a then a :: L.filter (p ω) else L.filter (p ω) :=
      Measurable.ite (hp a).setOf hc ih
    simpa only [List.filter_cons, decide_eq_true_eq] using hm

theorem measurable_badIndices (W : List Vertex) :
    Measurable[_, ⊤] fun B : Set Vertex => badIndices B W := by
  let : MeasurableSpace (List ℕ) := ⊤
  exact measurable_list_filter _ (fun k => measurable_set_mem (atCell W k)) _

section
variable [MeasurableSpace (List Vertex)] [MeasurableSingletonClass (List Vertex)]

set_option maxHeartbeats 800000 in
theorem measurable_splice_at (W : List Vertex) (k : ℕ) :
    Measurable fun B : Set Vertex =>
      let C := component 1 B (atCell W k)
      let j := ((List.range W.length).filter fun l => atCell W l ∈ C).getLast?.getD k
      W.take (k-1) ++ shellPath C (atCell W (k-1)) (atCell W (j+1)) ++ W.drop (j+2) := by
  let : MeasurableSpace (List ℕ) := ⊤
  have hC := measurable_component 0 1 (atCell W k)
  have hj : Measurable fun B : Set Vertex =>
      ((List.range W.length).filter fun l =>
        atCell W l ∈ component 1 B (atCell W k)).getLast?.getD k :=
    (measurable_of_countable (fun L : List ℕ => L.getLast?.getD k)).comp
      (measurable_list_filter _
        (fun l => (measurable_set_mem (atCell W l)).comp hC) _)
  have hm : Measurable fun z : Set Vertex × ℕ =>
      W.take (k-1) ++ shellPath z.1 (atCell W (k-1)) (atCell W (z.2+1)) ++
        W.drop (z.2+2) := by
    apply measurable_from_prod_countable_left
    intro j
    exact (measurable_of_countable (fun V : List Vertex =>
      W.take (k-1) ++ V ++ W.drop (j+2))).comp
        (measurable_shellPath (atCell W (k-1)) (atCell W (j+1)))
  exact hm.comp (hC.prodMk hj)

theorem measurable_spliceStep :
    Measurable fun z : Set Vertex × List Vertex => spliceStep z.1 z.2 := by
  let : MeasurableSpace (List ℕ) := ⊤
  apply measurable_from_prod_countable_left
  intro W
  have hm : Measurable fun z : Set Vertex × List ℕ =>
      match z.2 with
      | [] => W
      | k :: _ =>
        let C := component 1 z.1 (atCell W k)
        let j := ((List.range W.length).filter fun l => atCell W l ∈ C).getLast?.getD k
        W.take (k-1) ++ shellPath C (atCell W (k-1)) (atCell W (j+1)) ++ W.drop (j+2) := by
    apply measurable_from_prod_countable_left
    intro I
    cases I with
    | nil => exact measurable_const
    | cons k ks => exact measurable_splice_at W k
  exact hm.comp (measurable_id.prodMk (measurable_badIndices W))

theorem measurable_detour :
    Measurable fun z : Set Vertex × List Vertex => detour z.1 z.2 := by
  have hn : ∀ n (W : List Vertex), Measurable fun B : Set Vertex => (spliceStep B)^[n] W := by
    intro n
    induction n with
    | zero => intro W; exact measurable_const
    | succ n ih =>
      intro W
      simpa only [Function.iterate_succ_apply', Function.comp_def, id_eq] using
        measurable_spliceStep.comp (measurable_id.prodMk (ih W))
  exact measurable_from_prod_countable_left (fun W => hn W.length W)

end
end SFLean.Full.W.RTW084
