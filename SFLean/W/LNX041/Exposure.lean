module

public import SFLean.Full.NCRI.LocalNodes

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace SFLean.Full.W.LNX041
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem labelList_countable (p : Parameters) : Countable (LabelList p) := by
  apply Function.Injective.countable (f := LabelList.entries)
  intro a b h
  cases a
  cases b
  cases h
  rfl

def frozenCode {N : ℕ} (q : Unit ⊕ (Fin N × Path)) : ℕ × Path :=
  match q with
  | Sum.inl _ => (0, ContinuousMap.const Time 0)
  | Sum.inr z => (z.1.val + 1, z.2)

theorem frozenCode_injective {N : ℕ} :
    Function.Injective (frozenCode (N := N)) := by
  intro x y h
  rcases x with x | x <;> rcases y with y | y
  · cases x
    cases y
    rfl
  · simp [frozenCode] at h
  · simp [frozenCode] at h
  · have h' : x = y := by
      simpa only [frozenCode, Prod.mk.injEq, Nat.add_left_inj, Fin.val_inj,
        Prod.ext_iff] using h
    exact congrArg Sum.inr h'

theorem frozenCode_measurable {N : ℕ} : Measurable (frozenCode (N := N)) := by
  apply measurable_fun_sum
  · exact measurable_const
  · exact ((measurable_from_top : Measurable (fun j : Fin N => j.val + 1)).comp
      measurable_fst).prodMk measurable_snd

theorem exposed_graph_measurable (p : Parameters) (hex : Measurable (expose p)) :
    MeasurableSet {q : Exposed p × Marked p | expose p q.2 = q.1} := by
  let : Countable (LabelList p) := labelList_countable p
  let code : Exposed p → Row p → ℕ × Path := fun e i => frozenCode (e.2.2.2 i)
  have hcode : Measurable code := Measurable.of_eval fun i =>
    frozenCode_measurable.comp ((measurable_pi_apply i).comp measurable_snd.snd.snd)
  have hinj : Function.Injective (fun f : Row p → Unit ⊕ (Row p × Path) =>
      fun i => frozenCode (f i)) := by
    intro f g h
    exact funext fun i => frozenCode_injective (congrFun h i)
  have hsource : Measurable (fun q : Exposed p × Marked p => expose p q.2) :=
    hex.comp measurable_snd
  have htarget : Measurable (Prod.fst : Exposed p × Marked p → Exposed p) := measurable_fst
  have hcuts := measurableSet_eq_fun hsource.fst htarget.fst
  have hbits := measurableSet_eq_fun hsource.snd.fst htarget.snd.fst
  have hlists := measurableSet_eq_fun hsource.snd.snd.fst htarget.snd.snd.fst
  have hfrozen := measurableSet_eq_fun (hcode.comp hsource) (hcode.comp htarget)
  convert hcuts.inter (hbits.inter (hlists.inter hfrozen)) using 1
  ext q
  simp only [mem_ofPred_eq, mem_inter_iff, Prod.ext_iff, code, Function.comp_apply,
    hinj.eq_iff]

end SFLean.Full.W.LNX041
