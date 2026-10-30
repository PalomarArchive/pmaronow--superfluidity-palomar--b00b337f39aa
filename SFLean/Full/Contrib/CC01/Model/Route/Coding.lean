module

public import SFLean.Full.Contrib.CC01.Model.Route.Geometry
public import SFLean.Full.Contrib.CC01.Stiffness.Routes
public import SFLean.W.F2LTO028.Measurable
public import SFLean.W.RTW001.AstarDictionary
public import SFLean.W.RTW002.H5cRealization

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace SFLean.Full.Contrib.CC01.Model.Route
open SFLean.Full.NCRI SFLean.Full.NCRI.Local
open SFLean.Full.Routes

theorem router_facts : RouterStatement :=
  SFLean.Full.Contrib.CC01.Stiffness.route_chapter.2.2.2.2.1

theorem area_valid (H : ℕ) (hH : 2^14 ≤ H) (x : Vertex)
    (B : Set Vertex) (ω : AreaSeed H) (P : List Vertex)
    (h : areaRouter H x B ω = some P) : isRoute P :=
  (router_facts.2.1 H hH x ω).1.1 B P h

theorem typed_stability {K : ℕ} {Ω : Type} (walk : Ω → List (Routes.Cell K))
    (router : Set (Routes.Cell K) → Ω → Option (List (Routes.Cell K)))
    (R Rc : ℕ) (Cch : ℝ)
    (hv : ∀ B ω P, router B ω = some P → isRoute P)
    (hs : RawStability walk router R Rc Cch)
    (ω ω' : Ω) (V B : Finset (Routes.Cell K)) (hB : B ⊆ V) :
    SFLean.Surgery.H5c (surgeryRouteMap walk router) R Rc Cch ω ω' V B := by
  have h := hs ω ω' V B hB
  have hA' : SFLean.Surgery.Astar (surgeryRouteMap walk router) Rc V ω ω' =
      overlap Rc V (walk ω) (walk ω') := by
    unfold SFLean.Surgery.Astar overlap
    congr 1
    ext x
    simp only [shared, Finset.mem_filter]
    constructor
    · rintro ⟨hx, hx', hP, hQ⟩
      exact ⟨hx, (SFLean.Full.W.RTW001.fieldGraph_approaches_iff V ⟨x,hx'⟩ _).mp hP,
        (SFLean.Full.W.RTW001.fieldGraph_approaches_iff V ⟨x,hx'⟩ _).mp hQ⟩
    · rintro ⟨hx, hP, hQ⟩
      exact ⟨hx, hx, (SFLean.Full.W.RTW001.fieldGraph_approaches_iff V ⟨x,hx⟩ _).mpr hP,
        (SFLean.Full.W.RTW001.fieldGraph_approaches_iff V ⟨x,hx⟩ _).mpr hQ⟩
  unfold SFLean.Surgery.H5c
  rw [hA']
  refine ⟨?_, ?_, ?_⟩
  · rw [SFLean.Full.W.RTW002.routeList_dictionary walk router hv]
    exact Finset.card_image_le.trans h.1
  · intro hz γ γ' B₁ B₂ h₁ h₂ hc₁ hc₂
    rw [SFLean.Full.W.RTW002.neighborhood_rawOutput] at hc₁ hc₂
    change (typedOutput (router (B₁ : Set (Routes.Cell K)) ω) = γ ∧
      typedOutput (router (B₂ : Set (Routes.Cell K)) ω') = γ') ↔
      (typedOutput (router (B : Set (Routes.Cell K)) ω) = γ ∧
      typedOutput (router (B : Set (Routes.Cell K)) ω') = γ')
    simp only [SFLean.Full.W.RTW002.typedOutput_eq_iff _ (fun P hp => hv _ _ P hp) _]
    exact h.2.1 hz B₁ B₂ _ _ h₁ h₂ ⟨hc₁,hc₂⟩
  · intro B₁ B₂ h₁ h₂
    have hc := h.2.2 B₁ B₂ h₁ h₂
    dsimp only [surgeryRouteMap]
    rw [SFLean.Surgery.JR,
      typedOutputDictionary K _ (fun P hp => hv _ _ P hp),
      typedOutputDictionary K _ (fun P hp => hv _ _ P hp),
      encounterDictionary, encounterDictionary]
    exact hc

def CodingAt (d : Context) (B : Concrete.Bundle d) : Prop :=
  let S := base d B.data
  StandardBorelSpace S.Skel ∧ S.envMeas = ⊤ ∧ IsProbabilityMeasure S.skelLaw ∧
  (∀ B γ, MeasurableSet {Γ | S.router.route B Γ = γ}) ∧
  (∀ l, MeasurableSet {Γ | S.router.skelCells Γ = l}) ∧
  (∀ a, Measurable (S.bad a)) ∧ (∀ a, Measurable (S.vulnerable a)) ∧
  (∀ E, SFLean.Surgery.H5a (S.rows E) S.router) ∧
  ∀ Γ Γ' V B, V ⊆ S.active → B ⊆ V →
    SFLean.Surgery.H5c S.router S.cmp.R S.cmp.Rc d.choices.constants.Cch Γ Γ' V B

theorem ready_coding (d : Context) (hd : d.ready) : CodingAt d (Concrete.readyBundle d hd) := by
  let S := base d (Concrete.readyBundle d hd).data
  have hH := height_ready d hd
  have hsource := hd.1.2.2 d.H hH (Concrete.corner d)
  obtain ⟨hsk, hr, hprob, _, _, _, _, _, _, _, _, _, hstab, _⟩ := hsource
  have hbor := Concrete.ready_borel_coding d hd
  have hrow := Concrete.ready_row_coding d hd
  letI : Countable S.Cell := hbor.2.1
  have hbad := SFLean.Full.W.F2LTO028.bad_vulnerable_measurable S rfl hbor.1
    hbor.2.2.2.2.2 hrow.2.2 (fun E => (hrow.2.1 E).1) (fun E => (hrow.2.1 E).2.2.1)
  refine ⟨hsk.1, rfl, hprob, ?_, ?_, fun a => (hbad a).1, fun a => (hbad a).2, ?_, ?_⟩
  · intro B γ
    change Finset Vertex at B
    change MeasurableSet {ω : AreaSeed d.H |
      typedOutput (areaRouter d.H (Concrete.corner d) (B : Set Vertex) ω) = γ}
    exact (hr.1 B) (show @MeasurableSet (Option (List Vertex)) ⊤
      {P | typedOutput P = γ} from trivial)
  · intro l
    exact hsk.2.1 (show @MeasurableSet (List Vertex) ⊤ {l} from trivial)
  · intro E B _ ω γ hγ v hv
    change Finset Vertex at B
    have hvraw := (SFLean.Full.W.RTW002.typedOutput_eq_iff _
      (fun P hp => area_valid d.H hH _ _ ω P hp) (some γ)).mp hγ
    change areaRouter d.H (Concrete.corner d) (B : Set Vertex) ω = some γ.cells at hvraw
    have hout := (router_facts.2.1 d.H hH (Concrete.corner d) ω).2 B _ hvraw
    exact ⟨cube_active d hd (SFLean.Full.W.RTW005.mem_cubeCells
      (hout.2.2.2.2.2 (hout.2.2.2.2.1 hv))), hout.1 hv⟩
  · intro ω ω' V B _ hB
    exact typed_stability _ _ _ _ _ (area_valid d.H hH (Concrete.corner d)) hstab
      ω ω' V B hB

theorem route_coding : RouteCodingStatement Concrete.F := by
  intro _ _ d hd
  change CodingAt d (Concrete.bundle d)
  exact (congrArg (CodingAt d) (Concrete.bundle_ready d hd)).mpr (ready_coding d hd)

end SFLean.Full.Contrib.CC01.Model.Route
