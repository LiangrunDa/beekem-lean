module

public import Proofs.BeeKEM.Security.LiveController
public import Proofs.BeeKEM.Security.Numbered

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Data

open IdealSecret SingleChallenge

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n : Nat}
variable (D : Data U Ω P n)

theorem numbered : D.controller.Numbered State.rank where
  initial _ _ := le_rfl
  present s e := D.present s e
  unique s _ _ _ _ _ := s.unique
  grow k _ s r _ _ := (D.transition k s r).growth
  stable k _ s r _ _ := (D.transition k s r).progress.stable

theorem address (s : State U Ω P) (e : Nat) :
    e ∈ (D.sample s).seen ↔ ∃! addr : U × Nat, s.index addr.1 addr.2 = some e := by
  constructor
  · intro he
    obtain ⟨c, hc⟩ := D.indexed s he
    exact ⟨(_, c), hc, fun ⟨_, _⟩ h ↦ s.unique h hc⟩
  · rintro ⟨_, h, _⟩
    exact (D.resolves s h).1

theorem call_progress (k : Nat) (ω : Coins Ω (Bits n))
    (st : Controller.State U (State U Ω P) × Nat) (r : Request U) (v : Option Bool) :
    D.Progress st.1.1 (D.controller.source.game.call k ω st r v).state.1.1 := by
  cases r with
  | challenge u c => rcases v with _ | (_ | _) <;> exact Progress.refl _ _
  | reveal u c => rcases v with _ | (_ | _) <;> exact Progress.refl _ _
  | compromise u => rcases v with _ | (_ | _) <;> exact (D.transition k st.1.1 (.compromise u)).progress
  | _ => rcases v with _ | (_ | _) <;> exact (D.transition k st.1.1 _).progress

variable {D}

theorem Progress.lookup {s t : State U Ω P} (h : D.Progress s t)
    {u : U} {c e : Nat} (idx : s.index u c = some e) :
    D.controller.lookup t u c = D.controller.lookup s u c := by
  obtain ⟨present, own⟩ := D.resolves s idx
  have idx' := h.stable u c e idx
  obtain ⟨present', own'⟩ := D.resolves t idx'
  simp only [Controller.lookup, controller, idx, idx', Option.bind_some,
    present, own, present', own', and_self, ↓reduceIte]
  rw [h.extendsSample.output present]

variable {s t : Controller.State U (State U Ω P)}

theorem step_progress (h : D.controller.Step s t) : D.Progress s.1 t.1 := by
  obtain ⟨k, ω, j, r, b, rfl⟩ := h
  exact D.call_progress k ω (s, j) r _

theorem later_progress (h : Relation.ReflTransGen D.controller.Step s t) : D.Progress s.1 t.1 := by
  induction h with
  | refl => exact Progress.refl _ _
  | tail _ step ih => exact ih.trans (step_progress step)

theorem read_once {u : U} {c : Nat} {secret : Bits n}
    (got : D.controller.read s u c = some secret) :
    ∃ e, s.1.index u c = some e ∧
      ∀ t, Relation.ReflTransGen D.controller.Step (D.controller.fetch s u c).state t →
        t.1.index u c = some e ∧ D.controller.lookup t.1 u c = some secret ∧
        ∀ v d, t.1.index v d = some e → (v, d) = (u, c) ∧ D.controller.read t v d = none := by
  obtain ⟨fresh, e, _, idx, _⟩ := Controller.read_iff.mp got
  refine ⟨e, idx, ?_⟩
  intro t later
  have progress : D.Progress s.1 t.1 := later_progress (s := (D.controller.fetch s u c).state) later
  have fixed := progress.stable u c e idx
  refine ⟨fixed, ?_, ?_⟩
  · rw [progress.lookup idx]
    exact (ite_eq_right fresh).symm.trans got
  · intro v d alt
    have same := t.1.unique alt fixed
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact ⟨rfl, Controller.spent_forever got later⟩

end Proofs.BeeKEM.Security.Live.Data
