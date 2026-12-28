module

public import Proofs.BeeKEM.Security.LiveAgreementReplay

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

open List IdealSecret SingleChallenge

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n : Nat}

namespace StableLog

def references (valid : View) : Query U → Bool
  | .compromise _ s => decide (s ⊆ valid)
  | .challenge _ _ i => decide (0 < i → i ∈ valid)
  | _ => true

def check (g d : DAG) (front tail : List (Query U)) : Bool :=
  let valid := generated front
  let old := Roster.events front
  decide (∀ i ∈ valid, g.past i = d.past i ∧ d.past i ⊆ valid) &&
    (Roster.events (front ++ tail)).all (fun e ↦ decide (e.1 ∈ valid → e ∈ old)) &&
    front.all (references valid)

theorem check_iff (g d : DAG) (front tail : List (Query U)) :
    check g d front tail = true ↔ StableLog g d front (front ++ tail) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  constructor
  · rintro ⟨⟨graph,ops⟩,refs⟩
    refine ⟨⟨tail,rfl⟩,fun _ mem ↦ (mem_generated.mp mem).1,
      fun i hi ↦ (graph i hi).1,fun i hi ↦ (graph i hi).2,
      fun i hi e mem ↦ ops (i,e) mem hi,?_,?_⟩
    · intro x s leak
      exact of_decide_eq_true (refs (.compromise x s) leak)
    intro u c i asked
    exact of_decide_eq_true (refs (.challenge u c i) asked)
  intro h
  refine ⟨⟨fun i hi ↦ ⟨h.same i hi,h.closed i hi⟩,?_⟩,?_⟩
  · rintro ⟨i,e⟩ mem hi
    exact h.events i hi e mem
  intro q mem
  cases q with
  | compromise x s => exact decide_eq_true (h.leak x s mem)
  | challenge u c i => exact decide_eq_true (h.challenge u c i mem)
  | _ => rfl

def audit (d : DAG) (qs : List (Query U)) : Bool :=
  (List.range (qs.length+1)).all fun i ↦
    check (replay (qs.take i)) d (qs.take i) (qs.drop i)

theorem audit_iff (d : DAG) (qs : List (Query U)) :
    audit d qs = true ↔ ∀ front, front <+: qs → StableLog (replay front) d front qs := by
  simp only [audit,List.all_eq_true,check_iff,List.take_append_drop]
  constructor
  · intro h front pr
    have here := h front.length (List.mem_range.mpr (Nat.lt_succ_of_le pr.length_le))
    obtain ⟨tail,rfl⟩ := pr
    rwa [List.take_left] at here
  exact fun h i _ ↦ h _ (List.take_prefix _ _)

variable (D : Data U Ω P n) (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)
    (A : Game.Player U (Controller.Reply n (Reply U P)))

theorem audit_run :
    let t := D.controller.source.game.run A k w ω
    audit t.dag t.log = true :=
  (audit_iff _ _).mpr fun _ pr ↦ stable_log D k ω w A pr

theorem audit_derived (f : Transform Ω n) :
    let t := (D.derived f).game.run A k w ω
    audit t.dag t.log = true :=
  (audit_iff _ _).mpr fun _ pr ↦ stable_log_derived D k ω w A f pr

end StableLog

end Proofs.BeeKEM.Security.Live.Agreement
