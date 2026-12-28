module

public import Proofs.BeeKEM.Security.LiveIndex

@[expose] public section

namespace Proofs.BeeKEM.Security.Live

open IdealSecret

variable {U : Type} [DecidableEq U] {P : Suite} {n : Nat}

def Checks (w : Sample U P) : Prop := w.net.Ok w.keys w.ops w.seen

theorem Checks.of_calls {w : Sample U P} (ok : ∀ e ∈ w.calls, e.ok) : Checks w :=
  Network.ok_iff.mpr ok

theorem Checks.correct {w : Sample U P} (ok : Checks w) : w.Correct :=
  Network.correctness w.closed w.honest ok

theorem Extends.back {x y : Sample U P} (h : Extends x y) (ok : Checks y) :
    Checks x := by
  intro i hi e he
  exact ok i (h.retained i hi).1 e (by rw [h.checks hi]; exact he)

namespace Group

variable (g : Group U P) (a : Action U P)

def permitted : Bool :=
  let t := g.tree a.author
  match a with
  | .add u x _ => (t.key u).isSome && (t.key x).isNone
  | .remove u x => (t.key u).isSome && (t.key x).isSome && decide (u ≠ x)
  | .update u _ => (t.key u).isSome

theorem permitted_iff :
    g.permitted a = true ↔ a.Enabled (g.tree a.author) ∧ ¬ a.Removes a.author := by
  cases a <;> simp [permitted, Action.author, Action.Enabled, Action.Removes, Tree.Member,
    Option.isSome_iff_exists]

variable (x : U) (i : Nat) (k : Nat)

def invited : Bool :=
  match g.whole.net.msg i with
  | .add y _ => decide (x = y) && decide (∀ j ∈ g.whole.net.dag.past i,
      ((g.whole.net.materialize (g.whole.net.dag.atEvent j)).key x).isSome = true →
        j ∈ g.inbox x)
  | _ => false

def ready : Bool :=
  decide (i ∉ g.inbox x) &&
  ((g.whole.net.materialize (g.merge x i x)).key x).isSome &&
  (decide (g.whole.net.dag.past i ⊆ g.inbox x) || g.invited x i)

theorem invited_iff :
    g.invited x i = true ↔ (g.whole.net.msg i).Adds x ∧
      ∀ j ∈ g.whole.net.dag.past i,
        (g.whole.net.materialize (g.whole.net.dag.atEvent j)).Member x → j ∈ g.inbox x := by
  cases eq : g.whole.net.msg i <;>
    simp [invited, eq, Message.Adds, Tree.Member, Option.isSome_iff_exists]

theorem ready_iff :
    g.ready x i = true ↔ i ∉ g.inbox x ∧
      (g.whole.net.materialize (g.inbox x ∪ g.whole.net.dag.atEvent i)).Member x ∧
      (g.whole.net.dag.past i ⊆ g.inbox x ∨ g.invited x i = true) := by
  simp [ready, merge, Tree.Member, Option.isSome_iff_exists, and_assoc]

theorem no_duplicate (hi : i ∈ g.whole.seen) : (g.receive x i hi).ready x i = false := by
  simp [ready, g.received_mem x i hi]

def decrypt : Option P.SK :=
  g.whole.net.recover (g.inbox x) i x
    (g.whole.net.wallet g.whole.keys (g.inbox x) x (.last k))

def expected : Option P.SK :=
  let w := g.whole
  let t := w.net.historical (g.inbox x) i
  (t.key x).bind fun p ↦
    if p ∈ w.net.archive (g.inbox x) x (.last k) then
      (w.ops i).output w.keys (w.net.materialize (w.net.dag.past i))
    else none

def mismatch (encode : P.SK ↪ Bits n) : Bool :=
  decide ((g.decrypt x i k).map encode ≠ (g.expected x i k).map encode)

theorem check_local (ok : Checks g.whole) : Checks (g.localSample x) :=
  fun j hj ↦ ok j (g.sub x hj)

theorem local_correct (ok : Checks g.whole) : (g.localSample x).Correct :=
  (g.check_local x ok).correct

theorem historical_valid (hi : i ∈ g.inbox x) (ok : Checks g.whole) :
    (g.whole.net.historical (g.inbox x) i).Valid g.whole.keys := by
  have sub := g.whole.net.dag.event_subset g.whole.closed (g.sub x hi)
  rw [Network.historical, Finset.inter_eq_right.mpr
    (g.whole.net.dag.event_subset (g.closed x) hi)]
  exact (Network.wellFormed (g.whole.net.dag.event_closed i)
    (fun j hj ↦ g.whole.honest j (sub hj)) (fun j hj ↦ ok j (sub hj))).valid

theorem historical_output (hi : i ∈ g.inbox x) :
    (g.whole.net.historical (g.inbox x) i).secret g.whole.keys =
      (g.whole.ops i).output g.whole.keys
        (g.whole.net.materialize (g.whole.net.dag.past i)) := by
  rw [Network.historical_next (g.closed x) (g.localSample x).honest hi]
  exact Action.secret_next (g.whole.honest i (g.sub x hi)).1

theorem decrypt_expected (hi : i ∈ g.inbox x) (ok : Checks g.whole) :
    g.decrypt x i k = g.expected x i k := by
  unfold expected
  dsimp only
  cases hp : (g.whole.net.historical (g.inbox x) i).key x with
  | none => simp [decrypt, Network.recover, hp]
  | some p =>
    dsimp only [Option.bind_some]
    split
    · rename_i saved
      exact (Network.recover_of_mem (g.historical_valid x i hi ok) hp saved).trans
        (g.historical_output x i hi)
    · rename_i missing
      have lookup :
          (g.whole.net.wallet g.whole.keys (g.inbox x) x (.last k)).lookup p = none := by
        apply List.lookup_eq_none_iff.mpr
        intro pair hpair
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpair
        exact bne_iff_ne.mpr (fun he ↦ missing (he ▸ hq))
      simp [decrypt, Network.recover, hp, lookup]

theorem mismatch_false (encode : P.SK ↪ Bits n) (hi : i ∈ g.inbox x) (ok : Checks g.whole) :
    g.mismatch x i k encode = false := by
  simp [mismatch, g.decrypt_expected x i k hi ok]

theorem receive_window {u : U} {τ : Tape P} {b : Nat}
    (hi : i ∈ g.whole.seen) (ok : Checks g.whole)
    (up : g.whole.ops i = .update u τ)
    (member : (g.whole.net.materialize (g.whole.net.dag.past i)).Member x)
    (bound : g.whole.net.Bound (g.whole.net.dag.atEvent i) x b)
    (recent : ((g.whole.net.issued (g.merge x i x) x).filter (b < ·)).card < k) :
    (g.receive x i hi).decrypt x i k =
      some (g.whole.keys.sk (τ.key (g.whole.net.materialize (g.whole.net.dag.past i)).depth)) :=
  Network.window_cuc ((g.receive x i hi).closed x) ((g.receive x i hi).localSample x).honest
    ((g.receive x i hi).check_local x ok) (g.received_mem x i hi) up member bound recent

end Group
end Proofs.BeeKEM.Security.Live
