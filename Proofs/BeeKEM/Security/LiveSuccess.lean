module

public import Proofs.BeeKEM.Security.LiveTrace

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Data

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n : Nat}
  (D : Data U Ω P n) (ω : Ω) (k : Nat) (g : Group U P)

theorem created (u : U) :
    D.controller.step k ω ⟨ω, none⟩ (.create u []) =
      ⟨⟨ω, some (D.create ω u)⟩, .created u (D.initial ω u), 0, ∅, false⟩ := rfl

theorem issued (r : Request U) (a : Action U P) (src : D.supplied ω g.rank a)
    (made : ∀ b : Answer (State U Ω P) (Reply U P), b.op = g.rank →
      Published g.rank (r.record b) (a.send g.whole.keys (g.tree a.author)))
    (legal : a.Enabled (g.tree a.author)) (noSelf : ¬ a.Removes a.author) :
    let next := g.publish a legal
    (D.issue r ω g a src made).answer =
      ⟨⟨ω, some next⟩, .published (g.count a.author + 1)
        ⟨g.rank, a.author, g.inbox a.author, a.send g.whole.keys (g.tree a.author)⟩,
        g.rank, next.whole.seen, false⟩ := by
  have ok := (g.permitted_iff a).mpr ⟨legal, noSelf⟩
  rw [issue, dite_eq_left ok]
  dsimp only
  rw [g.publish_entry]

theorem add_state (u x : U) (legal : (g.tree u).Member u ∧ (g.tree u).key x = none) :
    (D.controller.step k ω ⟨ω, some g⟩ (.add u x)).state =
      ⟨ω, some (g.publish (.add u x (D.initial ω x)) legal)⟩ := by
  have ok := (g.permitted_iff (.add u x (D.initial ω x))).mpr ⟨legal, by simp [Action.Removes]⟩
  change (D.transition k ⟨ω, some g⟩ (.add u x)).answer.state = _
  erw [transition, issue, dite_eq_left ok]

theorem remove_state (u x : U) (legal : (g.tree u).Member u ∧ (g.tree u).Member x)
    (other : u ≠ x) :
    (D.controller.step k ω ⟨ω, some g⟩ (.remove u x)).state =
      ⟨ω, some (g.publish (.remove u x) legal)⟩ := by
  have ok := (g.permitted_iff (.remove u x)).mpr ⟨legal, other⟩
  change (D.transition k ⟨ω, some g⟩ (.remove u x)).answer.state = _
  erw [transition, issue, dite_eq_left ok]

theorem update_state (u : U) (legal : (g.tree u).Member u) :
    (D.controller.step k ω ⟨ω, some g⟩ (.update u)).state =
      ⟨ω, some (g.publish (.update u (D.tape ω u g.rank)) legal)⟩ := by
  have ok := (g.permitted_iff (.update u (D.tape ω u g.rank))).mpr
    ⟨legal, by simp [Action.Removes]⟩
  change (D.transition k ⟨ω, some g⟩ (.update u)).answer.state = _
  erw [transition, issue, dite_eq_left ok]

theorem deliver_state (u x : U) (c i : Nat) (idx : g.index u c = some i)
    (ready : g.ready x i = true) :
    (D.controller.step k ω ⟨ω, some g⟩ (.deliver u c x)).state =
      ⟨ω, some (g.receive x i (Group.index_sound idx).1)⟩ :=
  congrArg Answer.state (D.delivery ω g k u x c i idx ready)

theorem update_read (u : U) (legal : (g.tree u).Member u) :
    let a := D.controller.step k ω ⟨ω, some g⟩ (.update u)
    D.controller.read (a.state, ∅) u (g.count u + 1) =
      some (D.encode (g.whole.keys.sk ((D.tape ω u g.rank).key (g.tree u).depth))) := by
  let action := Action.update u (D.tape ω u g.rank)
  let next := g.publish action legal
  have idx : next.index u (g.count u + 1) = some g.rank := g.index_publish_new action legal
  have got := Controller.update_read (D := D.controller) (s := (⟨ω, some next⟩, ∅))
    (u := u) (i := g.rank) (ctr := g.count u + 1) (τ := D.tape ω u g.rank)
    (by simp) idx (Finset.mem_insert_self _ _) (g.actions_new action)
  dsimp only
  rw [D.update_state ω k g u legal]
  change D.controller.read (⟨ω, some next⟩, ∅) u (g.count u + 1) = _
  rw [got]
  change some (D.encode (g.whole.keys.sk
    ((D.tape ω u g.rank).key ((g.network action).materialize
      ((g.network action).dag.past g.rank)).depth))) = _
  rw [g.tree_new]
  rfl

end Proofs.BeeKEM.Security.Live.Data
