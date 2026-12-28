import Proofs.BeeKEM.Security.LiveDelivery
import Proofs.BeeKEM.Security.WideCorrectPeers

namespace Proofs.BeeKEM.Security.Live.TerminalState

variable {U : Type} [DecidableEq U] {P : Suite} (g : Group U P)

theorem publish (a : Action U P) (ok : g.permitted a = true) (x : U)
    (present : x = a.author ∨ (g.tree x).Member x) :
    ((g.publish a ((g.permitted_iff a).mp ok).1).tree x).Member x := by
  have legal := ((g.permitted_iff a).mp ok).1
  by_cases same : x = a.author
  · subst x
    rw [g.publish_tree, Action.membership legal]
    refine ⟨.inl ?_, ((g.permitted_iff a).mp ok).2⟩
    cases a with
    | add | remove => exact legal.1
    | update => exact legal
  · rw [g.publish_other _ _ same]
    exact present.resolve_left same

theorem receive (x y : U) (i : Nat) (mem : i ∈ g.whole.seen) (ok : g.ready y i = true)
    (present : (g.tree x).Member x) : ((g.receive y i mem).tree x).Member x := by
  by_cases same : x = y
  · subst x
    simpa [Group.tree, Group.receive, Group.merge] using ((g.ready_iff y i).mp ok).2.1
  · change (g.whole.net.materialize ((g.receive y i mem).inbox x)).Member x
    rw [g.receive_other _ _ _ same]
    exact present

open Wide

theorem enabled_key {m q h : Nat} (i : Slot q) (tab : Table P m q h) {p t : P.PK}
    (hp : p ∈ List.ofFn (prior i tab)) (ht : t ∈ List.ofFn (prior i tab)) :
    recipient i tab p = recipient i tab t ↔ p = t := by
  refine ⟨fun eq ↦ ?_, congrArg (recipient i tab)⟩
  rw [← recipient_eq i tab hp, ← recipient_eq i tab ht, eq]

#print axioms publish
#print axioms receive
#print axioms enabled_key

end Proofs.BeeKEM.Security.Live.TerminalState
