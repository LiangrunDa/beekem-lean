module

public import Proofs.BeeKEMVariants.D1.Protocol.PermitRead

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Permit

open Security

variable {U : Type} [DecidableEq U] {g h : History U} {s t : View}
    {i j : Nat} {a x y creator : U} {e : Event U} {st : Ledger.State U}
    {r : Request U}

omit [DecidableEq U] in
theorem merged_insert (full : g.dag.past i ⊆ g.inbox x) :
    merged g x i = insert i (g.inbox x) := by
  ext j
  simp only [merged, DAG.atEvent, Finset.mem_union, Finset.mem_insert]
  exact ⟨fun h ↦ h.elim Or.inr (fun p ↦ p.imp_right (fun m ↦ full m)),
    fun h ↦ h.elim (fun eq ↦ .inr (.inl eq)) Or.inl⟩

omit [DecidableEq U] in

theorem not_own_join (hi : i ∈ g.seen) (out : i ∉ g.inbox x) :
    g.event i ≠ .join x := by
  intro eq
  have h := g.mine i hi
  rw [eq, Event.author] at h
  exact out h

def entered (x : U) (p : Packet U) (old : Option Nat) : Bool :=
  if p.event.structural then
    old.elim false (fun key ↦ decide (key ≤ p.width) && !Policy.removed x p.event)
  else old.isSome

theorem entered_eq (hi : i ∈ g.seen) (out : i ∉ g.inbox x) (full : g.dag.past i ⊆ g.inbox x) :
    entered x (packet g i) (seat g (g.inbox x) x) =
      Policy.active g.dag g.event (merged g x i) x := by
  have drop : Policy.removed x (g.event i) = false ↔ Boundary.target (g.event i) ≠ some x := by
    simp only [Bool.eq_false_iff, ne_eq, Policy.removed_iff, Boundary.target_eq]
  rw [Bool.eq_iff_iff, merged_insert full, Policy.active_iff,
    Threshold.active_next (g.localClosed x) out full]
  have field : (packet g i).event = g.event i := rfl
  have width : (packet g i).width = Threshold.size g.event (g.dag.past i) := rfl
  rw [entered, field, width]
  simp only [seat, ← Policy.active_iff, not_own_join hi out, or_false]
  by_cases real : (g.event i).structural = true <;>
    by_cases act : Policy.active g.dag g.event (g.inbox x) x = true <;>
      simp [Option.elim, drop, real, act]

def offered (x : U) (p : Packet U) (mine sponsor : Row) : Bool :=
  Policy.invited x p.event && sponsor.position.isSome && !mine.position.isSome &&
    decide (stamp sponsor.counts mine.counts = p.label)

def onView (g : History U) (t : View) (c : Home U) (a : U) : Row :=
  ⟨c.first,c.pending,count g.event t a,c.last a,seat g t a⟩

variable {c : Home U}

theorem offered_eq (well : Good g) (hi : i ∈ g.seen) (mem : i ∈ t)
    (past : g.dag.past i ⊆ t) :
    offered x (packet g i) (onView g t c x) (onView g t c (g.event i).author) =
      Policy.live g.dag g.event t x i := by
  by_cases yes : Policy.invited x (g.event i) = true
  · have grant := Policy.invited_iff.mp yes
    have lab : (packet g i).label = saved g.event (g.dag.past i) (g.event i).author x := by
      rw [packet,grant]
      rfl
    have actual : (packet g i).event = g.event i := rfl
    rw [Bool.eq_iff_iff, well.live_iff hi grant mem past]
    simp only [offered, onView, actual, yes, seat_active, lab, Bool.and_eq_true,
      Bool.not_eq_true', saved, decide_eq_true_eq, true_and, and_assoc]
  simp [offered, Policy.live, packet, issue, yes]

theorem onView_grant (out : i ∉ s) (ev : g.event i = .grant a x) (z : U) :
    onView g (insert i s) c z = onView g s c z := by
  have counts : count g.event (insert i s) z = count g.event s z :=
    congrArg (fun p ↦ p.get z) (push_grant g.event out ev)
  have key := Threshold.grant_iff (d := g.dag) (s := s) (x := z) ev
  have act : Policy.active g.dag g.event (insert i s) z = Policy.active g.dag g.event s z := by
    rw [Bool.eq_iff_iff, Policy.active_iff, Policy.active_iff, key.1]
  rw [onView,onView,counts,seat,seat,act,key.2.1]

theorem offered_old (well : Good g) (hi : i ∈ g.seen)
    (out : i ∉ g.inbox x) (full : g.dag.past i ⊆ g.inbox x) :
    offered x (packet g i) (onView g (g.inbox x) c x)
      (onView g (g.inbox x) c (g.event i).author) =
      Policy.live g.dag g.event (merged g x i) x i := by
  rw [merged_insert full, ← offered_eq (c := c) well hi (Finset.mem_insert_self ..)
    (full.trans (Finset.subset_insert ..))]
  by_cases yes : Policy.invited x (g.event i) = true
  · have grant := Policy.invited_iff.mp yes
    rw [onView_grant out grant, onView_grant out grant]
  simp [offered, packet, issue, yes]

def vote (x : U) (p : Packet U) (done full paid inside : Bool) (mine sponsor : Row) :=
  !done && ((inside && full) || (paid &&
    (offered x p mine sponsor || (Policy.removed x p.event && mine.pending && !inside))))

def ordinary (x : U) (p : Packet U) (done : Bool) (mine sponsor : Row) :=
  vote x p done true true (entered x p mine.position) mine sponsor

theorem ordinary_value {owner : Option U} (well : Good g) (ok : Fits owner g x c)
    (hi : i ∈ g.seen) (full : g.dag.past i ⊆ g.inbox x) :
    ordinary x (packet g i) (decide (i ∈ g.inbox x))
      (onView g (g.inbox x) c x) (onView g (g.inbox x) c (g.event i).author) =
      Policy.ready g.dag g.event g.seen g.inbox i x := by
  by_cases out : i ∈ g.inbox x
  · simp [ordinary, vote, Policy.ready, out]
  have paid : Policy.paid g.dag g.event (g.inbox x) x i = true := by
    rw [Policy.paid, decide_eq_true_eq]
    exact fun j hj _ ↦ full hj
  have enter : entered x (packet g i) (onView g (g.inbox x) c x).position =
      Policy.active g.dag g.event (merged g x i) x := entered_eq hi out full
  rw [ordinary, enter, vote, offered_old well hi out full]
  simp [onView, ok.pending, Policy.ready, hi, out, paid, full, merged, packet, issue]

end Proofs.BeeKEM.Variants.C1.Permit
