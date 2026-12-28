module

public import Proofs.BeeKEM.Security.PhaseRenewRows

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Renew

open Wide Wide.Select Wide.Select.Common.Pack
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}
    {use : Common.Access m}

variable {R : Policy m}

def Requests (R : Policy m) (qs : List (Query (User m))) : Prop :=
  ∀ e, Checkpoint qs e → ∀ x, Query.update x e ∈ qs → Eligible R qs x e

def Peers (R : Policy m) (g : DAG) (qs : List (Query (User m))) : Prop :=
  ∀ e, 0 < e → ∀ a, Query.update a e ∈ qs → Eligible R qs a e →
    ∀ b, b ≠ a → Roster.active g qs e b = true →
      ∀ j ∈ g.past e, Query.update b j ∈ qs →
        (∀ l ∈ g.past e, Query.update b l ∈ qs → l ≤ j) → Eligible R qs b j

def Received (R : Policy m) (qs : List (Query (User m))) : Prop :=
  ∀ x s, Query.compromise x s ∈ qs →
    ∃ d, Checkpoint qs d ∧ d ∈ s ∧
      (∀ j ∈ s, ∀ a, Query.add a x j ∈ qs → j ≤ d) ∧
      ∀ j ∈ s, Query.update x j ∈ qs → Eligible R qs x j → j ≤ d

structure Trace (R : Policy m) (g : DAG) (qs : List (Query (User m))) : Prop where
  requests : Requests R qs
  peers : Peers R g qs
  received : Received R qs

theorem Peers.replaced (peers : Peers R g qs) (order : Serial 1 qs) :
    Relay.Replaced (chosen (q := q) R qs) g qs := by
  intro i mark a send b ne active j off old rot
  by_contra no
  have last : ∀ l ∈ g.past (i.val+1), Query.update b l ∈ qs → l ≤ j.val+1 :=
    fun l mem up ↦ le_of_not_gt (fun lt ↦ no ⟨l,mem,up,lt⟩)
  have yes := peers _ (Nat.succ_pos _) _ send ((chosen_iff order send).mp mark)
    _ ne active _ old rot last
  exact Bool.false_ne_true (off.symm.trans ((chosen_iff order rot).mpr yes))

theorem Received.reached (arrived : Received R qs) (order : Serial 1 qs) :
    Relay.Reached (chosen (q := q) R qs) qs := by
  intro x s leak
  obtain ⟨d,point,seen,joins,ok⟩ := arrived x s leak
  exact ⟨d,point,seen,joins,fun _ on mem up ↦ ok _ mem up ((chosen_iff order up).mp on)⟩

theorem Trace.valid (ok : Trace R t.dag t.log)
    (order : Serial 1 t.log) (real : Actual t.dag t.log) (safe : BeePred t.dag k t.log) :
    Common.ValidMask use k t (((program R q).planWith throughRow).selected 0 t) := by
  change Common.ValidMask use k t (Relay.mask m (chosen (q := q) R t.log))
  refine ⟨?_,Relay.usable_of_suffix real safe (ok.peers.replaced order)
    ((ok.received.reached order).suffix real)⟩
  intro i hit
  have point := Branch.checkpoint hit
  obtain ⟨x,up⟩ := point.2.2
  exact (chosen_iff order up).mpr (ok.requests _ point x up)

theorem Trace.admitted (ok : Trace R t.dag t.log)
    (order : Serial 1 t.log) (real : Actual t.dag t.log) (safe : BeePred t.dag k t.log) :
    (((program R q).planWith throughRow).earliest (by decide) k use).ok t = true :=
  (RowPlan.earliest_iff ..).mpr ⟨0,ok.valid order real safe⟩

end Renew
end Proofs.BeeKEM.Security.Live.Phase
