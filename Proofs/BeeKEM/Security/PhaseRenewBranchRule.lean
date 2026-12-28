module

public import Proofs.BeeKEM.Security.PhaseRenewBranchRoster

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Renew

open Wide Wide.Select Wide.Select.Common.Pack
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}
    {use : Common.Access m}

namespace BranchRule

variable {R : Policy m} {pre post tail : List (Query (User m))}
  {c v : Nat} {r : Query (User m)}

def Submit (R : Policy m) (g : DAG) (pre : List (Query (User m)))
    (a : User m) (e : Nat) : Prop :=
  let here := pre ++ [Query.update a e]
  0 < e → Eligible R here a e →
    ∀ b, b ≠ a → Roster.active g here e b = true →
      ∀ j ∈ g.past e, Query.update b j ∈ pre →
        (∀ l ∈ g.past e, Query.update b l ∈ pre → l ≤ j) → Eligible R pre b j

def SnapshotOK (R : Policy m) (pre : List (Query (User m))) (x : User m) (s : View) : Prop :=
  ∃ d, Checkpoint pre d ∧ d ∈ s ∧
    (∀ j ∈ s, ∀ a, Query.add a x j ∈ pre → j ≤ d) ∧
    ∀ j ∈ s, Query.update x j ∈ pre → Eligible R pre x j → j ≤ d

def Permit (R : Policy m) (g : DAG) (pre : List (Query (User m))) :
    Query (User m) → Prop
  | .update a e => Submit R g pre a e
  | .challenge _ _ e => 0 < e →
      (∃ z ∈ pre, issued z = e) ∧ ∀ x, Query.update x e ∈ pre → Eligible R pre x e
  | .compromise x s => SnapshotOK R pre x s
  | _ => True

def LocalRule (R : Policy m) (g : DAG) (log : List (Query (User m))) : Prop :=
  ∀ pre r post, log = pre ++ r :: post → Permit R g pre r

theorem LocalRule.read (h : LocalRule R g qs) (order : Serial 1 qs) : Requests R qs := by
  rintro e ⟨⟨a,c,ask⟩,pos,_⟩ x up
  obtain ⟨pre,post,rfl⟩ := List.mem_iff_append.mp ask
  obtain ⟨old,authorized⟩ := h pre (.challenge a c e) post rfl pos
  have seen := challenge_before order pos old up
  exact (eligible_prefix order seen pos).mpr (authorized x seen)

theorem LocalRule.send (h : LocalRule R g qs) (order : Serial 1 qs)
    (real : Timing.Actual g qs) : Peers R g qs := by
  intro e pos a up marked b diff active j hj old last
  obtain ⟨pre,post,rfl⟩ := List.mem_iff_append.mp up
  have pass := h pre (.update a e) post rfl
  have jp := real.past e pos ⟨a,up⟩ j hj
  have known := prior order old jp (g.ranked hj)
  apply (eligible_prefix order known jp).mpr
  have sent : Query.update a e ∈ pre ++ [.update a e] := by simp
  rw [List.append_cons] at order real marked active
  rw [active_prefix order real sent pos] at active
  apply pass pos ((eligible_prefix order sent pos).mp marked) b diff active j hj known
  exact fun l hl rot ↦ last l hl (List.mem_append_left _ rot)

theorem LocalRule.leak (h : LocalRule R g qs) (order : Serial 1 qs)
    (time : qs.Pairwise Opening.Earlier) (real : Timing.Actual g qs) : Received R qs := by
  intro x s leak
  obtain ⟨pre,post,rfl⟩ := List.mem_iff_append.mp leak
  obtain ⟨d,ok,seen,joined,prior⟩ := h pre (.compromise x s) post rfl
  refine ⟨d,checkpoint ok,seen,?_,?_⟩
  · intro j hj a add
    exact joined j hj a (known time add (real.positive _ _ leak j hj) hj)
  intro j hj up active
  have pos := real.positive _ _ leak j hj
  have before := known time up pos hj
  exact prior j hj before ((eligible_prefix order before pos).mp active)

theorem LocalRule.trace (h : LocalRule R g qs) (order : Serial 1 qs)
    (time : qs.Pairwise Opening.Earlier) (real : Timing.Actual g qs) : Trace R g qs :=
  ⟨h.read order,h.send order real,h.leak order time real⟩

end BranchRule

end Renew
end Proofs.BeeKEM.Security.Live.Phase
