module

public import Proofs.BeeKEM.Security.PhaseRenewCover
public import Proofs.BeeKEM.Security.GeneralRecoveryScan

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Renew

open Wide Wide.Select Wide.Select.Common.Pack
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}
    {use : Common.Access m}

variable {R : Policy m}

open Scan

def starts (x : User m) (e : Nat) : List (Query (User m)) → Bool
  | .update y r :: _ => decide (y = x ∧ r = e)
  | _ => false

theorem starts_iff : starts x e qs = true ↔ ∃ ys, qs = .update x e :: ys := by
  cases qs with
  | nil => simp [starts]
  | cons a qs => cases a <;> simp [starts]

def during (qs : List (Query (User m))) (x : User m) (e d : Nat) : Bool :=
  (List.range qs.length).any fun j ↦
    starts x e (qs.drop j) && decide (0 < left x d 0 (qs.take j))

theorem during_iff : during qs x e d = true ↔
    ∃ pre post, qs = pre ++ .update x e :: post ∧ Recent x d pre := by
  simp only [during,List.any_eq_true,List.mem_range,Bool.and_eq_true,
    starts_iff,decide_eq_true_eq,← recent_iff]
  constructor
  · rintro ⟨j,_,⟨post,atRow⟩,early⟩
    exact ⟨qs.take j,post,by rw [← atRow,List.take_append_drop],early⟩
  · rintro ⟨pre,post,rfl,early⟩
    exact ⟨pre.length,by simp,⟨post,List.drop_left⟩,by rw [List.take_left]; exact early⟩

def timely (R : Policy m) (qs : List (Query (User m))) (x : User m) (e : Nat) : Bool :=
  if e ≤ R.cut then true else
    match R.allowance x with
    | none => true
    | some d => during qs x e d

theorem timely_iff : timely R qs x e = true ↔ Eligible R qs x e := by
  cases h : R.allowance x <;> simp [timely,Eligible,h,during_iff]

def requestedOnTime (R : Policy m) (qs : List (Query (User m))) : Bool :=
  decide (∀ e ∈ Scan.points qs, ∀ x : User m, (x,e) ∈ Scan.updates qs → timely R qs x e = true)

theorem requestedOnTime_iff : requestedOnTime R qs = true ↔ Requests R qs := by
  simp only [requestedOnTime,decide_eq_true_eq,mem_points,mem_updates,timely_iff,Requests]

def currentPeers (R : Policy m) (g : DAG) (qs : List (Query (User m))) : Bool :=
  decide (∀ e ∈ Scan.updateIds qs, 0 < e → ∀ a : User m, (a,e) ∈ Scan.updates qs →
    timely R qs a e = true → decide (∀ b : User m, b ≠ a → Roster.active g qs e b = true →
      decide (∀ j ∈ g.past e, (b,j) ∈ Scan.updates qs →
        decide (∀ l ∈ g.past e, (b,l) ∈ Scan.updates qs → l ≤ j) = true →
        timely R qs b j = true) = true) = true)

theorem currentPeers_iff : currentPeers R g qs = true ↔ Peers R g qs := by
  simp only [currentPeers,decide_eq_true_eq,mem_updateIds,mem_updates,timely_iff]
  exact ⟨fun h e pos a up ↦ h e ⟨a,up⟩ pos a up,fun h e _ ↦ h e⟩

def confirmed (R : Policy m) (qs : List (Query (User m))) : Bool :=
  (Scan.leaks qs).all fun z ↦ decide (∃ d ∈ Scan.points qs, d ∈ z.2 ∧
    decide (∀ j ∈ z.2, ∀ a : User m, (a,z.1,j) ∈ Scan.joins qs → j ≤ d) = true ∧
    decide (∀ j ∈ z.2, (z.1,j) ∈ Scan.updates qs → timely R qs z.1 j = true → j ≤ d) = true)

theorem confirmed_iff : confirmed R qs = true ↔ Received R qs := by
  simp only [confirmed,List.all_eq_true,Prod.forall,mem_leaks,decide_eq_true_eq,mem_points,
    mem_updates,mem_joins,timely_iff,Received]

def verify (R : Policy m) (g : DAG) (qs : List (Query (User m))) :=
  requestedOnTime R qs && currentPeers R g qs && confirmed R qs

theorem verify_iff : verify R g qs = true ↔ Trace R g qs := by
  simp only [verify,Bool.and_eq_true,requestedOnTime_iff,currentPeers_iff,confirmed_iff]
  exact ⟨fun h ↦ ⟨h.1.1,h.1.2,h.2⟩,fun h ↦ ⟨⟨h.requests,h.peers⟩,h.received⟩⟩

end Renew
end Proofs.BeeKEM.Security.Live.Phase
