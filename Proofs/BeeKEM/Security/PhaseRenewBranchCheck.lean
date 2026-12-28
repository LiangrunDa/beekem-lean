module

public import Proofs.BeeKEM.Security.PhaseRenewBranchRule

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

open Scan
open Opening.PublicRule (Agrees assigned update_assigned agrees)

def submit (R : Policy m) (g : DAG) (pre : List (Query (User m)))
    (a : User m) (e : Nat) : Bool :=
  let here := pre ++ [Query.update a e]
  decide (0 < e → timely R here a e = true →
    ∀ b : User m, b ≠ a → Roster.active g here e b = true →
      decide (∀ j ∈ g.past e, (b,j) ∈ Scan.updates pre →
        decide (∀ l ∈ g.past e, (b,l) ∈ Scan.updates pre → l ≤ j) = true →
        timely R pre b j = true) = true)

def snapshotOK (R : Policy m) (pre : List (Query (User m))) (x : User m) (s : View) : Bool :=
  decide (∃ d ∈ Scan.points pre, d ∈ s ∧
    decide (∀ j ∈ s, ∀ a : User m, (a,x,j) ∈ Scan.joins pre → j ≤ d) = true ∧
    decide (∀ j ∈ s, (x,j) ∈ Scan.updates pre → timely R pre x j = true → j ≤ d) = true)

def permit (R : Policy m) (g : DAG) (pre : List (Query (User m))) : Query (User m) → Bool
  | .update a e => submit R g pre a e
  | .challenge _ _ e => decide (0 < e →
      pre.any (fun r ↦ decide (issued r = e)) = true ∧
      ∀ x : User m, (x,e) ∈ Scan.updates pre → timely R pre x e = true)
  | .compromise x s => snapshotOK R pre x s
  | _ => true

theorem permit_iff : permit R g pre r = true ↔ Permit R g pre r := by
  cases r <;> simp only [decide_eq_true_eq,permit,Permit,submit,Submit,snapshotOK,SnapshotOK,mem_points,
    mem_updates,mem_joins,timely_iff,List.any_eq_true]

variable {st : Syntax.State (User m)}

theorem subset {e : Nat} (mem : e ∈ assigned st) :
    (Syntax.dag st).atEvent e ⊆ assigned st := by
  rcases st with _ | g
  · exact (Finset.notMem_empty _ mem).elim
  exact g.net.dag.event_subset g.closed mem

theorem submit_eq (ok : Agrees st g) (mem : e ∈ assigned st) :
    Submit R (Syntax.dag st) pre a e ↔ Submit R g pre a e := by
  have eq : Roster.active (Syntax.dag st) (pre ++ [.update a e]) e =
      Roster.active g (pre ++ [.update a e]) e :=
    active_eq (fun j hj ↦ (ok j (subset mem hj)).symm) (fun _ _ ↦ rfl)
  dsimp only [Submit]
  rw [eq,ok e mem]

theorem current (r : Request (User m)) (ok : Agrees (Syntax.step st r).state g) :
    let ans := Syntax.step st r
    permit R (Syntax.dag ans.state) pre (r.record ans) = true ↔ Permit R g pre (r.record ans) := by
  dsimp only
  rw [permit_iff]
  cases h : r.record (Syntax.step st r) with
  | update a e =>
    by_cases pos : 0 < e
    · exact submit_eq ok (update_assigned _ _ h pos)
    simp [Permit,Submit,pos]
  | _ => rfl

def check (R : Policy m) (st : Syntax.State (User m)) (pre : List (Query (User m))) :
    Syntax.Branch (User m) → Bool
  | .stop _ => true
  | .ask r n next =>
    let a := Syntax.step st r
    permit R (Syntax.dag a.state) pre (r.record a) &&
      (List.finRange n).all fun i ↦ check R a.state (pre ++ [r.record a]) (next i)

def verify (R : Policy m) (F : Syntax.Form (User m)) : Bool :=
  (List.finRange F.size).all fun i ↦ check R none [] (F.start i)

def Steps (R : Policy m) (g : DAG) (pre qs : List (Query (User m))) : Prop :=
  ∀ left r right, qs = left ++ r :: right → Permit R g (pre ++ left) r

theorem cons : Steps R g pre (r :: tail) ↔
    Permit R g pre r ∧ Steps R g (pre ++ [r]) tail := by
  constructor
  · intro h
    refine ⟨by simpa using h [] r tail rfl,?_⟩
    intro left q right eq
    simpa using h (r::left) q right (congrArg (r :: ·) eq)
  rintro ⟨head,rest⟩ left q right eq
  cases left with
  | nil =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj eq
    simpa using head
  | cons y ys =>
    obtain ⟨rfl,tail⟩ := List.cons.inj eq
    simpa using rest ys q right tail

theorem check_steps {b : Syntax.Branch (User m)} (ok : check R st pre b = true)
    (hit : t ∈ b.records st) : Steps R t.dag pre t.log := by
  induction b generalizing st pre t with
  | stop =>
    rw [Syntax.Branch.records,List.mem_singleton] at hit
    subst t
    intro left r right eq
    simp at eq
  | ask r n next ih =>
    rw [Syntax.Branch.records] at hit
    obtain ⟨i,_,used⟩ := List.mem_flatMap.mp hit
    obtain ⟨y,mem,rfl⟩ := List.mem_map.mp used
    rw [check,Bool.and_eq_true,List.all_eq_true] at ok
    exact cons.mpr ⟨(current r (agrees mem)).mp ok.1,ih i (t := y) (ok.2 i (List.mem_finRange i)) mem⟩

theorem verify_local {F : Syntax.Form (User m)} (ok : verify R F = true)
    (hit : t ∈ F.records) : LocalRule R t.dag t.log := by
  obtain ⟨i,_,mem⟩ := List.mem_flatMap.mp hit
  rw [verify,List.all_eq_true] at ok
  exact check_steps (ok i (List.mem_finRange i)) mem

end BranchRule

end Renew
end Proofs.BeeKEM.Security.Live.Phase
