module

public import Proofs.BeeKEM.Security.PhaseTrafficLocal
public import Proofs.BeeKEM.Security.PhaseOpeningRuleGraph

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Traffic

open Wide Wide.Select
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

open Wide.Select.Common.Pack

variable {pre post front back : List (Query (User m))} {r : Query (User m)}

open Scan
open Opening.PublicRule (Agrees assigned)

def inOrder (qs : List (Query (User m))) (s : View) (x : User m) : Bool :=
  decide (∀ j ∈ s, (x,j) ∈ Scan.updates qs → ∀ l ∈ added qs s x, l < j)

theorem inOrder_iff : inOrder qs s x = true ↔ InOrder qs s x := by
  simp only [inOrder,decide_eq_true_eq,mem_updates,mem_added,InOrder]
  constructor
  · exact fun h j mem up l seen u entered ↦ h j mem up l ⟨seen,u,entered⟩
  · rintro h j mem up l ⟨seen,u,entered⟩
    exact h j mem up l seen u entered

def through (qs : List (Query (User m))) (s : View) (n : Nat) : Bool :=
  decide (∃ c ∈ points qs, c ∈ s ∧ n ≤ c)

theorem through_iff : through qs s d = true ↔ Through qs s d := by
  simp only [through,decide_eq_true_eq,mem_points,Through]

def snapshot (qs : List (Query (User m))) (x : User m) (s : View) : Bool :=
  (sawUpdate qs s && inOrder qs s x) || through qs s (lastAdd qs s x)

theorem snapshot_iff : snapshot qs x s = true ↔ Snapshot qs x s := by
  simp only [snapshot,Bool.or_eq_true,Bool.and_eq_true,sawUpdate_iff,inOrder_iff,
    through_iff,Snapshot]

def permit (g : DAG) (pre : List (Query (User m))) : Query (User m) → Bool
  | .compromise u v => snapshot pre u v
  | .challenge _ _ i => decide (0 < i → (Scan.leaks pre).all (fun z ↦
      decide (∀ l ∈ g.atEvent i, 0 < l → (z.1,l) ∈ Scan.updates pre → l ∈ z.2)) = true)
  | _ => true

theorem permit_iff : permit g pre r = true ↔ Permit g pre r := by
  cases r <;> simp only [permit,Permit,snapshot_iff,decide_eq_true_eq,List.all_eq_true,
    Prod.forall,mem_leaks,mem_updates]

variable {st : Syntax.State (User m)}

theorem request_assigned (st : Syntax.State (User m)) (r : Request (User m)) {u : User m} {c : Nat}
    (hit : r.record (Syntax.step st r) = .challenge u c e) (pos : 0 < e) :
    e ∈ assigned (Syntax.step st r).state := by
  cases r with
  | challenge a ctr =>
    obtain ⟨rfl,rfl,rfl⟩ := Query.challenge.inj hit
    cases st with
    | none => exact (Nat.lt_irrefl 0 pos).elim
    | some w =>
      change 0 < (w.index a ctr).getD 0 at pos
      change (w.index a ctr).getD 0 ∈ w.seen
      cases found : w.index a ctr with
      | none =>
        rw [found] at pos
        exact (Nat.lt_irrefl 0 pos).elim
      | some l =>
        rw [Public.Group.index] at found
        split at found
        · have mem := List.mem_of_getElem? found
          rw [Public.Group.sent,List.mem_reverse,Finset.mem_sort,Finset.mem_filter] at mem
          exact mem.1
        · contradiction
  | _ => contradiction

theorem current (req : Request (User m)) (ok : Agrees (Syntax.step st req).state g) :
    let a := Syntax.step st req
    permit (Syntax.dag a.state) pre (req.record a) = true ↔ Permit g pre (req.record a) := by
  dsimp only
  rw [permit_iff]
  cases hit : req.record (Syntax.step st req) with
  | challenge a c l =>
    by_cases pos : 0 < l
    · simp only [Permit,DAG.atEvent,ok l (request_assigned _ _ hit pos)]
    · simp [Permit,pos]
  | _ => rfl

def Follows {T : Type} (st : Syntax.State (User m)) (pre : List (Query (User m))) :
    Strategy (User m) T → Prop
  | .stop _ => True
  | .ask req next =>
    let a := Syntax.step st req
    permit (Syntax.dag a.state) pre (req.record a) = true ∧
      ∀ y, Follows a.state (pre ++ [req.record a]) (next y)

def Allowed {P : Suite} {n : Nat} (A : Wide.Player P n m) : Prop :=
  ∀ initial, Follows none [] (A (.inl (.ready initial)))

def check (st : Syntax.State (User m)) (pre : List (Query (User m))) :
    Syntax.Branch (User m) → Bool
  | .stop _ => true
  | .ask req n next =>
    let a := Syntax.step st req
    permit (Syntax.dag a.state) pre (req.record a) &&
      (List.finRange n).all fun j ↦ check a.state (pre ++ [req.record a]) (next j)

def verify (F : Syntax.Form (User m)) : Bool :=
  (List.finRange F.size).all fun j ↦ check none [] (F.start j)

theorem follows_of_check {T : Type} {b : Syntax.Branch (User m)} {a : Strategy (User m) T}
    (h : check st pre b = true) (path : b.Allows a) : Follows st pre a := by
  induction b generalizing a st pre with
  | stop =>
    cases a with
    | ask => contradiction
    | stop => trivial
  | ask req n next ih =>
    cases a with
    | stop => contradiction
    | ask s go =>
      rw [Syntax.Branch.Allows] at path
      obtain ⟨rfl,allowed⟩ := path
      rw [check,Bool.and_eq_true,List.all_eq_true] at h
      refine ⟨h.1,fun y ↦ ?_⟩
      obtain ⟨j,hit⟩ := allowed y
      exact ih j (h.2 j (List.mem_finRange j)) hit

theorem allowed_of_verify {P : Suite} {n : Nat} {F : Syntax.Form (User m)}
    {A : Wide.Player P n m} (h : verify F = true) (play : F.Allows A) : Allowed A := by
  rw [verify,List.all_eq_true] at h
  intro initial
  obtain ⟨l,ok⟩ := play (.inl (.ready initial))
  exact follows_of_check (h l (List.mem_finRange l)) ok

end Traffic
end Proofs.BeeKEM.Security.Live.Phase
