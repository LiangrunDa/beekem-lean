module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointCheckLocal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints

open ClockRows
open ClockRows.Names (label Stable Codes Fast Steady)
open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Serial throughRow)
open Learning.BatchFit.Prune
open Learning.HeldOut (Trace)
open Cost (Tick ViewBound)
open ScanRows.Intervals.Breaks (Truth)

namespace Check

variable {m q k r d e : Nat} {s i j a b u v : Wide.Slot q} {x y z : User m}
    {t w : Trace m} {qs ys : List (Query (User m))}

variable {F : Feature m q 2} {early : User m → Bool}

variable {l : View}

variable {pre post front back : List (Query (User m))}
open Pack (issued)

def earlier (F : Feature m q 2) (qs : List (Query (User m))) (i : Wide.Slot q)
    (x : User m) (l : View) (j : Wide.Slot q) : Bool :=
  decide (j < i ∧ F.get j (throughRow j qs) = 1 ∧ j.val+1 ∈ l ∧
    (x,j.val+1) ∈ Scan.updates qs)

theorem earlier_iff : earlier F qs i x l j = true ↔ Earlier F qs i x l j := by
  simp only [earlier,decide_eq_true_eq,Scan.mem_updates,Earlier]

def pair (F : Feature m q 2) (early : User m → Bool) (qs : List (Query (User m)))
    (i : Wide.Slot q) (x : User m) (l : View) : Bool :=
  (early x && decide (∀ j, ¬ earlier F qs i x l j = true)) ||
  (decide (early x ≠ true → Traffic.inOrder qs l x = true) &&
   decide (∃ d ∈ Scan.points qs, d ∈ l ∧ ∀ j, earlier F qs i x l j = true → j.val+1 ≤ d))

theorem pair_iff : pair F early qs i x l = true ↔ Pair F early qs i x l := by
  simp only [pair,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,earlier_iff,
    Traffic.inOrder_iff,Scan.mem_points,Pair]

def atSend (F : Feature m q 2) (early : User m → Bool) (xs : List (Query (User m)))
    (i : Wide.Slot q) (a : User m) : Bool :=
  let g := Bands.decode xs
  let xs' := Guard.complete xs
  decide (∀ y, y ≠ a →
    (Roster.source g xs' (i.val+1) y = some none → early y ≠ true) ∧
    ∀ j : Wide.Slot q, j < i → Roster.source g xs' (i.val+1) y = some (some (j.val+1)) →
      F.get j (throughRow j xs) = 1)

theorem atSend_iff : atSend F early qs i x = true ↔ AtSend F early qs i x := by
  simp only [atSend,decide_eq_true_eq,AtSend]

def permit (F : Feature m q 2) (early : User m → Bool) (pre : List (Query (User m)))
    (r : Query (User m)) : Bool :=
  let xs := pre ++ [r]
  match r with
  | .update a e => decide (∀ i : Wide.Slot q, e = i.val+1 → atSend F early xs i a = true)
  | .challenge _ _ e => decide (∀ i : Wide.Slot q, e = i.val+1 → e ∈ Scan.points xs →
      (Scan.leaks pre).all (fun e ↦ pair F early xs i e.1 e.2) = true)
  | .compromise x l =>
      decide (∀ i : Wide.Slot q, i.val+1 ∈ Scan.points xs → pair F early xs i x l = true)
  | _ => true

theorem permit_iff {r : Query (User m)} : permit F early pre r = true ↔ Permit F early pre r := by
  cases r <;> simp only [permit,Permit,decide_eq_true_eq,atSend_iff,Scan.mem_points,
    List.all_eq_true,Prod.forall,Scan.mem_leaks,pair_iff]

variable {st : Pack.Syntax.State (User m)}

def Follows {T : Type} (F : Feature m q 2) (early : User m → Bool)
    (st : Pack.Syntax.State (User m)) (pre : List (Query (User m))) :
    Strategy (User m) T → Prop
  | .stop _ => True
  | .ask req next =>
    let a := Pack.Syntax.step st req
    permit F early pre (req.record a) = true ∧
      ∀ y, Follows F early a.state (pre ++ [req.record a]) (next y)

def Allowed {P : Suite} {n : Nat} (F : Feature m q 2) (early : User m → Bool)
    (A : Wide.Player P n m) : Prop :=
  ∀ initial, Follows F early none [] (A (.inl (.ready initial)))

def test (F : Feature m q 2) (early : User m → Bool)
    (st : Pack.Syntax.State (User m)) (pre : List (Query (User m))) :
    Pack.Syntax.Branch (User m) → Bool
  | .stop _ => true
  | .ask req n next =>
    let a := Pack.Syntax.step st req
    permit F early pre (req.record a) &&
      (List.finRange n).all fun j ↦ test F early a.state (pre ++ [req.record a]) (next j)

def verify (F : Feature m q 2) (early : User m → Bool)
    (D : Pack.Syntax.Form (User m)) : Bool :=
  (List.finRange D.size).all fun j ↦ test F early none [] (D.start j)

theorem follows_of_test {T : Type} {b : Pack.Syntax.Branch (User m)}
    {a : Strategy (User m) T}
    (h : test F early st pre b = true) (path : b.Allows a) : Follows F early st pre a := by
  induction b generalizing a st pre with
  | stop =>
    cases a with
    | ask => contradiction
    | stop => trivial
  | ask req n next ih =>
    cases a with
    | stop => contradiction
    | ask s go =>
      rw [Pack.Syntax.Branch.Allows] at path
      obtain ⟨rfl,allowed⟩ := path
      rw [test,Bool.and_eq_true,List.all_eq_true] at h
      refine ⟨h.1,fun y ↦ ?_⟩
      obtain ⟨j,hit⟩ := allowed y
      exact ih j (h.2 j (List.mem_finRange j)) hit

theorem allowed_of_verify {P : Suite} {n : Nat} {D : Pack.Syntax.Form (User m)}
    {A : Wide.Player P n m} (h : verify F early D = true) (play : D.Allows A) :
    Allowed F early A := by
  rw [verify,List.all_eq_true] at h
  intro initial
  obtain ⟨l,ok⟩ := play (.inl (.ready initial))
  exact follows_of_test (h l (List.mem_finRange l)) ok

end Check

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
