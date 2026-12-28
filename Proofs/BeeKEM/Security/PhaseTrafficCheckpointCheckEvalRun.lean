module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointCheckEval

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

namespace Eval

open Pack.Syntax

variable {U : Type} {P : Suite} {m q : Nat}

variable (F : Feature m q 2) (early : User m → Bool)

def read (s : Pack.Syntax.State (User m)) (z : Query (User m)) : Pack.Syntax.State (User m) :=
  let req := Learning.Journal.command z
  match s with
  | none => if 0 < Pack.issued z then (step (Learning.Journal.boot z) req).state else none
  | some g => (step (some g) req).state

theorem read_eq : read (m := m) = Learning.Journal.read := by
  funext s z
  cases s <;> simp only [read,Learning.Journal.read,step_eq]

def graph (xs : List (Query (User m))) : DAG :=
  dag ((Learning.Journal.key xs).foldl read none)

theorem graph_eq (xs : List (Query (User m))) : graph xs = Bands.decode xs := by
  rw [graph,read_eq]
  rfl

def pending (xs : List (Query (User m))) (i : Wide.Slot q) (a : User m) : Bool :=
  let g := graph xs
  let xs' := Guard.complete xs
  decide (∀ y, y ≠ a →
    (root g xs' (i.val+1) y = some none → early y ≠ true) ∧
    ∀ j : Wide.Slot q, j < i → root g xs' (i.val+1) y = some (some (j.val+1)) →
      F.get j (throughRow j xs) = 1)

theorem pending_eq (xs : List (Query (User m))) (i : Wide.Slot q) (a : User m) :
    pending F early xs i a = atSend F early xs i a := by
  rw [Bool.eq_iff_iff,atSend_iff]
  simp only [pending,decide_eq_true_eq,root_eq,graph_eq,AtSend]

def allowed (pre : List (Query (User m))) (r : Query (User m)) : Bool :=
  match r with
  | .update a e => decide (∀ i : Wide.Slot q, e = i.val+1 → pending F early (pre++[r]) i a = true)
  | _ => permit F early pre r

theorem allowed_eq (pre : List (Query (User m))) (r : Query (User m)) :
    allowed F early pre r = permit F early pre r := by
  cases r <;> try rfl
  rw [Bool.eq_iff_iff,permit_iff]
  simp only [allowed,Permit,decide_eq_true_eq,pending_eq,atSend_iff]

def branch (s : Pack.Syntax.State (User m)) (pre : List (Query (User m))) :
    Pack.Syntax.Branch (User m) → Bool
  | .stop _ => true
  | .ask req n next =>
    let a := step s req
    allowed F early pre (req.record a) &&
      (List.finRange n).all fun j ↦ branch a.state (pre ++ [req.record a]) (next j)

theorem branch_eq (s : Pack.Syntax.State (User m)) (pre : List (Query (User m)))
    (b : Pack.Syntax.Branch (User m)) :
    branch F early s pre b = test F early s pre b := by
  induction b generalizing s pre with
  | stop => rfl
  | ask r n bs ih =>
    simp only [branch,test,step_eq,allowed_eq,ih]

def form (D : Pack.Syntax.Form (User m)) : Bool :=
  (List.finRange D.size).all fun j ↦ branch F early none [] (D.start j)

theorem form_eq (D : Pack.Syntax.Form (User m)) :
    form F early D = verify F early D := by
  simp only [form,verify,branch_eq]

variable [DecidableEq U]

def run (s : Pack.Syntax.State U) : List (Request U) → Transcript U
  | [] => ⟨dag s,[],true,false⟩
  | r :: rs => (run (step s r).state rs).record r (step s r)

theorem guess (s : Pack.Syntax.State U) (rs : List (Request U)) : (run s rs).guess = true := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih => exact ih _

theorem appears (s : Pack.Syntax.State U) (rs : List (Request U)) :
    run s rs ∈ (line rs).records s := by
  induction rs generalizing s with
  | nil => exact List.mem_singleton_self _
  | cons r rs ih =>
    cases rs with
    | nil =>
      rw [run,line,Branch.records,step_eq]
      exact List.mem_flatMap.mpr ⟨0,List.mem_finRange _,
        List.mem_map.mpr ⟨_,List.mem_singleton_self _,rfl⟩⟩
    | cons r' rs =>
      rw [run,line,Branch.records,step_eq]
      exact List.mem_flatMap.mpr ⟨0,List.mem_finRange _,List.mem_map.mpr ⟨_,ih _,rfl⟩⟩

theorem reachable {n : Nat} {Ω : Type} (D : Data U Ω P n) (f : Transform Ω n)
    (k : Nat) (x : Ω) (y : Nat → Bits n) (w : Nat → Bool) (rs : List (Request U)) :
    Public.visible ((D.derived f).game.run (Growing.play rs (fun _ ↦ true)) k w (x,y)) =
      run none rs := by
  have h := line_derived D f k x y w (appears none rs)
  rw [guess] at h
  exact h

end Eval

end Check

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
