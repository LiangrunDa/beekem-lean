module

public import Proofs.BeeKEM.Security.SelectLevelsReplayAnchor

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open HeaderLog
open Cost (Tick scanBound scan_poly every every_steps)

open Header (labels keys)
open Lottery.Audit (read read_value read_steps readBound read_poly)

variable {L : Type} [DecidableEq L]
    (z : Tags L m q h) (g : DAG) (qs : List (Query (User m)))

def instruction (op : Nat) : Tick (Action (User m) (labels L)) :=
  let event := read qs op
  let a : Action (User m) (labels L) := match event.value with
    | some (.add a b) => .add a b (z (init b))
    | some (.remove a b) => .remove a b
    | some (.update a) => .update a (strip z (Repeated.slot q op))
    | none => .remove 0 0
  ⟨a,event.steps + 9⟩

theorem instruction_value (op : Nat) : (instruction z qs op).value = HeaderLog.action z qs op := by
  simp only [instruction,read_value,HeaderLog.action]
  cases Roster.eventAt qs op with
  | none => rfl
  | some evt => cases evt <;> rfl

def history (u : User m) : Nat → Tick (HeaderLog.Log L m)
  | 0 => ⟨fun _ ↦ .remove 0 [],1⟩
  | n+1 =>
    let prev := history u n
    let net : Network (User m) (labels L) := ⟨g,u,z (init u),prev.value⟩
    let tree := buildTree net (g.past (n+1))
    let req := instruction z qs (n+1)
    let msg := req.value.send (keys L) tree.value
    ⟨fun i ↦ if i = n+1 then msg else prev.value i,
      prev.steps + (tree.steps + req.steps + (q+3)*(q+3) + 12)⟩

theorem history_value (n : Nat) :
    (history z g qs (HeaderLog.founder g qs) n).value = HeaderLog.replay z g qs n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [history,buildTree_value,instruction_value,ih,HeaderLog.replay,HeaderLog.network]

def messageFee (q : Nat) := treeFee q + (readBound (q+1)+9) + (q+3)*(q+3) + 12

theorem history_steps (u : User m) (len : qs.length ≤ q+1) (n : Nat) (le : n ≤ q+1) :
    (history z g qs u n).steps ≤ 1 + n * messageFee q := by
  induction n with
  | zero => simp [history]
  | succ n ih =>
    let net : Network (User m) (labels L) := ⟨g,u,z (init u),(history z g qs u n).value⟩
    have cost : (instruction z qs (n+1)).steps ≤ readBound (q+1)+9 :=
      Nat.add_le_add_right (read_steps qs _ len) _
    rw [Nat.succ_mul,← Nat.add_assoc]
    exact Nat.add_le_add (ih (Nat.le_of_succ_le le)) (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.add_le_add (before_steps net ⟨n,le⟩) cost) _) _)

def book : Tick (HeaderLog.Log L m) :=
  let u := owner g qs (anchor qs).value
  let data := history z g qs u.value (q+1)
  ⟨data.value,u.steps + data.steps + 2⟩

theorem book_value : (book z g qs).value = HeaderLog.replay z g qs (q+1) := by
  simp only [book,owner_value,history_value]

def bookFee (q : Nat) := ownerFee q + (1+(q+1)*messageFee q) + 2

theorem book_steps (len : qs.length ≤ q+1) (small : (anchor qs).value ≤ q+1) :
    (book z g qs).steps ≤ bookFee q :=
  Nat.add_le_add_right (Nat.add_le_add (owner_steps g qs len small)
    (history_steps z g qs _ len (q+1) le_rfl)) _

theorem book_poly {q : Nat → Nat} (pq : PolyBound q) :
    PolyBound (fun z ↦ bookFee (q z)) :=
  let u := pq.add (PolyBound.const 1)
  let v := pq.add (PolyBound.const 3)
  let fee := (((tree_poly pq).add ((read_poly u).add (PolyBound.const 9))).add
    (v.mul v)).add (PolyBound.const 12)
  ((owner_poly pq).add ((PolyBound.const 1).add (u.mul fee))).add (PolyBound.const 2)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay
