module

public import Proofs.BeeKEMVariants.D1.Protocol.LogicTrace

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1PortRun

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open Variants.C1

section Driver

variable (a : Machine.Program)

def init (z : ℕ) (tape : Word) : Word :=
  (Machine.drive a (fun _ ↦ 0)).boot (D1Port.bootWord z tape)

def move (M : ℕ) (state : Word) : Bool × Bool × Word :=
  (Machine.drive a (fun _ ↦ M - 1)).move state

def stop (M : ℕ) (state : Word) : Bool := (move a M state).1
def guess (M : ℕ) (state : Word) : Bool := (move a M state).2.1
def req (M : ℕ) (state : Word) : Word := (move a M state).2.2

def advance (M : ℕ) (state reply : Word) : Word :=
  D1Port.advance a (fun _ ↦ M - 1) state reply

variable {X : Type} {e : X ↪ Word} {z M : X → ℕ} {t s r : X → Word}

@[fun_prop] theorem init_time (hz : ComputableInPolyTime z e encUnary)
    (ht : ComputableInPolyTime t e encBits) :
    ComputableInPolyTime (fun x ↦ init a (z x) (t x)) e encBits :=
  D1Port.boot_time a (fun _ ↦ 0) (.const 0) hz ht

@[fun_prop] theorem move_time (hM : ComputableInPolyTime M e encUnary)
    (hs : ComputableInPolyTime s e encBits) :
    ComputableInPolyTime (fun x ↦ move a (M x) (s x)) e
      (encProd encBool (encProd encBool encBits)) := by
  have tag := (left_time (right_time hs)).decide_eq' (.const [true])
  have v := a.fast.move.comp (right_time (right_time (right_time hs)))
  exact tag.ite_decide (Machine.parse_time (unary_sub' hM (.const 1)) v)
    (.const (true,false,[]))

@[fun_prop] theorem stop_time (hM : ComputableInPolyTime M e encUnary)
    (hs : ComputableInPolyTime s e encBits) :
    ComputableInPolyTime (fun x ↦ stop a (M x) (s x)) e encBool :=
  (move_time a hM hs).fst'

@[fun_prop] theorem guess_time (hM : ComputableInPolyTime M e encUnary)
    (hs : ComputableInPolyTime s e encBits) :
    ComputableInPolyTime (fun x ↦ guess a (M x) (s x)) e encBool :=
  (move_time a hM hs).snd'.fst'

@[fun_prop] theorem req_time (hM : ComputableInPolyTime M e encUnary)
    (hs : ComputableInPolyTime s e encBits) :
    ComputableInPolyTime (fun x ↦ req a (M x) (s x)) e encBits :=
  (move_time a hM hs).snd'.snd'

@[fun_prop] theorem advance_time (hM : ComputableInPolyTime M e encUnary)
    (hs : ComputableInPolyTime s e encBits) (hr : ComputableInPolyTime r e encBits) :
    ComputableInPolyTime (fun x ↦ advance a (M x) (s x) (r x)) e encBits :=
  (stop_time a hM hs).ite hs (D1Port.react_time a (fun _ ↦ 0) (.const 0) hs hr)

end Driver

variable {P : ℕ → Suite} {bits : ℕ → ℕ} {z Q M n : ℕ}
    {S : Setup P bits} {W : Wire P} {a : Machine.Program} {tape : Word}

def code (tr : D1Port.World P bits z Q M Machine.Cell) (j : ℕ) : Word :=
  Machine.memory z (tr.step j).value.app.localState

abbrev actual (tr : D1Port.World P bits z Q M Machine.Cell) (q : Fin Q) :=
  D1Port.responseAt tr q (Stage.selectWord (tr.idx q) q (tr.cmd q) (tr.deposited q)).1

variable {tr : D1Port.World P bits z Q (n+1) Machine.Cell}
    (player : tr.client = D1Port.client S W a z n tape)
include player

theorem init_eq : init a z tape = code tr 0 := by
  rw [code,tr.start]
  change init a z tape = Machine.memory z tr.client.init
  rw [player]
  exact D1Port.boot_eq S W a (fun _ ↦ n) z tape

theorem move_step (j : ℕ) :
    move a (n+1) (code tr j) =
      command requestCode (Stage.command tr.client (tr.step j).value.app) := by
  rw [player]
  exact D1Port.move_eq S W a (fun _ ↦ n) z tape _

theorem move_eq (q : Fin Q) :
    move a (n+1) (code tr q.val) = command requestCode (tr.cmd q) := by
  rw [move_step player,Stage.Trace.cmd,Stage.command,Stage.command]
  exact congrArg (fun s ↦ command requestCode (tr.client.move s)) (tr.same q).2.1.symm

theorem stop_eq (q : Fin Q) :
    stop a (n+1) (code tr q.val) = (command requestCode (tr.cmd q)).1 :=
  congrArg Prod.fst (move_eq player q)

theorem guess_eq (q : Fin Q) :
    guess a (n+1) (code tr q.val) = (command requestCode (tr.cmd q)).2.1 :=
  congrArg (fun w ↦ w.2.1) (move_eq player q)

theorem req_eq (q : Fin Q) :
    req a (n+1) (code tr q.val) = (command requestCode (tr.cmd q)).2.2 :=
  congrArg (fun w ↦ w.2.2) (move_eq player q)

theorem advance_eq (q : Fin Q) :
    advance a (n+1) (code tr q.val) (D1Port.replyCode S W z (actual tr q)) =
      code tr (q.val+1) := by
  rw [code,code,← (tr.same q).2.1,tr.last]
  dsimp only [Stage.settled,actual,D1Port.responseAt,Stage.Trace.cmd,Stage.Trace.idx]
  rw [player]
  exact D1Port.advance_eq S W a (fun _ ↦ n) z tape (tr.app q) q (tr.patch q) _ _

theorem resolve_eq (q : Fin Q) :
    D1Logic.resolve Q (D1Logic.encode Q (tr.base q.val).state)
      (stop a (n+1) (code tr q.val)) (req a (n+1) (code tr q.val)) =
      D1Port.decisionCode ((tr.idx q).plan (tr.cmd q)) := by
  rw [stop_eq player,req_eq player,← tr.old]
  exact D1Logic.resolve_value (D1Logic.sized_idx tr q).2.le (tr.cmd q)

theorem accept_eq :
    D1Logic.accept (D1Logic.encode Q (tr.base Q).state) tr.k
      (stop a (n+1) (code tr Q)) (guess a (n+1) (code tr Q)) =
      tr.machine.accept (tr.step Q).value.app := by
  rw [stop,guess,move_step player]
  have ok := (D1Logic.sized_base tr Q le_rfl).1
  exact D1Logic.accept_value tr.client tr.k _ ok.valid ok.rank

theorem code_length_of_budget {t : ℕ} (budget : D1Port.Budget S W z t tr)
    (initial : z + tape.length ≤ t) (j : ℕ) (hj : j ≤ Q) :
    (code tr j).length ≤ Machine.space a (D1Port.replyCap t) :=
  budget.prefix_length player initial _ (Nat.mul_le_mul_right _ hj)

theorem code_length_of_le {r lane : ℕ} (ht : tape.length ≤ r)
    (h : (D1Exec.laneCode S W z tr.lane).length ≤ lane) (j : ℕ) (hj : j ≤ Q) :
    (code tr j).length ≤ D1Port.room a Q (n+1) (bits z) z r lane :=
  code_length_of_budget player (D1Port.budget_of_length r h) (by unfold D1Port.baseSize; omega)
    j hj

theorem code_length {lane : ℕ} (h : (D1Exec.laneCode S W z tr.lane).length ≤ lane)
    (j : ℕ) (hj : j ≤ Q) :
    (code tr j).length ≤ D1Port.room a Q (n+1) (bits z) z tape.length lane :=
  code_length_of_le player le_rfl h j hj

theorem covered_length {T : ℕ} {rows : Fin T → Embedding.Work P bits z (Q*(n+1+1))}
    (h : D1Exec.Covered rows tr.lane) (j : ℕ) (hj : j ≤ Q) :
    (code tr j).length ≤ D1Port.room a Q (n+1) (bits z) z tape.length
      (D1Exec.memory (Q*(n+1+1)) (D1Exec.bank S W z rows).length) :=
  code_length player h.length j hj

end BeeKEMVariants.Dynamic.D1PortRun
