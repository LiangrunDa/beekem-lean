module

public import Proofs.BeeKEMVariants.D1.Stage.Message
public import Proofs.BeeKEMVariants.D1.History.RecoverJudge
public import Proofs.BeeKEMVariants.D1.Machine.PortUniform
public import Proofs.BeeKEMVariants.Common.Preload

@[expose] public section

noncomputable section

namespace BeeKEMVariants.Dynamic.Play
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Roster Stage Controller Replay
open Live.Wide.Select.Meter (Actor)

variable {Q M : ℕ} {P S W A : Type}
    {q : Fin Q} {s : Public Q M P W} {r : Request (Fin M)}

structure Setup (Q M : ℕ) (P S W : Type) where
  k : ℕ
  π : Primitive P S W
  d : Lane (Q*(M+1)) P S W
  judge : Public Q M P W → Bool

abbrev Report (Q M : ℕ) (P S W : Type) := Answer (Public Q M P W) (Reply M P S W)
abbrev Point (Q M : ℕ) := Addr Q M × Fin Q

def counter (s : Public Q M P W) (q : Fin Q) : Fin Q :=
  if h : challengeCount s.idx.state.log < Q then ⟨_,h⟩ else q

theorem counter_eq (s : Public Q M P W) (q : Fin Q)
    (time : s.idx.state.log.length = q.val) :
    (counter s q).val = challengeCount s.idx.state.log := by
  have le : challengeCount s.idx.state.log ≤ s.idx.state.log.length := List.countP_le_length
  rw [counter,dite_eq_left (show challengeCount s.idx.state.log < Q by omega)]

def demand (s : Public Q M P W) (q : Fin Q) (r : Request (Fin M)) (world : Option Bool) :
    Option (Point Q M) :=
  match s.idx.plan (.inr r), world with
  | .ask true i, some false => some (sessionOf s.idx q i,counter s q)
  | _,_ => none

def challengeBit (r : Request (Fin M)) (b : Bool) : Option Bool :=
  if r.cost = 0 then none else some b

variable (e : Setup Q M P S W)

def kept (s : Public Q M P W) (r : Request (Fin M)) : Held S :=
  match s.idx.plan (.inr r) with
  | .expose x => Recover.savedKeys e.k e.d s x
  | _ => []

def answerWord (s : Public Q M P W) (q : Fin Q) (r : Request (Fin M))
    (replacement : Option W) : Option W :=
  match replacement with
  | some a => some a
  | none => readWord s.idx q (.inr r) (fun i _ ↦ (e.d i).1.word)

def respond (s : Public Q M P W) (q : Fin Q) (r : Request (Fin M))
    (replacement : Option W) : Report Q M P S W :=
  let u := Sum.inr r
  let a := s.idx.plan u
  let v := Stage.message e.π e.d s.idx q u
  let next := s.next q u v
  ⟨next,response s u v (kept e s r) (answerWord e s q r replacement),
    Ledger.op s.idx.state r a,Ledger.observed s.idx.state r a,e.judge next⟩

theorem respond_state (v : Option W) :
    (respond e s q r v).state.idx.state = Ledger.step s.idx.state r := rfl

theorem respond_log (v : Option W) :
    (respond e s q r v).state.idx.state.log =
      s.idx.state.log ++ [r.record (respond e s q r v)] :=
  Ledger.answer_record rfl rfl

theorem respond_length (v : Option W) :
    (respond e s q r v).state.idx.state.log.length = s.idx.state.log.length + 1 := by
  simp only [respond_log,List.length_append,List.length_cons,List.length_nil]

theorem respond_count (v : Option W) :
    challengeCount (respond e s q r v).state.idx.state.log =
      challengeCount s.idx.state.log + r.cost := Ledger.challenge_count_step _ _

def call (clock : Fin Q → W) (s : Public Q M P W)
    (r : Request (Fin M)) (w : Option Bool) : Report Q M P S W :=
  if h : s.idx.state.log.length < Q then
    let q : Fin Q := ⟨_,h⟩
    respond e s q r ((demand s q r w).map (clock ∘ Prod.snd))
  else ⟨s,.denied,0,∅,false⟩

def game (x : Fin M) :
    Game (Fin M) (Fin Q → W) (Public Q M P W) (Reply M P S W) where
  init _ _ := (Public.init x,.ready)
  graph s := s.idx.state.hist.dag
  call _ := call e

end BeeKEMVariants.Dynamic.Play
