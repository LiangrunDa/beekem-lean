module

public import Proofs.BeeKEMVariants.D1.Play.Diagram

@[expose] public section

noncomputable section

namespace BeeKEMVariants.Dynamic.Play
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Roster Stage Controller Replay
open Live.Wide.Select.Meter (Actor)

variable {Q M : ℕ} {P S W A : Type}
    {q : Fin Q} {s : Public Q M P W} {r : Request (Fin M)}

variable (z : Trace Q M P S W A) (bad : Public Q M P W → Bool)

def view (n : ℕ) := (z.step n).value.app.data
def state (n : ℕ) := (z.step n).value.app.localState
def instanceOf : Setup Q M P S W := ⟨z.k,z.π,z.lane,bad⟩
def offer (a : Point Q M) := z.coin a.1 true

theorem old_view (q : Fin Q) : view z q.val = (z.app q).data := (z.same q).1.symm
theorem old_move (q : Fin Q) : z.client.move (state z q.val) = z.cmd q :=
  congrArg z.client.move (z.same q).2.1.symm

theorem purse (hit : z.cmd q = .inr r) :
    kept (instanceOf z bad) (view z q.val) r =
      contents z.k (z.idx q) q (z.cmd q) (z.keys q) := by
  have eq : (view z q.val).idx = z.idx q := (z.old q).symm
  simp only [kept,eq,← hit]
  cases h : (z.idx q).plan (z.cmd q) with
  | expose x =>
    rw [Recover.expose_held z h]
    rfl
  | _ => simp [contents,exposeList,h]

theorem delivery (hit : z.cmd q = .inr r) :
    answerWord (instanceOf z bad) (view z q.val) q r
      ((loc (view z q.val) q r).map (offer z)) =
      (selectWord (z.idx q) q (z.cmd q) (z.deposited q)).1 := by
  have eq : (view z q.val).idx = z.idx q := (z.old q).symm
  rw [z.word_eq]
  simp only [answerWord,loc,demand,readWord,eq,← hit]
  cases h : (z.idx q).plan (z.cmd q) with
  | ask b i => cases b <;> simp [offer,Trace.coin,instanceOf]
  | _ => rfl

def current (q : Fin Q) (r : Request (Fin M)) :=
  respond (instanceOf z bad) (view z q.val) q r ((loc (view z q.val) q r).map (offer z))

theorem next_view (q : Fin Q) :
    view z (q.val+1) = (z.app q).data.next q (z.cmd q) (z.patch q) := by
  rw [view,z.last]
  rfl

theorem body (q : Fin Q) (r : Request (Fin M)) (hit : z.cmd q = .inr r) :
    message (instanceOf z bad).π (instanceOf z bad).d (view z q.val).idx q (.inr r) =
    z.patch q := by
  rw [old_view,← hit,z.message_eq]
  rfl

theorem current_next (hit : z.cmd q = .inr r) :
    (current z bad q r).state = view z (q.val+1) := by
  dsimp only [current,respond]
  rw [body z bad q r hit,next_view,old_view,← hit]

theorem current_reply (hit : z.cmd q = .inr r) :
    (current z bad q r).reply = response (z.app q).data (z.cmd q) (z.patch q)
      (contents z.k (z.idx q) q (z.cmd q) (z.keys q))
      (selectWord (z.idx q) q (z.cmd q) (z.deposited q)).1 := by
  dsimp only [current,respond]
  rw [body z bad q r hit,purse z bad hit,delivery z bad hit,old_view,← hit]

theorem current_bad (hit : z.cmd q = .inr r) :
    (current z bad q r).autoWin = bad (view z (q.val+1)) :=
  congrArg bad (current_next z bad hit)

def output (n : ℕ) := (z.client.move (state z n)).elim id (fun _ ↦ false)

theorem resume (hit : z.cmd q = .inr r) :
    state z (q.val+1) = z.client.react (state z q.val) (current z bad q r).reply := by
  rw [current_reply z bad hit,state,z.last]
  dsimp only [settled,conclude]
  have ask : command z.client (z.app q) = .inr r := hit
  rw [ask,hit,show state z q.val = (z.app q).localState from (z.same q).2.1.symm]
  rfl

theorem freeze {b : Bool} (hit : z.cmd q = .inl b) :
    state z (q.val+1) = state z q.val ∧
    (view z (q.val+1)).idx.state = (view z q.val).idx.state := by
  constructor
  · rw [state,z.last]
    dsimp only [settled,conclude]
    have stop : command z.client (z.app q) = .inl b := hit
    rw [stop]
    exact (z.same q).2.1
  rw [next_view,old_view,hit]
  rfl

end BeeKEMVariants.Dynamic.Play
