module

public import Proofs.BeeKEMVariants.D1.Protocol.LogicPlan

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.D1Logic

open Security Security.Live Security.Live.Wide
open Security.PPT (Word)
open Security.PPT.Frontier Security.PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime

variable {A : Type} {enc : A ↪ Word} {M Q i j : Nat}
    {g : History (Fin M)} {o : Option (Fin M)} {v : View} {x a : Fin M}

theorem node_publish {g : History (User M)} (o : Option (User M)) (a : Event (User M))
    (lt : g.rank < Q+2) :
    publishMsg M Q (code Q o g) a.author.val (ev a) = code Q o (g.publish a) := by
  simp only [publishMsg, founder_code, origin_code, rank_code, seen_code, edges_code,
    senders_code, table_code, boxes_code, boxes, get_arr,
    enterId_value lt (Small.view lt.le), enterId_value lt (Small.box a.author lt.le)]
  rw [code, History.publish_rank, History.publish_seen]
  congr 1
  · apply eq_tab
    intro i hi
    simp only [get_dagCode_of_lt g.dag hi, inView_value,
      History.publish, History.newDag, grow, parents, History.rank, decide_eq_true_eq]
    split_ifs <;> rfl
  · apply eq_tab
    intro i hi
    rw [senders, get_tab hi]
    simp only [History.publish, History.posted]
    split <;> rfl
  · apply eq_tab
    intro i hi
    rw [table, get_tab hi]
    simp only [History.publish, History.posted]
    split <;> rfl
  · unfold writeTab boxes
    apply tab_eq
    intro y
    simp only [get_arr, Fin.val_inj]
    by_cases h : y = a.author
    · subst y
      rw [ite_eq_left rfl, History.publish_inbox]
    · rw [ite_eq_right h, History.publish_other _ _ h]

theorem node_receive {g : History (User M)} (o : Option (User M)) (x : User M)
    (hi : i ∈ g.seen) (bound : g.rank ≤ Q+2) :
    receiveMsg M Q (code Q o g) x.val i = code Q o (g.receive x i) := by
  simp only [receiveMsg, founder_code, origin_code, rank_code, seen_code, edges_code,
    senders_code, table_code, boxes_code, boxes, get_arr,
    combineSeen_value g.dag (Small.view bound i hi) (Small.box x bound)]
  rw [code]
  congr 1
  unfold writeTab boxes
  apply tab_eq
  intro y
  simp only [get_arr, Fin.val_inj]
  by_cases h : y = x
  · subst y
    rw [ite_eq_left rfl, History.receive_inbox _ _ _ hi]
  · rw [ite_eq_right h, History.receive_other _ _ _ h]

def start (m q anchor : Nat) : Word :=
  pair (ledger 0 absent 1 (viewCode ∅) (repeatTab (q+2) (viewCode ∅))
      (repeatTab (q+2) (unaryWord anchor)) (repeatTab (q+2) (mark 1 anchor anchor))
      (repeatTab (m+1) (viewCode ∅))) (pair (viewCode ∅) [])

theorem start_value (Q : Nat) (anchor : User M) :
    start M Q anchor.val = encode Q (Ledger.init anchor) := by
  have empty : repeatTab (M+1) (viewCode ∅) = boxes (History.empty anchor) :=
    tab_eq fun _ ↦ rfl
  rw [start, empty]
  rfl

def setCreator (w : Word) (u : Nat) : Word :=
  ledger u (present (unaryWord u)) (eventId w) (seenIds w)
    (edges w) (authors w) (messages w) (inboxes w)

def nextCore (m q : Nat) (w d : Word) : Word :=
  if kind d = 1 then setCreator w (uid d)
  else if kind d = 2 then publishMsg m q w (uid (right d)) (right d)
  else if kind d = 3 then receiveMsg m q w (uid d) (arg d)
  else w

def nextUsed (q : Nat) (v d : Word) : Word :=
  if kind d = 5 ∨ kind d = 6 then enterId q v (arg d) else v

def number (w d : Word) : Nat :=
  if kind d = 2 then eventId w
  else if kind d = 3 ∨ kind d = 5 ∨ kind d = 6 then arg d
  else 0

def op (w req d : Word) : Nat :=
  if kind req = 4 ∨ kind req = 6 then foundId (lookup w (uid req) (param req))
  else number w d

def postView (updated d : Word) : Word :=
  if kind d = 2 then seenIds updated
  else if kind d = 3 then box updated (uid d)
  else viewCode ∅

def observed (w updated req d : Word) : Word :=
  if kind req = 5 then box w (uid req)
  else if kind req = 4 ∨ kind req = 6 then seenIds w
  else postView updated d

def commit (m q : Nat) (z req d : Word) : Word :=
  let w := left z
  let updated := nextCore m q w d
  let entry := recordCode req (op w req d) (observed w updated req d)
  pair updated (pair (nextUsed q (used z) d) (snocLog (journal z) entry))

def step (m q : Nat) (z req : Word) : Word := commit m q z req (plan q z req)

@[simp] theorem kind_post (w : Word) : kind (post w) = 2 := by
  rw [kind, post, left_pair, unaryWord_length]

@[simp] theorem right_post (w : Word) : right (post w) = w := right_pair _ _

theorem setCreator_value (Q : Nat) (o : Option (Fin M)) (g : History (Fin M)) (u : Fin M) :
    setCreator (code Q o g) u.val = code Q (some u) g := by
  rw [setCreator, rank_code, seen_code, edges_code, senders_code, table_code, boxes_code]
  rfl

section Values
variable {s : Ledger.State (User M)} (r : Request (User M))

theorem nextCore_value (lt : s.hist.rank < Q+2) :
    nextCore M Q (code Q s.owner s.hist) (decision (Ledger.plan s r)) =
      code Q (Ledger.step s r).owner (Ledger.step s r).hist := by
  change _ = code Q (Ledger.nextOwner s (Ledger.plan s r)) (Ledger.nextHist s (Ledger.plan s r))
  cases hit : Ledger.plan s r with
  | receive x i =>
    have known := (Ledger.receive_origin hit).2.2.1
    simp [nextCore, decision, node_receive _ _ known lt.le, Ledger.nextOwner, Ledger.nextHist]
  | publish a =>
    simp [nextCore, decision, uid_ev, node_publish _ _ lt, Ledger.nextOwner, Ledger.nextHist]
  | create u => simp [nextCore, decision, setCreator_value, Ledger.nextOwner, Ledger.nextHist]
  | ask b _ => cases b <;> simp [nextCore, decision, Ledger.nextOwner, Ledger.nextHist]
  | _ => simp [nextCore, decision, deny, Ledger.nextOwner, Ledger.nextHist]

theorem nextUsed_value (ok : Ledger.Valid s) (bound : s.hist.rank ≤ Q+2) :
    nextUsed Q (viewCode s.used) (decision (Ledger.plan s r)) = viewCode (Ledger.step s r).used := by
  change _ = viewCode (Ledger.nextUsed s (Ledger.plan s r))
  cases hit : Ledger.plan s r with
  | ask b i =>
    have hi := Small.view bound i (Ledger.ask_seen hit)
    have le := (Small.view bound).mono ok.used
    cases b <;> simp [nextUsed, decision, Ledger.nextUsed, enterId_value hi le]
  | _ => simp [nextUsed, decision, deny, Ledger.nextUsed]

theorem number_value (Q : Nat) (s : Ledger.State (User M)) (d : Ledger.Decision (User M)) :
    number (code Q s.owner s.hist) (decision d) = Ledger.number s d := by
  cases d with
  | ask b i => cases b <;> simp [number, decision, Ledger.number]
  | _ => simp [number, decision, deny, Ledger.number, rank_code]

theorem op_value (d : Ledger.Decision (User M)) (bound : s.hist.rank ≤ Q+2) :
    op (code Q s.owner s.hist) (requestCode r) (decision d) = Ledger.op s r d := by
  cases r <;> simp [op, Ledger.op, kind, uid, param, requestCode, left_pair, right_pair,
    number_value]
  all_goals
    rename_i u c
    exact (congrArg foundId (lookup_value bound u c)).trans (foundId_value _ )

theorem postView_value (Q : Nat) (s : Ledger.State (User M)) (d : Ledger.Decision (User M)) :
    postView (code Q (Ledger.nextOwner s d) (Ledger.nextHist s d)) (decision d) =
      viewCode (match d with
      | .publish _ => (Ledger.nextHist s d).seen
      | .receive x _ => (Ledger.nextHist s d).inbox x
      | _ => ∅) := by
  cases d with
  | ask b i => cases b <;> simp [postView, decision]
  | _ => simp [postView, decision, deny, box_code, seen_code]

theorem observed_value (Q : Nat) (s : Ledger.State (User M)) (r : Request (User M))
    (d : Ledger.Decision (User M)) :
    observed (code Q s.owner s.hist) (code Q (Ledger.nextOwner s d) (Ledger.nextHist s d))
      (requestCode r) (decision d) = viewCode (Ledger.observed s r d) := by
  cases r <;> simp [observed, Ledger.observed, kind, uid, requestCode, left_pair, right_pair,
    box_code, seen_code, postView_value]
  all_goals cases d <;> rfl

theorem commit_value (ok : Ledger.Valid s) (lt : s.hist.rank < Q+2) :
    commit M Q (encode Q s) (requestCode r) (decision (Ledger.plan s r)) =
      encode Q (Ledger.step s r) := by
  let d := Ledger.plan s r
  let ans : Answer Unit Unit := ⟨(), (), Ledger.op s r d, Ledger.observed s r d, false⟩
  simp only [commit, core_encode, used_encode, journal_encode, nextCore_value r lt,
    nextUsed_value r ok lt.le, op_value r (Ledger.plan s r) lt.le]
  have view : observed (code Q s.owner s.hist)
      (code Q (Ledger.step s r).owner (Ledger.step s r).hist) (requestCode r)
      (decision d) = viewCode (Ledger.observed s r d) := observed_value Q s r d
  have recorded : recordCode (requestCode r) (Ledger.op s r d)
      (viewCode (Ledger.observed s r d)) = queryCode (Ledger.entry s r d) :=
    recordCode_value r ans
  rw [view, recorded, snocLog_value]
  rfl

theorem step_value (ok : Ledger.Valid s) (lt : s.hist.rank < Q+2) :
    step M Q (encode Q s) (requestCode r) = encode Q (Ledger.step s r) := by
  rw [step, plan_value lt.le, commit_value r ok lt]

end Values

def check (z : Word) (k : Nat) : Bool :=
  Inspect.predicate (edges (left z)) (journal z) k

theorem dag_bound (ok : g.Reachable) (bound : g.rank ≤ Q+2) : DagBound Q g.dag := by
  induction ok with
  | start => exact fun _ _ ↦ rfl
  | deliver _ _ _ ih => exact ih bound
  | @send g _ a _ =>
    intro i hi
    rw [History.publish_rank] at bound
    have h : g.rank < i := bound.trans hi
    have missing : i ∉ g.seen := fun m ↦ (g.before m).not_ge h.le
    change parents g.dag g.seen (g.inbox a.author) i = ∅
    rw [parents, ite_eq_right (show i ≠ nextId g.seen from h.ne'), ite_eq_right missing]

theorem check_value {s : Ledger.State (User M)} (ok : Ledger.Valid s)
    (bound : s.hist.rank ≤ Q+2) (k : Nat) :
    check (encode Q s) k = Ledger.check s k := by
  rw [Bool.eq_iff_iff, check, core_encode, edges_code, journal_encode,
    Inspect.predicate_iff (dag_bound ok.reachable bound), Ledger.check_iff]

@[fun_prop] theorem start_time {m : A → Nat} {q : A → Nat} {x : A → Nat}
    (hm : ComputableInPolyTime m enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary)
    (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun z ↦ start (m z) (q z) (x z)) enc encBits := by
  unfold start
  fun_prop

@[fun_prop] theorem setCreator_time {w : A → Word} {x : A → Nat}
    (hw : ComputableInPolyTime w enc encBits)
    (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun z ↦ setCreator (w z) (x z)) enc encBits := by
  unfold setCreator
  fun_prop

@[fun_prop] theorem nextCore_time {m : A → Nat} {q : A → Nat} {w : A → Word} {d : A → Word}
    (hm : ComputableInPolyTime m enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary)
    (hw : ComputableInPolyTime w enc encBits)
    (hd : ComputableInPolyTime d enc encBits) :
    ComputableInPolyTime (fun z ↦ nextCore (m z) (q z) (w z) (d z)) enc encBits := by
  unfold nextCore
  fun_prop

@[fun_prop] theorem nextUsed_time {q : A → Nat} {v : A → Word} {d : A → Word}
    (hq : ComputableInPolyTime q enc encUnary)
    (hv : ComputableInPolyTime v enc encBits)
    (hd : ComputableInPolyTime d enc encBits) :
    ComputableInPolyTime (fun z ↦ nextUsed (q z) (v z) (d z)) enc encBits := by
  unfold nextUsed
  fun_prop

@[fun_prop] theorem number_time {w : A → Word} {d : A → Word}
    (hw : ComputableInPolyTime w enc encBits)
    (hd : ComputableInPolyTime d enc encBits) :
    ComputableInPolyTime (fun z ↦ number (w z) (d z)) enc encUnary := by
  unfold number
  fun_prop

@[fun_prop] theorem op_time {w : A → Word} {r : A → Word} {d : A → Word}
    (hw : ComputableInPolyTime w enc encBits)
    (hr : ComputableInPolyTime r enc encBits)
    (hd : ComputableInPolyTime d enc encBits) :
    ComputableInPolyTime (fun z ↦ op (w z) (r z) (d z)) enc encUnary := by
  unfold op
  fun_prop

@[fun_prop] theorem postView_time {n : A → Word} {d : A → Word}
    (hn : ComputableInPolyTime n enc encBits)
    (hd : ComputableInPolyTime d enc encBits) :
    ComputableInPolyTime (fun z ↦ postView (n z) (d z)) enc encBits := by
  unfold postView
  fun_prop

@[fun_prop] theorem observed_time {w : A → Word} {n : A → Word} {r : A → Word} {d : A → Word}
    (hw : ComputableInPolyTime w enc encBits)
    (hn : ComputableInPolyTime n enc encBits)
    (hr : ComputableInPolyTime r enc encBits)
    (hd : ComputableInPolyTime d enc encBits) :
    ComputableInPolyTime (fun z ↦ observed (w z) (n z) (r z) (d z)) enc encBits := by
  unfold observed
  fun_prop

@[fun_prop] theorem commit_time {m : A → Nat} {q : A → Nat} {s : A → Word} {r : A → Word} {d : A → Word}
    (hm : ComputableInPolyTime m enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary)
    (hs : ComputableInPolyTime s enc encBits)
    (hr : ComputableInPolyTime r enc encBits)
    (hd : ComputableInPolyTime d enc encBits) :
    ComputableInPolyTime (fun z ↦ commit (m z) (q z) (s z) (r z) (d z)) enc encBits := by
  unfold commit
  fun_prop

@[fun_prop] theorem step_time {m : A → Nat} {q : A → Nat} {s : A → Word} {r : A → Word}
    (hm : ComputableInPolyTime m enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary)
    (hs : ComputableInPolyTime s enc encBits)
    (hr : ComputableInPolyTime r enc encBits) :
    ComputableInPolyTime (fun z ↦ step (m z) (q z) (s z) (r z)) enc encBits := by
  unfold step
  fun_prop

@[fun_prop] theorem check_time {s : A → Word} {k : A → Nat}
    (hs : ComputableInPolyTime s enc encBits)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun z ↦ check (s z) (k z)) enc encBool := by
  unfold check
  fun_prop

end Proofs.BeeKEM.Variants.C1.D1Logic
