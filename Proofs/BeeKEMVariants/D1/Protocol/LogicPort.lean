module

public import Proofs.BeeKEMVariants.D1.Machine.Port
public import Proofs.BeeKEMVariants.D1.Protocol.LogicBound

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.D1Logic

open Security Security.Live Security.Live.Wide
open Security.PPT (Word)
open Security.PPT.Frontier Security.PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime

variable {A : Type} {enc : A ↪ Word} {M Q i j : Nat}
    {g : History (Fin M)} {o : Option (Fin M)} {v : View} {x a : Fin M}

open BeeKEMVariants.Dynamic
open Security.IdealSecret (Bits)
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits : Nat → Nat} {z n k : Nat}

theorem ev_eq (e : Event (Fin M)) : ev e = D1Port.eventCode e := by
  cases e <;> rfl

theorem decision_eq (d : Ledger.Decision (Fin M)) : decision d = D1Port.decisionCode d := by
  cases d with
  | publish e => rw [decision, ev_eq]; rfl
  | _ => rfl

def count (w : Word) (x : Nat) : Nat := if online w then userCount w x else 0

theorem count_value {s : Ledger.State (Fin M)} (bound : s.hist.rank ≤ Q+2) (x : Fin M) :
    count (code Q s.owner s.hist) x.val = s.count x := by
  rw [count, online_code, Ledger.State.count]
  cases s.owner with
  | none => rfl
  | some a => exact count_code a x bound

def resolve (q : Nat) (z : Word) (stop : Bool) (req : Word) : Word :=
  if stop then deny else plan q z req

def tick (m q : Nat) (z : Word) (stop : Bool) (req d : Word) : Word :=
  if stop then z else commit m q z req d

def exposeList (w d : Word) (k : Nat) : List Nat :=
  if kind d = 4 then held w (uid d) k else []

def accept (z : Word) (k : Nat) (stop guess : Bool) := stop && guess && check z k

theorem resolve_value {s : Stage.Index Q (M+1)} (bound : s.state.hist.rank ≤ Q+2)
    (u : Stage.Command (M+1)) :
    resolve Q (encode Q s.state) (command requestCode u).1 (command requestCode u).2.2 =
      D1Port.decisionCode (s.plan u) := by
  rw [← decision_eq]
  cases u with
  | inl _ => rfl
  | inr r => exact plan_value bound r

theorem tick_value {s : Stage.Index Q (M+1)} (ok : Ledger.Valid s.state)
    (lt : s.state.hist.rank < Q+2) (q : Fin Q) (u : Stage.Command (M+1)) :
    tick M Q (encode Q s.state) (command requestCode u).1 (command requestCode u).2.2
      (D1Port.decisionCode (s.plan u)) = encode Q (s.next q u).state := by
  rw [← decision_eq]
  cases u with
  | inl _ => rfl
  | inr r => exact commit_value r ok lt

theorem exposeList_value {s : Stage.Index Q M} (bound : s.state.hist.rank ≤ Q+2)
    (u : Stage.Command M) (k : Nat) :
    exposeList (code Q s.state.owner s.state.hist) (D1Port.decisionCode (s.plan u)) k =
      Stage.exposeList k s u := by
  rw [← decision_eq, Stage.exposeList]
  cases s.plan u with
  | ask b i => cases b <;> simp [exposeList, decision]
  | _ => simp [exposeList, decision, deny, held_value _ _ _ bound]

theorem accept_value {T S W : Type} (c : Stage.Client (M+1) T S W A) (k : Nat)
    (x : Stage.App Q (M+1) T W A) (ok : Ledger.Valid x.data.idx.state)
    (bound : x.data.idx.state.hist.rank ≤ Q+2) :
    accept (encode Q x.data.idx.state) k (command requestCode (Stage.command c x)).1
      (command requestCode (Stage.command c x)).2.1 = Stage.accept c k x := by
  rw [accept, check_value ok bound, Stage.accept]
  cases Stage.command c x <;> rfl

def patches (W : PPT.Wire P) (z : Nat) (d : Stage.Public Q M (P z).PK (Bits n)) : Word :=
  tab (Q+2) fun i ↦ D1Port.patchCode W z (d.messages i)

def initPatches (q : Nat) : Word := repeatTab (q+2) []

def savePatch (q : Nat) (w d table batch : Word) : Word :=
  if kind d = 2 then writeTab (q+2) table (eventId w) batch else table

theorem initPatches_value (W : PPT.Wire P) (z Q n : Nat) (anchor : Fin M) :
    initPatches Q = patches (n := n) W z (Stage.Public.init (Q := Q) anchor) := rfl

theorem savePatch_value (W : PPT.Wire P) (d : Stage.Public Q M (P z).PK (Bits n))
    (q : Fin Q) (u : Stage.Command M) (w : Stage.Patch (P z).PK (Bits n)) :
    savePatch Q (code Q d.idx.state.owner d.idx.state.hist)
      (D1Port.decisionCode (d.idx.plan u)) (patches W z d) (D1Port.patchCode W z w) =
      patches W z (d.next q u w) := by
  rw [← decision_eq, savePatch, rank_code, patches, patches]
  have attached : kind (decision (d.idx.plan u)) = 2 ↔ (d.idx.event u).isSome = true := by
    unfold Stage.Index.event
    cases d.idx.plan u with
    | ask b _ => cases b <;> simp [decision]
    | _ => simp [decision, deny]
  simp only [Stage.Public.next, attached]
  by_cases hit : (d.idx.event u).isSome = true
  · simp only [ite_eq_left hit]
    apply eq_tab
    intro i hi
    rw [get_tab hi, Function.update_apply]
    split <;> rfl
  · simp only [ite_eq_right hit]

def history (w xs : Word) (x : Nat) : Word :=
  D1Port.fetchHistory (messages w) (edges w) xs (box w x)

theorem history_value (W : PPT.Wire P) (d : Stage.Public Q M (P z).PK (Bits n))
    (bound : d.idx.state.hist.rank ≤ Q+2) (x : Fin M) :
    history (code Q d.idx.state.owner d.idx.state.hist) (patches W z d) x.val =
      D1Port.historyCode W z (((d.idx.state.hist.inbox x).sort (· ≤ ·)).map d.fetch) := by
  rw [history, box_code]
  apply D1Port.fetchHistory_eq
  intro i mem
  have hi := Small.box x bound i mem
  exact ⟨(msg_code _ _ hi).trans (ev_eq _), past_code _ _ hi, get_tab hi _⟩

def answer (w req d xs batch values session : Word) : Word :=
  let x := D1Port.recipient d
  D1Port.responseWord req d (eventId w) (count w x) (box w x) batch
    (history w xs x) values session

theorem answer_value (S : Setup P bits) (W : PPT.Wire P)
    (d : Stage.Public Q (M+1) (P z).PK (Bits (bits z)))
    (bound : d.idx.state.hist.rank ≤ Q+2) (u : Stage.Command (M+1))
    (w : Stage.Patch (P z).PK (Bits (bits z))) (v : Stage.Held (P z).SK)
    (y : Option (Bits (bits z))) :
    answer (code Q d.idx.state.owner d.idx.state.hist) (command requestCode u).2.2
      (D1Port.decisionCode (d.idx.plan u)) (patches W z d) (D1Port.patchCode W z w)
      (D1Port.heldCode S z v) (D1Exec.optional List.ofFn y) =
      D1Port.replyCode S W z (Stage.response d u w v y) := by
  unfold answer
  rw [rank_code]
  apply D1Port.responseWord_eq
  · intro e hit
    rw [hit, D1Port.recipient_publish]
    exact ⟨count_value bound _, box_code ..⟩
  · intro x hit
    rw [hit, D1Port.recipient_expose]
    exact ⟨count_value bound _, box_code .., history_value W d bound x⟩

@[fun_prop] theorem count_time {w : A → Word} {x : A → Nat}
    (hw : ComputableInPolyTime w enc encBits)
    (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun z ↦ count (w z) (x z)) enc encUnary := by
  unfold count
  fun_prop

@[fun_prop] theorem resolve_time {q : A → Nat} {s : A → Word} {stop : A → Bool} {r : A → Word}
    (hq : ComputableInPolyTime q enc encUnary)
    (hs : ComputableInPolyTime s enc encBits)
    (hstop : ComputableInPolyTime stop enc encBool)
    (hr : ComputableInPolyTime r enc encBits) :
    ComputableInPolyTime (fun z ↦ resolve (q z) (s z) (stop z) (r z)) enc encBits := by
  unfold resolve
  fun_prop

@[fun_prop] theorem tick_time {m : A → Nat} {q : A → Nat} {s : A → Word} {stop : A → Bool} {r : A → Word} {d : A → Word}
    (hm : ComputableInPolyTime m enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary)
    (hs : ComputableInPolyTime s enc encBits)
    (hstop : ComputableInPolyTime stop enc encBool)
    (hr : ComputableInPolyTime r enc encBits)
    (hd : ComputableInPolyTime d enc encBits) :
    ComputableInPolyTime (fun z ↦ tick (m z) (q z) (s z) (stop z) (r z) (d z)) enc encBits := by
  unfold tick
  fun_prop

@[fun_prop] theorem exposeList_time {w : A → Word} {d : A → Word} {k : A → Nat}
    (hw : ComputableInPolyTime w enc encBits)
    (hd : ComputableInPolyTime d enc encBits)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun z ↦ exposeList (w z) (d z) (k z)) enc (encList encUnary) := by
  unfold exposeList
  fun_prop

@[fun_prop] theorem accept_time {s : A → Word} {k : A → Nat} {stop : A → Bool} {guess : A → Bool}
    (hs : ComputableInPolyTime s enc encBits)
    (hk : ComputableInPolyTime k enc encUnary)
    (hstop : ComputableInPolyTime stop enc encBool)
    (hguess : ComputableInPolyTime guess enc encBool) :
    ComputableInPolyTime (fun z ↦ accept (s z) (k z) (stop z) (guess z)) enc encBool := by
  unfold accept
  fun_prop

@[fun_prop] theorem initPatches_time {q : A → Nat}
    (hq : ComputableInPolyTime q enc encUnary) :
    ComputableInPolyTime (fun z ↦ initPatches (q z)) enc encBits := by
  unfold initPatches
  fun_prop

@[fun_prop] theorem savePatch_time {q : A → Nat} {w : A → Word} {d : A → Word} {xs : A → Word} {batch : A → Word}
    (hq : ComputableInPolyTime q enc encUnary)
    (hw : ComputableInPolyTime w enc encBits)
    (hd : ComputableInPolyTime d enc encBits)
    (hxs : ComputableInPolyTime xs enc encBits)
    (hbatch : ComputableInPolyTime batch enc encBits) :
    ComputableInPolyTime (fun z ↦ savePatch (q z) (w z) (d z) (xs z) (batch z)) enc encBits := by
  unfold savePatch
  fun_prop

@[fun_prop] theorem history_time {w : A → Word} {xs : A → Word} {x : A → Nat}
    (hw : ComputableInPolyTime w enc encBits)
    (hxs : ComputableInPolyTime xs enc encBits)
    (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun z ↦ history (w z) (xs z) (x z)) enc encBits := by
  exact D1Port.fetchHistory_time (messages_time hw) (edges_time hw) hxs (box_time hw hx)

@[fun_prop] theorem answer_time {w : A → Word} {r : A → Word} {d : A → Word} {xs : A → Word} {batch : A → Word} {values : A → Word} {session : A → Word}
    (hw : ComputableInPolyTime w enc encBits)
    (hr : ComputableInPolyTime r enc encBits)
    (hd : ComputableInPolyTime d enc encBits)
    (hxs : ComputableInPolyTime xs enc encBits)
    (hbatch : ComputableInPolyTime batch enc encBits)
    (hvalues : ComputableInPolyTime values enc encBits)
    (hsession : ComputableInPolyTime session enc encBits) :
    ComputableInPolyTime (fun z ↦ answer (w z) (r z) (d z) (xs z) (batch z) (values z) (session z)) enc encBits := by
  have x := D1Port.recipient_time hd
  exact D1Port.responseWord_time hr hd (eventId_time hw) (count_time hw x) (box_time hw x)
    hbatch (history_time hw hxs x) hvalues hsession

end Proofs.BeeKEM.Variants.C1.D1Logic
