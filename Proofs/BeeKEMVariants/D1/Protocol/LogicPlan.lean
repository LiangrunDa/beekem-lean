module

public import Proofs.BeeKEMVariants.D1.Protocol.LogicPolicy

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.D1Logic

open Security Security.Live Security.Live.Wide
open Security.PPT (Word)
open Security.PPT.Frontier Security.PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime

variable {A : Type} {enc : A ↪ Word} {M Q i j : Nat}
    {g : History (Fin M)} {o : Option (Fin M)} {v : View} {x a : Fin M}

def encode (Q : Nat) (s : Ledger.State (User M)) : Word :=
  pair (code Q s.owner s.hist) (pair (viewCode s.used) (logCode s.log))

def used (z : Word) := left (right z)
def journal (z : Word) := right (right z)

theorem core_encode (Q : Nat) (s : Ledger.State (User M)) :
    left (encode Q s) = code Q s.owner s.hist := left_pair _ _
theorem used_encode (Q : Nat) (s : Ledger.State (User M)) :
    used (encode Q s) = viewCode s.used := by rw [used, encode, right_pair, left_pair]
theorem journal_encode (Q : Nat) (s : Ledger.State (User M)) :
    journal (encode Q s) = logCode s.log := by rw [journal, encode, right_pair, right_pair]

def lookup (w : Word) (u : Nat) (c : Word) :=
  if online w then findEvent w u c else absent

def fetch (w used : Word) (u : Nat) (c : Word) :=
  let idx := lookup w u c
  let i := foundId idx
  if hasEvent idx && rotate (msg w i) && !inView used i then idx else absent

def delivery (q : Nat) (w : Word) (u : Nat) (c : Word) (x : Nat) :=
  let idx := lookup w u c
  if hasEvent idx && ready q w (foundId idx) x then idx else absent

variable {s : Ledger.State (Fin M)}

theorem lookup_value (bound : s.hist.rank ≤ Q+2) (u : Fin M) (c : Nat) :
    lookup (code Q s.owner s.hist) u.val (encNat c) = maybeCode unaryWord (s.index u c) := by
  rw [lookup, online_code, Ledger.State.index]
  cases s.owner with
  | none => rfl
  | some a => exact index_code a u bound c

theorem fetch_value (bound : s.hist.rank ≤ Q+2) (u : Fin M) (c : Nat) :
    fetch (code Q s.owner s.hist) (viewCode s.used) u.val (encNat c) =
      maybeCode unaryWord (Ledger.fetch s u c) := by
  have eq : Ledger.fetch s u c =
      (s.index u c).filter fun i ↦ (s.hist.event i).row.isSome && decide (i ∉ s.used) := by
    rw [Ledger.fetch, Ledger.State.index]
    cases s.owner <;> rfl
  simp only [fetch, lookup_value bound, hasEvent_value, foundId_value, eq]
  cases hit : s.index u c with
  | none => rfl
  | some i =>
    have hi := Small.view bound i (Ledger.index_sound hit).1
    simp only [Option.isSome_some, Option.getD_some, Bool.true_and, msg_code _ _ hi,
      rotate_ev, inView_value, Option.filter, _root_.decide_not]
    split <;> rfl

theorem delivery_value (bound : s.hist.rank ≤ Q+2) (u : Fin M) (c : Nat) (x : Fin M) :
    delivery Q (code Q s.owner s.hist) u.val (encNat c) x.val =
      maybeCode unaryWord (Ledger.delivery s u c x) := by
  simp only [delivery, lookup_value bound, hasEvent_value, foundId_value, Ledger.delivery]
  cases hit : s.index u c with
  | none => rfl
  | some i =>
    have hi := Small.view bound i (Ledger.index_sound hit).1
    simp only [Option.isSome_some, Option.getD_some, Bool.true_and, ready_value _ _ _ bound hi,
      Option.filter]
    split <;> rfl

def deny := mark 0 0 0
def post (e : Word) := pair (unaryWord 2) e

def decision : Ledger.Decision (Fin M) → Word
  | .deny => deny
  | .create u => mark 1 u.val 0
  | .publish e => post (ev e)
  | .receive x i => mark 3 x.val i
  | .expose x => mark 4 x.val 0
  | .ask b i => mark (if b then 5 else 6) 0 i

def destination (t x : Nat) (idx : Word) :=
  if hasEvent idx then mark t x (foundId idx) else deny

theorem destination_receive (x : Fin M) (idx : Option Nat) :
    destination 3 x.val (maybeCode unaryWord idx) =
      decision (idx.elim .deny (.receive x)) := by
  rw [destination, hasEvent_value, foundId_value]
  cases idx <;> rfl

theorem destination_ask (b : Bool) (idx : Option Nat) :
    destination (if b then 5 else 6) 0 (maybeCode unaryWord idx) =
      decision (M := M) (idx.elim .deny (.ask b)) := by
  rw [destination, hasEvent_value, foundId_value]
  cases idx <;> rfl

def create (w : Word) (u : Nat) (xs : Word) : Word :=
  if !online w && decide (xs = []) then mark 1 u 0 else deny

def grant (q : Nat) (w : Word) (u x : Nat) : Word :=
  if online w && canGrant q w (box w u) u x then post (mark 0 u x) else deny

def revoke (q : Nat) (w : Word) (u x : Nat) : Word :=
  if online w && canRemove q w (box w u) u x then post (mark 3 u x) else deny

def renewal (q : Nat) (w : Word) (u : Nat) : Word :=
  if online w then
    if active q w (box w u) u then post (mark 2 u u)
    else if (decide (seenIds w = viewCode ∅) && decide (founder w = u)) ||
      pending q w (box w u) u then post (mark 1 u u)
    else deny
  else deny

def param (req : Word) := left (right (right req))
def recipient (req : Word) := (right (right (right req))).length

def plan (q : Nat) (z req : Word) : Word :=
  let w := left z
  let t := kind req
  let u := uid req
  let p := param req
  if t = 0 then create w u p
  else if t = 1 then grant q w u p.length
  else if t = 2 then revoke q w u p.length
  else if t = 3 then renewal q w u
  else if t = 4 then destination 5 0 (fetch w (used z) u p)
  else if t = 5 then mark 4 u 0
  else if t = 6 then destination 6 0 (fetch w (used z) u p)
  else destination 3 (recipient req) (delivery q w u p (recipient req))

private theorem empty_iff (v : View) : viewCode v = viewCode ∅ ↔ v = ∅ := by
  constructor
  · intro h
    have eq := congrArg (fun w ↦ (viewRead w).length) h
    simpa only [viewRead_value, Finset.length_sort, Finset.card_empty, Finset.card_eq_zero] using eq
  · exact congrArg _

theorem create_value (Q : Nat) (s : Ledger.State (Fin M)) (u : Fin M) (xs : List (Fin M)) :
    create (code Q s.owner s.hist) u.val (encList encUnary (xs.map Fin.val)) =
      decision (Ledger.plan s (.create u xs)) := by
  have nil : encList encUnary (xs.map Fin.val) = [] ↔ xs = [] := by
    change encList encUnary (xs.map Fin.val) = encList encUnary [] ↔ _
    rw [(encList encUnary).injective.eq_iff, List.map_eq_nil_iff]
  rw [create, online_code, Ledger.plan]
  simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isSome_eq_false_iff, Option.isNone_iff_eq_none,
    decide_eq_true_eq, nil, Policy.create_iff]
  split <;> rfl

theorem grant_value (bound : s.hist.rank ≤ Q+2) (u x : Fin M) :
    grant Q (code Q s.owner s.hist) u.val x.val = decision (Ledger.plan s (.add u x)) := by
  rw [grant, online_code, box_code, canGrant_value _ _ _ _ (Small.box u bound), Ledger.plan,
    Ledger.permit] <;> try solve | intros; contradiction
  cases s.owner with
  | none => rfl
  | some a =>
    simp only [Option.isSome_some, Bool.true_and, Option.bind_some, Policy.publish]
    split <;> rfl

theorem revoke_value (bound : s.hist.rank ≤ Q+2) (u x : Fin M) :
    revoke Q (code Q s.owner s.hist) u.val x.val = decision (Ledger.plan s (.remove u x)) := by
  rw [revoke, online_code, box_code, canRemove_value _ _ _ _ (Small.box u bound), Ledger.plan,
    Ledger.permit] <;> try solve | intros; contradiction
  cases s.owner with
  | none => rfl
  | some a =>
    simp only [Option.isSome_some, Bool.true_and, Option.bind_some, Policy.publish]
    split <;> rfl

theorem renewal_value (bound : s.hist.rank ≤ Q+2) (u : Fin M) :
    renewal Q (code Q s.owner s.hist) u.val = decision (Ledger.plan s (.update u)) := by
  rw [renewal, online_code, box_code, active_value _ _ _ (Small.box u bound),
    pending_value _ _ _ (Small.box u bound), Ledger.plan, Ledger.permit] <;> try solve | intros; contradiction
  cases s.owner with
  | none => rfl
  | some a =>
    simp only [Option.isSome_some, ite_true, Option.bind_some, Policy.publish,
      seen_code, founder_code, Option.elim, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, empty_iff, Fin.val_inj]
    split_ifs <;> rfl

theorem plan_value {s : Ledger.State (User M)} (bound : s.hist.rank ≤ Q+2)
    (r : Request (User M)) :
    plan Q (encode Q s) (requestCode r) = decision (Ledger.plan s r) := by
  cases r <;> simp [plan, core_encode, used_encode, kind, uid, param, recipient, requestCode,
    left_pair, right_pair]
  case create u xs => exact create_value Q s u xs
  case add u x => exact grant_value bound u x
  case remove u x => exact revoke_value bound u x
  case update u => exact renewal_value bound u
  case challenge u c =>
    exact (congrArg (destination 5 0) (fetch_value bound u c)).trans
      (destination_ask (M := M+1) true (Ledger.fetch s u c))
  case compromise => rfl
  case reveal u c =>
    exact (congrArg (destination 6 0) (fetch_value bound u c)).trans
      (destination_ask (M := M+1) false (Ledger.fetch s u c))
  case deliver u c x =>
    exact (congrArg (destination 3 x.val) (delivery_value bound u c x)).trans
      (destination_receive x (Ledger.delivery s u c x))

@[fun_prop] theorem used_time {w : A → Word}
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun z ↦ used (w z)) enc encBits := by
  unfold used
  fun_prop

@[fun_prop] theorem journal_time {w : A → Word}
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun z ↦ journal (w z)) enc encBits := by
  unfold journal
  fun_prop

@[fun_prop] theorem lookup_time {w : A → Word} {u : A → Nat} {c : A → Word}
    (hw : ComputableInPolyTime w enc encBits)
    (hu : ComputableInPolyTime u enc encUnary)
    (hc : ComputableInPolyTime c enc encBits) :
    ComputableInPolyTime (fun z ↦ lookup (w z) (u z) (c z)) enc encBits := by
  unfold lookup
  fun_prop

@[fun_prop] theorem fetch_time {w : A → Word} {l : A → Word} {u : A → Nat} {c : A → Word}
    (hw : ComputableInPolyTime w enc encBits)
    (hl : ComputableInPolyTime l enc encBits)
    (hu : ComputableInPolyTime u enc encUnary)
    (hc : ComputableInPolyTime c enc encBits) :
    ComputableInPolyTime (fun z ↦ fetch (w z) (l z) (u z) (c z)) enc encBits := by
  unfold fetch
  fun_prop

@[fun_prop] theorem delivery_time {q : A → Nat} {w : A → Word} {u : A → Nat} {c : A → Word} {x : A → Nat}
    (hq : ComputableInPolyTime q enc encUnary)
    (hw : ComputableInPolyTime w enc encBits)
    (hu : ComputableInPolyTime u enc encUnary)
    (hc : ComputableInPolyTime c enc encBits)
    (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun z ↦ delivery (q z) (w z) (u z) (c z) (x z)) enc encBits := by
  unfold delivery
  fun_prop

@[fun_prop] theorem post_time {w : A → Word}
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun z ↦ post (w z)) enc encBits := by
  unfold post
  fun_prop

@[fun_prop] theorem destination_time {t : A → Nat} {x : A → Nat} {idx : A → Word}
    (ht : ComputableInPolyTime t enc encUnary)
    (hx : ComputableInPolyTime x enc encUnary)
    (hidx : ComputableInPolyTime idx enc encBits) :
    ComputableInPolyTime (fun z ↦ destination (t z) (x z) (idx z)) enc encBits := by
  unfold destination
  fun_prop

@[fun_prop] theorem create_time {w : A → Word} {u : A → Nat} {xs : A → Word}
    (hw : ComputableInPolyTime w enc encBits)
    (hu : ComputableInPolyTime u enc encUnary)
    (hxs : ComputableInPolyTime xs enc encBits) :
    ComputableInPolyTime (fun z ↦ create (w z) (u z) (xs z)) enc encBits := by
  unfold create
  fun_prop

@[fun_prop] theorem grant_time {q : A → Nat} {w : A → Word} {u : A → Nat} {x : A → Nat}
    (hq : ComputableInPolyTime q enc encUnary)
    (hw : ComputableInPolyTime w enc encBits)
    (hu : ComputableInPolyTime u enc encUnary)
    (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun z ↦ grant (q z) (w z) (u z) (x z)) enc encBits := by
  unfold grant
  fun_prop

@[fun_prop] theorem revoke_time {q : A → Nat} {w : A → Word} {u : A → Nat} {x : A → Nat}
    (hq : ComputableInPolyTime q enc encUnary)
    (hw : ComputableInPolyTime w enc encBits)
    (hu : ComputableInPolyTime u enc encUnary)
    (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun z ↦ revoke (q z) (w z) (u z) (x z)) enc encBits := by
  unfold revoke
  fun_prop

@[fun_prop] theorem renewal_time {q : A → Nat} {w : A → Word} {u : A → Nat}
    (hq : ComputableInPolyTime q enc encUnary)
    (hw : ComputableInPolyTime w enc encBits)
    (hu : ComputableInPolyTime u enc encUnary) :
    ComputableInPolyTime (fun z ↦ renewal (q z) (w z) (u z)) enc encBits := by
  unfold renewal
  fun_prop

@[fun_prop] theorem param_time {r : A → Word}
    (hr : ComputableInPolyTime r enc encBits) :
    ComputableInPolyTime (fun z ↦ param (r z)) enc encBits := by
  unfold param
  fun_prop

@[fun_prop] theorem recipient_time {r : A → Word}
    (hr : ComputableInPolyTime r enc encBits) :
    ComputableInPolyTime (fun z ↦ recipient (r z)) enc encUnary := by
  unfold recipient
  fun_prop

@[fun_prop] theorem plan_time {q : A → Nat} {s : A → Word} {r : A → Word}
    (hq : ComputableInPolyTime q enc encUnary)
    (hs : ComputableInPolyTime s enc encBits)
    (hr : ComputableInPolyTime r enc encBits) :
    ComputableInPolyTime (fun z ↦ plan (q z) (s z) (r z)) enc encBits := by
  unfold plan
  fun_prop

end Proofs.BeeKEM.Variants.C1.D1Logic
