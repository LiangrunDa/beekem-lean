module

public import Proofs.BeeKEMVariants.D1.Protocol.LogicStep
public import Mathlib.Data.List.GetD

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.D1Logic

open Security Security.Live Security.Live.Wide
open Security.PPT (Word)
open Security.PPT.Frontier Security.PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime

variable {A : Type} {enc : A ↪ Word} {M Q i j : Nat}
    {g : History (Fin M)} {o : Option (Fin M)} {v : View} {x a : Fin M}

def personal (w v : Word) (x : Nat) : List Nat :=
  (viewRead v).filter fun j ↦ rotate (msg w j) && decide (uid (msg w j) = x)

def held (w : Word) (x k : Nat) : List Nat :=
  (personal w (box w x) x).reverse.take k

def latestId (w v : Word) (x : Nat) : Word :=
  let ids := personal w v x
  if 0 < ids.length then present (unaryWord (ids.getD (ids.length - 1) 0))
  else absent

def address (q : Nat) (w v : Word) (x : Nat) : Word :=
  if active q w v x then latestId w v x else absent

def roster (q : Nat) (w v : Word) : Word :=
  encList encUnary ((viewRead v).filter fun i ↦
    let t := address q w v (uid (msg w i))
    hasEvent t && decide (foundId t = i))

def after (m q : Nat) (w e : Word) : Word :=
  let updated := publishMsg m q w (uid e) e
  roster q updated (slice q updated (eventId w))

theorem personal_value (o : Option (Fin M)) (g : History (Fin M)) (x : Fin M) (h : Small Q v) :
    personal (code Q o g) (viewCode v) x.val = (rows g.event v x).sort := by
  rw [personal, viewRead_value]
  apply filter_sorted_view
  intro j
  rw [rows, Finset.mem_filter]
  exact and_congr_right fun hj ↦ by rw [msg_code o g (h _ hj), row_ev]

theorem held_value (o : Option (Fin M)) (x : Fin M) (k : Nat) (bound : g.rank ≤ Q+2) :
    held (code Q o g) x.val k = D1Recovery.ids g x k := by
  rw [held, box_code, personal_value o g x (Small.box x bound), ← sent_order, List.reverse_reverse]
  rfl

theorem held_origin {s : Ledger.State (Fin M)} {r : Request (Fin M)} {k : Nat}
    (bound : s.hist.rank ≤ Q+2) (hit : Ledger.plan s r = .expose x)
    (keep : j ∈ held (code Q s.owner s.hist) x.val k) :
    Query.compromise x (s.hist.inbox x) ∈ (Ledger.step s r).log ∧ j ∈ s.hist.seen ∧
      (s.hist.event j).row = some x ∧ ∀ sk : Nat → Word,
      (j, sk j) ∈ D1Recovery.store s.hist x k sk := by
  rw [held_value _ _ _ bound] at keep
  obtain ⟨log, _, seen, origin, value⟩ := Ledger.snapshot_origin hit keep
  exact ⟨log, seen, origin, value⟩

theorem latestId_value (o : Option (Fin M)) (g : History (Fin M)) (x : Fin M) (h : Small Q v) :
    latestId (code Q o g) (viewCode v) x.val = maybeCode unaryWord (latest g.event v x) := by
  simp only [latestId, personal_value _ _ _ h, latest]
  split
  · rename_i pos
    have nonempty : (rows g.event v x).Nonempty := by
      simpa only [Finset.length_sort, Finset.card_pos] using pos
    have idx := Nat.sub_lt pos Nat.zero_lt_one
    rw [dite_eq_left nonempty, List.getD_eq_getElem _ _ idx, Finset.sorted_last_eq_max']
    rfl
  · rename_i miss
    have empty : ¬ (rows g.event v x).Nonempty := by
      simpa only [Finset.length_sort, Finset.card_pos] using miss
    rw [dite_eq_right empty]
    rfl

theorem address_value (o : Option (Fin M)) (g : History (Fin M)) (x : Fin M) (h : Small Q v) :
    address Q (code Q o g) (viewCode v) x.val = maybeCode unaryWord (Roster.address g v x) := by
  rw [address, active_value o g x h, latestId_value o g x h, Roster.address]
  split <;> rfl

theorem roster_value (o : Option (Fin M)) (g : History (Fin M)) (h : Small Q v) :
    roster Q (code Q o g) (viewCode v) = viewCode (Roster.roster g v) := by
  rw [roster, viewRead_value]
  conv_rhs => unfold viewCode
  apply congrArg (encList encUnary)
  apply filter_sorted_view
  intro i
  rw [Roster.roster, Finset.mem_filter]
  apply and_congr_right
  intro hi
  simp only [msg_code o g (h _ hi), uid_ev, address_value o g _ h, hasEvent_value, foundId_value]
  cases Roster.address g v (g.event i).author <;> simp

theorem after_value {g : History (User M)} (o : Option (User M)) (a : Event (User M))
    (lt : g.rank < Q+2) :
    after M Q (code Q o g) (ev a) = viewCode (Roster.after g a) := by
  simp only [after, uid_ev, node_publish o a lt, rank_code, slice_code _ _ lt,
    roster_value _ _ (Small.slice (g.publish a).dag lt)]
  rfl

@[fun_prop] theorem personal_time {w : A → Word} {v : A → Word} {x : A → Nat}
    (hw : ComputableInPolyTime w enc encBits)
    (hv : ComputableInPolyTime v enc encBits)
    (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun z ↦ personal (w z) (v z) (x z)) enc (encList encUnary) := by
  have p := ComputableInPolyTime.fst enc encUnary
  have i := ComputableInPolyTime.snd enc encUnary
  have e := msg_time (hw.comp p) i
  exact filterWith (bool_and' (rotate_time e) ((uid_time e).decide_eq' (hx.comp p)))
    id' (viewRead_time hv)

@[fun_prop] theorem held_time {w : A → Word} {x : A → Nat} {k : A → Nat}
    (hw : ComputableInPolyTime w enc encBits)
    (hx : ComputableInPolyTime x enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun z ↦ held (w z) (x z) (k z)) enc (encList encUnary) := by
  exact listTakeWithInput ((listReverse encUnary).comp (personal_time hw (box_time hw hx) hx)) hk

@[fun_prop] theorem latestId_time {w : A → Word} {v : A → Word} {x : A → Nat}
    (hw : ComputableInPolyTime w enc encBits)
    (hv : ComputableInPolyTime v enc encBits)
    (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun z ↦ latestId (w z) (v z) (x z)) enc encBits := by
  have rows := personal_time hw hv hx
  have count := length_list' rows
  have index := unary_sub' count (.const 1)
  exact (unary_lt' (.const 0) count).ite_decide
    (present_time (unaryWord_time (listGetDWithInput rows index 0))) (.const absent)

@[fun_prop] theorem address_time {q : A → Nat} {w : A → Word} {v : A → Word} {x : A → Nat}
    (hq : ComputableInPolyTime q enc encUnary)
    (hw : ComputableInPolyTime w enc encBits)
    (hv : ComputableInPolyTime v enc encBits)
    (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun z ↦ address (q z) (w z) (v z) (x z)) enc encBits := by
  unfold address
  fun_prop

@[fun_prop] theorem roster_time {q : A → Nat} {w : A → Word} {v : A → Word}
    (hq : ComputableInPolyTime q enc encUnary)
    (hw : ComputableInPolyTime w enc encBits)
    (hv : ComputableInPolyTime v enc encBits) :
    ComputableInPolyTime (fun z ↦ roster (q z) (w z) (v z)) enc encBits := by
  have p := ComputableInPolyTime.fst enc encUnary
  have i := ComputableInPolyTime.snd enc encUnary
  have a := uid_time (msg_time (hw.comp p) i)
  have t := address_time (hq.comp p) (hw.comp p) (hv.comp p) a
  have hit := bool_and' (hasEvent_time t) ((foundId_time t).decide_eq' i)
  exact (filterWith hit id' (viewRead_time hv)).of_enc_eq fun _ ↦ rfl

@[fun_prop] theorem after_time {m : A → Nat} {q : A → Nat} {w : A → Word} {e : A → Word}
    (hm : ComputableInPolyTime m enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary)
    (hw : ComputableInPolyTime w enc encBits)
    (he : ComputableInPolyTime e enc encBits) :
    ComputableInPolyTime (fun z ↦ after (m z) (q z) (w z) (e z)) enc encBits := by
  unfold after
  fun_prop

end Proofs.BeeKEM.Variants.C1.D1Logic
