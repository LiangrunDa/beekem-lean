module

public import Proofs.BeeKEMVariants.D1.Protocol.LogicActive

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.D1Logic

open Security Security.Live Security.Live.Wide
open Security.PPT (Word)
open Security.PPT.Frontier Security.PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime

variable {A : Type} {enc : A ↪ Word} {M Q i j : Nat}
    {g : History (Fin M)} {o : Option (Fin M)} {v : View} {x a : Fin M}

def fresh (w v : Word) (x i : Nat) : Bool :=
  (viewRead v).all fun j ↦
    let e := msg w j
    Inspect.implies (action e 1 x || action e 3 x || action e 3 (uid (msg w i)))
      (inView (past w i) j)

def live (q : Nat) (w v : Word) (x i : Nat) : Bool :=
  let e := msg w i
  let a := uid e
  inView v i && action e 0 x && decide (a ≠ x) &&
    active q w (past w i) a && !active q w (past w i) x &&
    active q w v a && !active q w v x && fresh w v x i

def pending (q : Nat) (w v : Word) (x : Nat) : Bool :=
  (viewRead v).any (live q w v x)

def revocable (q : Nat) (w v : Word) (a x : Nat) : Bool :=
  (viewRead v).any fun i ↦ live q w v x i && decide (uid (msg w i) = a)

def paid (q : Nat) (w v : Word) (x i : Nat) : Bool :=
  (viewRead (past w i)).all fun j ↦ Inspect.implies (active q w (slice q w j) x) (inView v j)

def ready (q : Nat) (w : Word) (i x : Nat) : Bool :=
  let s := box w x
  let t := combineSeen q s i (edges w)
  (inView (seenIds w) i && !inView s i) &&
    ((active q w t x && viewSubset (past w i) s) ||
      (paid q w s x i && (live q w t x i ||
        (action (msg w i) 3 x && pending q w s x && !active q w t x))))

def canGrant (q : Nat) (w v : Word) (a x : Nat) : Bool :=
  active q w v a && !active q w v x && decide (a ≠ x)

def canRemove (q : Nat) (w v : Word) (a x : Nat) : Bool :=
  active q w v a && (active q w v x || revocable q w v a x) && decide (a ≠ x)

section Values
variable (o : Option (Fin M)) (g : History (Fin M)) (x : Fin M)

theorem fresh_value (h : Small Q v) (hi : i < Q+2) :
    fresh (code Q o g) (viewCode v) x.val i = Policy.fresh g.dag g.event v x i := by
  rw [Bool.eq_iff_iff, fresh, viewRead_value, List.all_eq_true, Policy.fresh, decide_eq_true_eq]
  simp only [Finset.mem_sort]
  refine forall_congr' fun j ↦ forall_congr' fun hj ↦ ?_
  rw [Inspect.implies_iff, msg_code o g (h j hj), msg_code o g hi, join_ev, remove_ev,
    uid_ev, remove_ev, past_code o g hi, inView_iff, Bool.or_eq_true, Bool.or_eq_true, or_assoc]

theorem live_value (h : Small Q v) (hi : i < Q+2) :
    live Q (code Q o g) (viewCode v) x.val i = Policy.live g.dag g.event v x i := by
  simp only [live, Policy.live, msg_code o g hi, uid_ev, invite_ev, inView_value,
    past_code o g hi, active_value o g _ (Small.past g.dag hi), active_value o g _ h,
    fresh_value o g x h hi, ne_eq, Fin.val_inj]

theorem pending_value (h : Small Q v) :
    pending Q (code Q o g) (viewCode v) x.val = Policy.pending g.dag g.event v x := by
  rw [Bool.eq_iff_iff, pending, viewRead_value, List.any_eq_true, Policy.pending, decide_eq_true_eq]
  simp only [Finset.mem_sort]
  exact exists_congr fun i ↦ and_congr_right fun hi ↦ by rw [live_value o g x h (h i hi)]

theorem revocable_value (a : Fin M) (h : Small Q v) :
    revocable Q (code Q o g) (viewCode v) a.val x.val =
      Policy.revocable g.dag g.event v a x := by
  rw [Bool.eq_iff_iff, revocable, viewRead_value, List.any_eq_true,
    Policy.revocable, decide_eq_true_eq]
  simp only [Finset.mem_sort, Bool.and_eq_true, decide_eq_true_eq]
  exact exists_congr fun i ↦ and_congr_right fun hi ↦ by
    rw [live_value o g x h (h i hi), msg_code o g (h i hi), uid_ev, Fin.val_inj]

theorem paid_value (v : View) (hi : i < Q+2) :
    paid Q (code Q o g) (viewCode v) x.val i = Policy.paid g.dag g.event v x i := by
  rw [Bool.eq_iff_iff, paid, past_code o g hi, viewRead_value, List.all_eq_true, Policy.paid,
    decide_eq_true_eq]
  simp only [Finset.mem_sort]
  refine forall_congr' fun j ↦ forall_congr' fun hj ↦ ?_
  have hj' := (g.dag.ranked hj).trans hi
  rw [Inspect.implies_iff, slice_code o g hj', active_value o g x (Small.slice g.dag hj'),
    inView_iff]

theorem ready_value (bound : g.rank ≤ Q+2) (hi : i < Q+2) :
    ready Q (code Q o g) i x.val = Policy.ready g.dag g.event g.seen g.inbox i x := by
  have hs := Small.box x bound
  have ht : Small Q (g.inbox x ∪ g.dag.atEvent i) :=
    fun j hj ↦ (Finset.mem_union.mp hj).elim (hs j) (Small.slice g.dag hi j)
  simp only [ready, Policy.ready, box_code, edges_code, combineSeen_value g.dag hi hs,
    seen_code, inView_value, active_value o g x ht, past_code o g hi, viewSubset_value,
    paid_value o g x _ hi, live_value o g x ht hi, msg_code o g hi, remove_ev,
    pending_value o g x hs]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]

theorem canGrant_value (a : Fin M) (h : Small Q v) :
    canGrant Q (code Q o g) (viewCode v) a.val x.val = Policy.canGrant g.dag g.event v a x := by
  simp only [canGrant, Policy.canGrant, active_value o g _ h, ne_eq, Fin.val_inj]

theorem canRemove_value (a : Fin M) (h : Small Q v) :
    canRemove Q (code Q o g) (viewCode v) a.val x.val = Policy.canRemove g.dag g.event v a x := by
  simp only [canRemove, Policy.canRemove, active_value o g _ h, revocable_value o g x a h,
    ne_eq, Fin.val_inj]

end Values

@[fun_prop] theorem fresh_time {w : A → Word} {v : A → Word} {x : A → Nat} {i : A → Nat}
    (hw : ComputableInPolyTime w enc encBits)
    (hv : ComputableInPolyTime v enc encBits)
    (hx : ComputableInPolyTime x enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun z ↦ fresh (w z) (v z) (x z) (i z)) enc encBool := by
  have p := ComputableInPolyTime.fst enc encUnary
  have j := ComputableInPolyTime.snd enc encUnary
  have e := msg_time (hw.comp p) j
  have author := uid_time (msg_time (hw.comp p) (hi.comp p))
  have check := bool_or' (bool_or' (action_time e (.const 1) (hx.comp p))
    (action_time e (.const 3) (hx.comp p))) (action_time e (.const 3) author)
  exact allWith (Inspect.implies_time check (inView_time ((past_time hw hi).comp p) j))
    id' (viewRead_time hv)

@[fun_prop] theorem live_time {q : A → Nat} {w : A → Word} {v : A → Word} {x : A → Nat} {i : A → Nat}
    (hq : ComputableInPolyTime q enc encUnary)
    (hw : ComputableInPolyTime w enc encBits)
    (hv : ComputableInPolyTime v enc encBits)
    (hx : ComputableInPolyTime x enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun z ↦ live (q z) (w z) (v z) (x z) (i z)) enc encBool := by
  unfold live
  fun_prop

@[fun_prop] theorem pending_time {q : A → Nat} {w : A → Word} {v : A → Word} {x : A → Nat}
    (hq : ComputableInPolyTime q enc encUnary)
    (hw : ComputableInPolyTime w enc encBits)
    (hv : ComputableInPolyTime v enc encBits)
    (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun z ↦ pending (q z) (w z) (v z) (x z)) enc encBool := by
  have p := ComputableInPolyTime.fst enc encUnary
  have i := ComputableInPolyTime.snd enc encUnary
  exact anyWith (live_time (hq.comp p) (hw.comp p) (hv.comp p) (hx.comp p) i)
    id' (viewRead_time hv)

@[fun_prop] theorem revocable_time {q : A → Nat} {w : A → Word} {v : A → Word} {a : A → Nat} {x : A → Nat}
    (hq : ComputableInPolyTime q enc encUnary)
    (hw : ComputableInPolyTime w enc encBits)
    (hv : ComputableInPolyTime v enc encBits)
    (ha : ComputableInPolyTime a enc encUnary)
    (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun z ↦ revocable (q z) (w z) (v z) (a z) (x z)) enc encBool := by
  have p := ComputableInPolyTime.fst enc encUnary
  have i := ComputableInPolyTime.snd enc encUnary
  have candidate := live_time (hq.comp p) (hw.comp p) (hv.comp p) (hx.comp p) i
  have same := (uid_time (msg_time (hw.comp p) i)).decide_eq' (ha.comp p)
  exact anyWith (bool_and' candidate same) id' (viewRead_time hv)

@[fun_prop] theorem paid_time {q : A → Nat} {w : A → Word} {v : A → Word} {x : A → Nat} {i : A → Nat}
    (hq : ComputableInPolyTime q enc encUnary)
    (hw : ComputableInPolyTime w enc encBits)
    (hv : ComputableInPolyTime v enc encBits)
    (hx : ComputableInPolyTime x enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun z ↦ paid (q z) (w z) (v z) (x z) (i z)) enc encBool := by
  have p := ComputableInPolyTime.fst enc encUnary
  have j := ComputableInPolyTime.snd enc encUnary
  have localView := slice_time (hq.comp p) (hw.comp p) j
  have check := active_time (hq.comp p) (hw.comp p) localView (hx.comp p)
  exact allWith (Inspect.implies_time check (inView_time (hv.comp p) j))
    id' (viewRead_time (past_time hw hi))

@[fun_prop] theorem ready_time {q : A → Nat} {w : A → Word} {i : A → Nat} {x : A → Nat}
    (hq : ComputableInPolyTime q enc encUnary)
    (hw : ComputableInPolyTime w enc encBits)
    (hi : ComputableInPolyTime i enc encUnary)
    (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun z ↦ ready (q z) (w z) (i z) (x z)) enc encBool := by
  unfold ready
  fun_prop

@[fun_prop] theorem canGrant_time {q : A → Nat} {w : A → Word} {v : A → Word} {a : A → Nat} {x : A → Nat}
    (hq : ComputableInPolyTime q enc encUnary)
    (hw : ComputableInPolyTime w enc encBits)
    (hv : ComputableInPolyTime v enc encBits)
    (ha : ComputableInPolyTime a enc encUnary)
    (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun z ↦ canGrant (q z) (w z) (v z) (a z) (x z)) enc encBool := by
  unfold canGrant
  fun_prop

@[fun_prop] theorem canRemove_time {q : A → Nat} {w : A → Word} {v : A → Word} {a : A → Nat} {x : A → Nat}
    (hq : ComputableInPolyTime q enc encUnary)
    (hw : ComputableInPolyTime w enc encBits)
    (hv : ComputableInPolyTime v enc encBits)
    (ha : ComputableInPolyTime a enc encUnary)
    (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun z ↦ canRemove (q z) (w z) (v z) (a z) (x z)) enc encBool := by
  unfold canRemove
  fun_prop

end Proofs.BeeKEM.Variants.C1.D1Logic
