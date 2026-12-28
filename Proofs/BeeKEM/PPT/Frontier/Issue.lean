module

public import Proofs.BeeKEM.PPT.Frontier.Materialize

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {M Q : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

open TreeStack (bits_list)
open Select.Meter (input publicInputs)

variable {h : Nat}

def rowSlot (Q op : Nat) : Nat := if op-1 < Q+1 then op-1 else 0

theorem rowSlot_value (Q op : Nat) : rowSlot Q op = (Repeated.slot Q op).val := by
  unfold rowSlot Repeated.slot
  split <;> rfl

def initPool (M : Nat) (cache : Word) := tab (M+1) fun u ↦ get (left cache) u

def buildUpdate (M Q h : Nat) (R : MaskCode) (cache : Word) (op u : Nat) (t : Word) : Word :=
  let s := rowSlot Q op
  let msg := makePatch M Q h R s (left cache) (get (right cache) s) (treeSiblings h u t)
  clipPatch Q h op (treeDepth t) msg

def checkLayer (M Q h : Nat) (R : MaskCode) (s : Nat) (table layer : Word) :=
  (list (right (right layer))).all fun b ↦ eligibleKey M Q h R s table (left b)

def checkUpdate (M Q h : Nat) (R : MaskCode) (cache : Word) (op : Nat) (path : Word) :=
  (list (right path)).all (checkLayer M Q h R (rowSlot Q op) (left cache))

section
variable (W : Wire P) (z : Nat) (R : Mask M Q) (hh : 0 < h) (fill : (P z).SK)
    (bk : Select.Book (P z)) (C : Wide.Meter.Cache (P z) M Q h)

theorem initPool_get (u : User M) :
    get (left (cacheCode W z C)) u.val = W.pk z (C.book (Wide.init u)) := by
  rw [cacheCode, left_pair, publicCode, ← init_id h Q u, get_arr,
    Wide.allKeys, Equiv.symm_apply_apply]

theorem initPool_value :
    initPool M (cacheCode W z C) = publicCode W z (input R fill bk C hh).initial :=
  tab_eq fun u ↦ initPool_get W z C u

theorem buildUpdate_value (op : Nat) (u : User M) (t : Tree (User M) (P z)) :
    buildUpdate M Q h (maskBits R) (cacheCode W z C) op u.val (treeCode W z t) =
      patchCode W z ((input R fill bk C hh).patch u op t) := by
  simp only [buildUpdate, rowSlot_value, cacheCode, left_pair, right_pair, get_arr,
    treeSiblings_value, treeDepth_value, makePatch_value W z R hh, clipPatch_value]
  rfl

theorem checkLayer_value (s : Wide.Slot Q) (T : Wide.Table (P z) M Q h) (v : Version (P z)) :
    checkLayer M Q h (maskBits R) s.val (publicCode W z (Wide.allKeys T)) (versionCode W z v) =
      (v.boxes.map Prod.fst).all (Select.eligible R s T) := by
  simp only [checkLayer, versionCode, right_pair, bits_list, List.all_map, Function.comp_def,
    left_pair, eligibleKey_value]

theorem checkUpdate_value (op : Nat) (path : Patch (P z)) :
    checkUpdate M Q h (maskBits R) (cacheCode W z C) op (patchCode W z path) =
      Gate.inspect (Select.check R C.book) op path := by
  simp only [checkUpdate, patchCode, cacheCode, left_pair, right_pair, bits_list,
    List.all_map, Function.comp_def, rowSlot_value]
  rw [Bool.eq_iff_iff, Gate.inspect_iff]
  simp only [List.all_eq_true, checkLayer_value, Gate.Pass, Select.check]
end

def submit (M Q : Nat) (g used : Word) (u : Nat) (msg : Word) (ok : Bool) : Word :=
  let next := publishMsg M Q g u msg
  let e := readEntry next (eventId g)
  let response := labelWord 3 (pair (unaryWord (userCount g u + 1)) e)
  outcome (pair (present next) used) (eventId g) (seenIds next) (proceed ok response)

theorem submit_value (S : Setup P bits) (W : Wire P) (z Q : Nat)
    (g : Public.Group (User M) (P z)) (lt : g.rank < Q+2) (used : Finset (User M × Nat))
    (u : User M) (msg : Message (User M) (P z)) (ok : Bool) :
    let a := g.issue u msg
    submit M Q (groupCode W z Q g) (usedCode Q used) u.val (msgCode W z msg) ok =
      resultCode S W z Q ⟨(a.state,used), if ok then some (.inl a.reply) else none,
        a.op,a.seen,false⟩ := by
  simp only [submit, publishMsg_value W z Q g u msg lt, eventId_value,
    userCount_value W z Q g u lt.le, seenIds_value, readEntry_value W z Q _ lt]
  cases ok <;> rfl

@[fun_prop] theorem rowSlot_time {q op : A → Nat}
    (hq : ComputableInPolyTime q enc encUnary) (hop : ComputableInPolyTime op enc encUnary) :
    ComputableInPolyTime (fun x ↦ rowSlot (q x) (op x)) enc encUnary := by
  have j := unary_sub' hop (.const 1)
  exact (unary_lt' j (unary_add' hq (.const 1))).ite_decide j (.const 0)

@[fun_prop] theorem initPool_time {m : A → Nat} {cache : A → Word}
    (hm : ComputableInPolyTime m enc encUnary) (hcache : ComputableInPolyTime cache enc encBits) :
    ComputableInPolyTime (fun x ↦ initPool (m x) (cache x)) enc encBits := by
  unfold initPool
  apply tab_time (unary_add' hm (.const 1))
  exact get_time ((left_time hcache).comp (ComputableInPolyTime.fst enc encUnary))
    (ComputableInPolyTime.snd enc encUnary)

@[fun_prop] theorem buildUpdate_time {m q h op u : A → Nat} {a : A → MaskCode}
    {cache t : A → Word}
    (hm : ComputableInPolyTime m enc encUnary) (hq : ComputableInPolyTime q enc encUnary)
    (hh : ComputableInPolyTime h enc encUnary) (ha : ComputableInPolyTime a enc maskEncoding)
    (hcache : ComputableInPolyTime cache enc encBits) (hop : ComputableInPolyTime op enc encUnary)
    (hu : ComputableInPolyTime u enc encUnary) (ht : ComputableInPolyTime t enc encBits) :
    ComputableInPolyTime (fun x ↦ buildUpdate (m x) (q x) (h x) (a x) (cache x) (op x) (u x) (t x)
     ) enc encBits := by
  have s := rowSlot_time hq hop
  have path := makePatch_time hm hq hh ha s (left_time hcache) (get_time (right_time hcache) s)
    (treeSiblings_time hh hu ht)
  exact clipPatch_time hq hh hop (treeDepth_time ht) path

@[fun_prop] theorem checkLayer_time {m q h s : A → Nat} {a : A → MaskCode}
    {table layer : A → Word}
    (hm : ComputableInPolyTime m enc encUnary) (hq : ComputableInPolyTime q enc encUnary)
    (hh : ComputableInPolyTime h enc encUnary) (ha : ComputableInPolyTime a enc maskEncoding)
    (hs : ComputableInPolyTime s enc encUnary) (htable : ComputableInPolyTime table enc encBits)
    (hlayer : ComputableInPolyTime layer enc encBits) :
    ComputableInPolyTime (fun x ↦ checkLayer (m x) (q x) (h x) (a x) (s x) (table x) (layer x)
     ) enc encBool := by
  have p := ComputableInPolyTime.fst enc encBits
  have b := ComputableInPolyTime.snd enc encBits
  have check := eligibleKey_time (hm.comp p) (hq.comp p) (hh.comp p) (ha.comp p) (hs.comp p)
    (htable.comp p) (left_time b)
  exact allWith check id' ((Decoder.list Decoder.bits).computableInPolyTime.comp
    (right_time (right_time hlayer)))

@[fun_prop] theorem checkUpdate_time {m q h op : A → Nat} {a : A → MaskCode}
    {cache path : A → Word}
    (hm : ComputableInPolyTime m enc encUnary) (hq : ComputableInPolyTime q enc encUnary)
    (hh : ComputableInPolyTime h enc encUnary) (ha : ComputableInPolyTime a enc maskEncoding)
    (hcache : ComputableInPolyTime cache enc encBits) (hop : ComputableInPolyTime op enc encUnary)
    (hpath : ComputableInPolyTime path enc encBits) :
    ComputableInPolyTime (fun x ↦ checkUpdate (m x) (q x) (h x) (a x) (cache x) (op x) (path x)
     ) enc encBool := by
  have p := ComputableInPolyTime.fst enc encBits
  have check := checkLayer_time (hm.comp p) (hq.comp p) (hh.comp p) (ha.comp p)
    ((rowSlot_time hq hop).comp p) ((left_time hcache).comp p) (ComputableInPolyTime.snd enc encBits)
  exact allWith check id' ((Decoder.list Decoder.bits).computableInPolyTime.comp (right_time hpath))

@[fun_prop] theorem submit_time {m q u : A → Nat} {g used msg : A → Word} {ok : A → Bool}
    (hm : ComputableInPolyTime m enc encUnary) (hq : ComputableInPolyTime q enc encUnary)
    (hg : ComputableInPolyTime g enc encBits) (hused : ComputableInPolyTime used enc encBits)
    (hu : ComputableInPolyTime u enc encUnary) (hmsg : ComputableInPolyTime msg enc encBits)
    (hok : ComputableInPolyTime ok enc encBool) :
    ComputableInPolyTime (fun x ↦ submit (m x) (q x) (g x) (used x) (u x) (msg x) (ok x)
     ) enc encBits := by
  unfold submit
  fun_prop

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
