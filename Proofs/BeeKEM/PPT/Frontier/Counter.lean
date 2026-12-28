module

public import Proofs.BeeKEM.PPT.Frontier.Publish
import Mathlib.Data.List.GetD

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {M Q : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

def sentIds (g : Word) (u : Nat) : List Nat :=
  (viewRead (seenIds g)).filter fun i ↦ decide ((get (authors g) i).length = u)

def initialCount (g : Word) (u : Nat) := if u = founder g then 1 else 0

def userCount (g : Word) (u : Nat) := initialCount g u + (sentIds g u).length

def eventAt (xs : List Nat) (base : Nat) (ctr : Word) : Word :=
  let c := Decoder.nat.decode ctr
  let n := base + xs.length
  if base < c ∧ c ≤ n then present (unaryWord (xs.getD (min n c - base - 1) 0))
  else absent

def findEvent (g : Word) (u : Nat) (counter : Word) : Word :=
  eventAt (sentIds g u) (initialCount g u) counter

def hasEvent (v : Word) := decide (left v = [true])
def foundId (v : Word) := (right v).length

theorem hasEvent_value (o : Option Nat) :
    hasEvent (maybeCode unaryWord o) = o.isSome := by
  cases o <;> simp only [hasEvent, maybeCode, present, absent, left_pair] <;> rfl

theorem foundId_value (o : Option Nat) :
    foundId (maybeCode unaryWord o) = o.getD 0 := by
  cases o <;> simp only [foundId, maybeCode, present, absent, right_pair, unaryWord_length] <;> rfl

theorem eventAt_value (xs : List Nat) (base c : Nat) :
    eventAt xs base (encNat c) =
      maybeCode unaryWord (if base < c then xs[c-base-1]? else none) := by
  simp only [eventAt, Decoder.decode_enc]
  by_cases lo : base < c
  · rw [ite_eq_left lo]
    by_cases hi : c ≤ base + xs.length
    · have idx : c - base - 1 < xs.length := by omega
      rw [ite_eq_left (And.intro lo hi), min_eq_right hi, List.getD_eq_getElem _ _ idx,
        List.getElem?_eq_getElem idx]
      rfl
    rw [ite_eq_right (fun h ↦ hi h.2), List.getElem?_eq_none (by omega)]
    rfl
  rw [ite_eq_right lo, ite_eq_right (fun h ↦ lo h.1)]
  rfl

section
variable (W : Wire P) (z Q : Nat) (g : Public.Group (User M) (P z)) (u : User M)

theorem initialCount_value :
    initialCount (groupCode W z Q g) u.val = g.base u := by
  simp only [initialCount, founder_value, Fin.val_inj, Public.Group.base]

theorem sentIds_value (le : g.rank ≤ Q+2) :
    sentIds (groupCode W z Q g) u.val = g.sent u := by
  rw [sentIds, seenIds_value, viewRead_value, Public.Group.sent, sent_order]
  apply filter_sorted_view
  intro i
  simp only [Finset.mem_filter, decide_eq_true_eq]
  exact and_congr_right fun h ↦ by
    rw [authors_user W z Q g (seen_bound Q g le i h), Fin.val_inj]

theorem userCount_value (le : g.rank ≤ Q+2) :
    userCount (groupCode W z Q g) u.val = g.count u := by
  rw [userCount, sentIds_value W z Q g u le, initialCount_value]
  rfl

theorem findEvent_value (le : g.rank ≤ Q+2) (c : Nat) :
    findEvent (groupCode W z Q g) u.val (encNat c) = maybeCode unaryWord (g.index u c) := by
  rw [findEvent, sentIds_value W z Q g u le, initialCount_value, eventAt_value]
  rfl

end

variable {V : Suite} {g : Public.Group (User M) V} {u : User M} {i c : Nat}

theorem event_limits (hit : g.index u c = some i) :
    i ∈ g.seen ∧ g.author i = u ∧ c ≤ g.seen.card + 1 := by
  rw [Public.Group.index] at hit
  split at hit
  · have he := List.mem_of_getElem? hit
    have lt := (List.getElem?_eq_some_iff.mp hit).choose
    rw [Public.Group.sent, List.mem_reverse, Finset.mem_sort, Finset.mem_filter] at he
    rw [Public.Group.sent, List.length_reverse, Finset.length_sort] at lt
    have bound := Finset.card_filter_le g.seen (fun j ↦ g.author j = u)
    refine ⟨he.1, he.2, ?_⟩
    unfold Public.Group.base at lt
    split at lt <;> omega
  contradiction

@[fun_prop] theorem sentIds_time {g : A → Word} {u : A → Nat}
    (hg : ComputableInPolyTime g enc encBits) (hu : ComputableInPolyTime u enc encUnary) :
    ComputableInPolyTime (fun x ↦ sentIds (g x) (u x)) enc (encList encUnary) := by
  have p := ComputableInPolyTime.fst enc encUnary
  have i := ComputableInPolyTime.snd enc encUnary
  have v := length_bits.comp (get_time ((authors_time hg).comp p) i)
  exact filterWith (v.decide_eq' (hu.comp p)) id' (viewRead_time (seenIds_time hg))

@[fun_prop] theorem initialCount_time {g : A → Word} {u : A → Nat}
    (hg : ComputableInPolyTime g enc encBits) (hu : ComputableInPolyTime u enc encUnary) :
    ComputableInPolyTime (fun x ↦ initialCount (g x) (u x)) enc encUnary := (hu.decide_eq' (founder_time hg)).ite_decide (.const 1) (.const 0)

@[fun_prop] theorem userCount_time {g : A → Word} {u : A → Nat}
    (hg : ComputableInPolyTime g enc encBits) (hu : ComputableInPolyTime u enc encUnary) :
    ComputableInPolyTime (fun x ↦ userCount (g x) (u x)) enc encUnary := unary_add' (initialCount_time hg hu) (length_list' (sentIds_time hg hu))

@[fun_prop] theorem eventAt_time {xs : A → List Nat} {base : A → Nat} {ctr : A → Word}
    (hxs : ComputableInPolyTime xs enc (encList encUnary))
    (hbase : ComputableInPolyTime base enc encUnary) (hctr : ComputableInPolyTime ctr enc encBits) :
    ComputableInPolyTime (fun x ↦ eventAt (xs x) (base x) (ctr x)) enc encBits := by
  have c := Decoder.nat.computableInPolyTime.comp hctr
  have n := unary_add' hbase (length_list' hxs)
  have valid := decide_and (binary_lt' (unary_to_binary.comp hbase) c)
    (binary_le' c (unary_to_binary.comp n))
  have idx := unary_sub' (unary_sub' (binary_min_unary' n c) hbase) (.const 1)
  exact valid.ite_decide (present_time
    (unaryWord_time (listGetDWithInput hxs idx 0))) (.const absent)

@[fun_prop] theorem findEvent_time {g ctr : A → Word} {u : A → Nat}
    (hg : ComputableInPolyTime g enc encBits) (hu : ComputableInPolyTime u enc encUnary)
    (hctr : ComputableInPolyTime ctr enc encBits) :
    ComputableInPolyTime (fun x ↦ findEvent (g x) (u x) (ctr x)) enc encBits := by
  unfold findEvent
  fun_prop

@[fun_prop] theorem hasEvent_time {v : A → Word}
    (hv : ComputableInPolyTime v enc encBits) :
    ComputableInPolyTime (fun x ↦ hasEvent (v x)) enc encBool := (left_time hv).decide_eq' (.const [true])

@[fun_prop] theorem foundId_time {v : A → Word}
    (hv : ComputableInPolyTime v enc encBits) :
    ComputableInPolyTime (fun x ↦ foundId (v x)) enc encUnary := length_bits.comp (right_time hv)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
