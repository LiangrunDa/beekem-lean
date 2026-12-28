module

public import Proofs.BeeKEM.PPT.Frontier.History
public import Proofs.BeeKEM.PPT.Frontier.InspectCut
public import Proofs.BeeKEM.PPT.Frontier.PlayerMode
import Mathlib.Data.List.GetD

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {M Q : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

def unaryWord (x : Nat) := encUnary x

@[fun_prop] theorem unaryWord_time {x : A → Nat} (h : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun i ↦ unaryWord (x i)) enc encBits :=
  h.of_enc_eq fun _ ↦ rfl

theorem unaryWord_length (x : Nat) : (unaryWord x).length = x := by
  rw [unaryWord, encUnary_apply, List.length_replicate]

def ledger (creator : Nat) (pk : Word) (rank : Nat) (seen dg authors msgs inbox : Word) : Word :=
  pair (pair (pair (unaryWord creator) pk) (pair (unaryWord rank) seen))
    (pair (pair dg authors) (pair msgs inbox))

def founder (g : Word) := (left (left (left g))).length
def originKey (g : Word) := right (left (left g))
def eventId (g : Word) := (left (right (left g))).length
def seenIds (g : Word) := right (right (left g))
def edges (g : Word) := left (left (right g))
def authors (g : Word) := right (left (right g))
def messages (g : Word) := left (right (right g))
def inboxes (g : Word) := right (right (right g))

def authorCode {V : Suite} (Q : Nat) (g : Public.Group (User M) V) : Word :=
  tab (Q+2) fun i ↦ unaryWord (g.author i).val

def inboxCode {V : Suite} (g : Public.Group (User M) V) : Word := arr fun u ↦ viewCode (g.inbox u)

def groupCode (W : Wire P) (z Q : Nat) (g : Public.Group (User M) (P z)) : Word :=
  ledger g.net.creator.val (W.pk z g.net.initial) g.rank (viewCode g.seen) (dagCode Q g.net.dag)
    (authorCode Q g) (msgArray W z Q g.net) (inboxCode g)

variable {g : A → Word}

@[fun_prop] theorem founder_time (hg : ComputableInPolyTime g enc encBits) :
    ComputableInPolyTime (fun x ↦ founder (g x)) enc encUnary := by
  unfold founder
  fun_prop

section
variable {creator rank : A → Nat} {pk seen dg au ms box : A → Word}

@[fun_prop] theorem ledger_time (hc : ComputableInPolyTime creator enc encUnary)
    (hp : ComputableInPolyTime pk enc encBits) (hr : ComputableInPolyTime rank enc encUnary)
    (hs : ComputableInPolyTime seen enc encBits) (hd : ComputableInPolyTime dg enc encBits)
    (ha : ComputableInPolyTime au enc encBits) (hm : ComputableInPolyTime ms enc encBits)
    (hb : ComputableInPolyTime box enc encBits) :
    ComputableInPolyTime (fun x ↦ ledger (creator x) (pk x) (rank x) (seen x) (dg x)
      (au x) (ms x) (box x)) enc encBits := by
  unfold ledger
  fun_prop

@[fun_prop] theorem originKey_time (hg : ComputableInPolyTime g enc encBits) :
    ComputableInPolyTime (fun x ↦ originKey (g x)) enc encBits := by
  unfold originKey
  fun_prop

@[fun_prop] theorem eventId_time (hg : ComputableInPolyTime g enc encBits) :
    ComputableInPolyTime (fun x ↦ eventId (g x)) enc encUnary := by
  unfold eventId
  fun_prop

@[fun_prop] theorem seenIds_time (hg : ComputableInPolyTime g enc encBits) :
    ComputableInPolyTime (fun x ↦ seenIds (g x)) enc encBits := by
  unfold seenIds
  fun_prop

@[fun_prop] theorem edges_time (hg : ComputableInPolyTime g enc encBits) :
    ComputableInPolyTime (fun x ↦ edges (g x)) enc encBits := by
  unfold edges
  fun_prop

@[fun_prop] theorem authors_time (hg : ComputableInPolyTime g enc encBits) :
    ComputableInPolyTime (fun x ↦ authors (g x)) enc encBits := by
  unfold authors
  fun_prop

@[fun_prop] theorem messages_time (hg : ComputableInPolyTime g enc encBits) :
    ComputableInPolyTime (fun x ↦ messages (g x)) enc encBits := by
  unfold messages
  fun_prop

@[fun_prop] theorem inboxes_time (hg : ComputableInPolyTime g enc encBits) :
    ComputableInPolyTime (fun x ↦ inboxes (g x)) enc encBits := by
  unfold inboxes
  fun_prop

end

section
variable (W : Wire P) (z Q : Nat) (g : Public.Group (User M) (P z))

theorem founder_value : founder (groupCode W z Q g) = g.net.creator.val := by
  simp only [founder, groupCode, ledger, left_pair, unaryWord_length]

theorem originKey_value : originKey (groupCode W z Q g) = W.pk z g.net.initial := by
  simp only [originKey, groupCode, ledger, left_pair, right_pair]

theorem eventId_value : eventId (groupCode W z Q g) = g.rank := by
  simp only [eventId, groupCode, ledger, left_pair, right_pair, unaryWord_length]

theorem seenIds_value : seenIds (groupCode W z Q g) = viewCode g.seen := by
  simp only [seenIds, groupCode, ledger, left_pair, right_pair]

theorem edges_value : edges (groupCode W z Q g) = dagCode Q g.net.dag := by
  simp only [edges, groupCode, ledger, left_pair, right_pair]

theorem authors_value : authors (groupCode W z Q g) = authorCode Q g := by
  simp only [authors, groupCode, ledger, left_pair, right_pair]

theorem messages_value : messages (groupCode W z Q g) = msgArray W z Q g.net := by
  simp only [messages, groupCode, ledger, left_pair, right_pair]

theorem inboxes_value : inboxes (groupCode W z Q g) = inboxCode g := by
  simp only [inboxes, groupCode, ledger, right_pair]

theorem inboxes_user (x : User M) :
    get (inboxes (groupCode W z Q g)) x.val = viewCode (g.inbox x) := by
  rw [inboxes_value, inboxCode, get_arr]

theorem authors_user {i : Nat} (hi : i < Q+2) :
    (get (authors (groupCode W z Q g)) i).length = (g.author i).val := by
  rw [authors_value, authorCode, get_tab hi, unaryWord_length]

theorem sent_order (v : View) : (v.sort (· ≥ ·)).reverse = v.sort (· ≤ ·) := by
  have e := v.sortedLT_sort.reverse.sort_toFinset
  rw [List.toFinset_reverse, Finset.sort_toFinset] at e
  rw [e, List.reverse_reverse]

end

theorem inView_value (s : View) (i : Nat) :
    inView (viewCode s) i = decide (i ∈ s) := by
  rw [Bool.eq_iff_iff]
  simp [inView, viewRead_value]

def collectView (Q : Nat) (f : Nat → Bool) : Word :=
  encList encUnary ((List.range (Q+2)).filter f)

theorem collectView_value {v : View} (h : ∀ i ∈ v, i < Q+2) {f : Nat → Bool}
    (hf : ∀ i, i < Q+2 → (f i = true ↔ i ∈ v)) :
    collectView Q f = viewCode v := by
  have set : ((List.range (Q+2)).filter f).toFinset = v := by
    ext i
    rw [List.mem_toFinset, List.mem_filter, List.mem_range]
    exact ⟨fun e ↦ (hf i e.1).mp e.2, fun e ↦ ⟨h i e, (hf i (h i e)).mpr e⟩⟩
  have ok : ((List.range (Q+2)).filter f).SortedLT :=
    List.sortedLT_iff_pairwise.mpr (List.pairwise_lt_range.filter f)
  rw [collectView, viewCode, ← ok.sort_toFinset, set]

@[fun_prop] theorem collectView_time {q : A → Nat} {f : A → Nat → Bool}
    (hq : ComputableInPolyTime q enc encUnary)
    (hf : ComputableInPolyTime (fun a : A × Nat ↦ f a.1 a.2) (encProd enc encUnary) encBool) :
    ComputableInPolyTime (fun x ↦ collectView (q x) (f x)) enc encBits :=
  (filterWith hf id' (unary_range' (unary_add' hq (.const 2)))).of_enc_eq fun _ ↦ rfl

theorem eq_tab {f g : Nat → Word} {n : Nat} (h : ∀ i, i < n → f i = g i) :
    tab n f = tab n g :=
  congrArg (encList encBits) (List.map_congr_left fun i hi ↦ h i (List.mem_range.mp hi))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
