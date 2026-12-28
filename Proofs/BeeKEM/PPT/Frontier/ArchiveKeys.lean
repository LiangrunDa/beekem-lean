module

public import Proofs.BeeKEM.PPT.Frontier.Personal

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {M Q : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

open Levels

def archiveFrom (g : Word) (x k : Nat) (rows : Word) : Word :=
  encList encBits (((viewRead rows).reverse.take k).map fun i ↦ right (personalAt g x i))

def archivedKeys (pki : Word) (k : Nat) (st : Word) (x : Nat) : Word :=
  let pending := encList encBits ([get pki x].take k)
  if hasEvent st then
    let rows := issuedRows (right st) x
    if rows = viewCode ∅ then pending else archiveFrom (right st) x k rows
  else pending

theorem viewCode_eq_empty (s : View) : viewCode s = viewCode ∅ ↔ s = ∅ := by
  constructor
  · intro h
    have e := congrArg (fun w ↦ (viewRead w).length) h
    simpa only [viewRead_value, Finset.length_sort, Finset.card_empty, Finset.card_eq_zero] using e
  · exact congrArg _

variable (W : Wire P) (z Q : Nat)

theorem archiveFrom_value (g : Public.Group (User M) (P z)) (x : User M)
    (k : Nat) (le : g.rank ≤ Q+2) :
    archiveFrom (groupCode W z Q g) x.val k (viewCode (g.net.issued (g.inbox x) x)) =
      encList encBits ((g.net.archive (g.inbox x) x (.last k)).map (W.pk z)) := by
  rw [archiveFrom, viewRead_value, ← sent_order, List.reverse_reverse, Network.archive,
    Retention.keep]
  apply congrArg (encList encBits)
  have aux (rows : List Nat) (valid : ∀ i ∈ rows, i ∈ g.net.issued (g.inbox x) x) :
      rows.map (fun i ↦ right (personalAt (groupCode W z Q g) x.val i)) =
        (rows.filterMap (g.net.personal x)).map (W.pk z) := by
    induction rows with
    | nil => rfl
    | cons i is ih =>
      have hi := valid i List.mem_cons_self
      have yes := (Finset.mem_filter.mp hi).2
      obtain ⟨pk,hpk⟩ := Option.isSome_iff_exists.mp yes
      rw [List.map_cons, personalAt_value W z Q g x (issued_bound Q g le x i hi),
        List.filterMap_cons, hpk, ih (fun j hj ↦ valid j (List.mem_cons_of_mem _ hj))]
      simp only [maybeCode, present, right_pair, List.map_cons]
  exact aux _ fun _ h ↦ (Finset.mem_sort _).mp (List.mem_of_mem_take h)

theorem archivedKeys_value (pki : User M → (P z).PK) (k : Nat)
    (s : Veil.Cache (User M) (P z)) (x : User M) (le : Public.boundary s ≤ Q+2) :
    archivedKeys (publicCode W z pki) k (maybeCode (groupCode W z Q) s) x.val =
      encList encBits ((Redact.publicKeys pki k s x).map (W.pk z)) := by
  rw [archivedKeys, hasEvent_code, publicCode, get_arr]
  unfold Redact.publicKeys
  cases s with
  | none => simp [List.map_take]
  | some g =>
    change g.rank ≤ Q+2 at le
    simp only [Option.isSome_some, ite_true, maybeCode, present, right_pair,
      issuedRows_value W z Q g x le, viewCode_eq_empty]
    split
    · simp [List.map_take]
    · exact archiveFrom_value W z Q g x k le

@[fun_prop] theorem archiveFrom_time {g rows : A → Word} {x k : A → Nat}
    (hg : ComputableInPolyTime g enc encBits) (hx : ComputableInPolyTime x enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) (hrows : ComputableInPolyTime rows enc encBits) :
    ComputableInPolyTime (fun arg ↦ archiveFrom (g arg) (x arg) (k arg) (rows arg)
     ) enc encBits := by
  have p := ComputableInPolyTime.fst enc encUnary
  have i := ComputableInPolyTime.snd enc encUnary
  have cell := right_time (personalAt_time (hg.comp p) (hx.comp p) i)
  have taken := listTakeWithInput ((listReverse encUnary).comp (viewRead_time hrows)) hk
  exact (mapWith cell id' taken).of_enc_eq fun _ ↦ rfl

@[fun_prop] theorem archivedKeys_time {pki st : A → Word} {k x : A → Nat}
    (hpki : ComputableInPolyTime pki enc encBits) (hk : ComputableInPolyTime k enc encUnary)
    (hst : ComputableInPolyTime st enc encBits) (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun arg ↦ archivedKeys (pki arg) (k arg) (st arg) (x arg)
     ) enc encBits := by
  have only := (ComputableInPolyTime.cons encBits).comp ((get_time hpki hx).prod (.const []))
  have pending : ComputableInPolyTime (fun a ↦ encList encBits ([get (pki a) (x a)].take (k a)))
      enc encBits := (listTakeWithInput only hk).of_enc_eq fun _ ↦ rfl
  have g := right_time hst
  have rows := issuedRows_time g hx
  exact (hasEvent_time hst).ite ((rows.decide_eq' (.const (viewCode ∅))).ite_decide
    pending (archiveFrom_time g hx hk rows)) pending

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
