module

public import Proofs.BeeKEMVariants.D1.Machine.TransitBill

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Transit

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1 IdealSecret ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open TreeStack (size_pair size_unary)

variable {P : ℕ → Suite} {bits m q r s t : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

namespace Bill
open Stage Feedback D1Wire

variable {Q M z n : ℕ} {A : Type} {i b : Fin Q} {u : Fin (M+1)}
    {rs us : List Head.Link}
    {tr : Trace Q (M+1) (P z).PK (P z).SK (Bits (bits z)) A}

def fill (f : Word → Prop) : Word := by
  classical
  exact if h : ∃ a, f a then Classical.choose h else []

theorem fill_eq {f : Word → Prop} {a : Word} (ok : f a)
    (single : ∀ b, f b → b = a) : fill f = a := by
  have h : ∃ b, f b := ⟨a,ok⟩
  rw [fill,dite_eq_left h]
  exact single _ (Classical.choose_spec h)

theorem fill_empty {f : Word → Prop} (no : ¬∃ b, f b) : fill f = [] := by
  rw [fill,dite_eq_right no]

variable (g : Labels) (cap : ℕ) (seed : Word) (W : Wire P)
    (tr : Trace Q (M+1) (P z).PK (P z).SK (Bits (bits z)) A)

def mainRow (n : ℕ) (u : Fin (M+1)) (k : ℕ) (value : Word) :=
  ∃ (i : Fin Q), i.val < n ∧ ∃ e, tr.Posted i e ∧ (Meta.causal tr i e).name = (u,k) ∧
    value = Send.mainTag g cap seed W tr i e

def auxRow (n : ℕ) (u : Fin (M+1)) (k : ℕ) (value : Word) :=
  ∃ (i : Fin Q), i.val < n ∧ ∃ rs, Send.Issued tr i u rs ∧
    (Meta.station tr i u).files.length = k ∧
    value = Send.auxTag tr g z seed i (Meta.issued tr i u rs)

def mainTags (n : ℕ) : Meta.Tags (M+1) := fun u k ↦ fill (mainRow g cap seed W tr n u k)

def auxTags (n : ℕ) : Meta.Tags (M+1) := fun u k ↦ fill (auxRow g seed tr n u k)

theorem main_ok {e : Variants.C1.Event (Fin (M+1))}
    (pub : tr.Posted i e) (before : i.val < n) :
    Meta.tagAt tr (mainTags g cap seed W tr n) i e = Send.mainTag g cap seed W tr i e := by
  rw [Meta.tagAt,mainTags]
  refine fill_eq ⟨i,before,e,pub,rfl,rfl⟩ ?_
  rintro _ ⟨j,_,d,posted,same,rfl⟩
  change (Meta.causal tr j d).name = (Meta.causal tr i e).name at same
  obtain ⟨rfl,rfl⟩ := Delivery.publication_unique tr posted pub same
  rfl

theorem aux_ok (issued : Send.Issued tr i u rs) (before : i.val < n) :
    auxTags g seed tr n u (Meta.station tr i u).files.length =
      Send.auxTag tr g z seed i (Meta.issued tr i u rs) := by
  rw [auxTags]
  refine fill_eq ⟨i,before,rs,issued,rfl,rfl⟩ ?_
  rintro _ ⟨j,_,us,h,same,rfl⟩
  obtain ⟨rfl,eq⟩ := aux_unique h issued same
  rw [eq]

theorem letter_ok (issued : Send.Issued tr i u rs) (before : i.val < n) :
    Meta.letter (tr.idx i).state (g.group z) (auxTags g seed tr n) (Meta.issued tr i u rs) =
      Send.letter tr g z seed i (Meta.issued tr i u rs) := by
  change Meta.attach _ _ _ (auxTags g seed tr n u (Meta.station tr i u).files.length) = _
  rw [aux_ok g seed tr issued before]
  rfl

theorem main_later {e : Variants.C1.Event (Fin (M+1))} {l : ℕ}
    (pub : tr.Posted i e) (before : i.val < n) (later : n ≤ l) :
    Meta.tagAt tr (mainTags g cap seed W tr l) i e =
    Meta.tagAt tr (mainTags g cap seed W tr n) i e := by
  rw [main_ok g cap seed W tr pub (before.trans_le later),main_ok g cap seed W tr pub before]

theorem aux_later {l : ℕ} (issued : Send.Issued tr i u rs)
    (before : i.val < n) (later : n ≤ l) :
    auxTags g seed tr l u (Meta.station tr i u).files.length =
    auxTags g seed tr n u (Meta.station tr i u).files.length := by
  rw [aux_ok g seed tr issued (before.trans_le later),aux_ok g seed tr issued before]

theorem issued_received (issued : Send.Issued tr i u rs) :
    ∃ j, Send.received tr i u j := by
  by_contra h
  have eq := congrArg List.length ((Meta.quiet tr i u (not_exists.mp h)).symm.trans issued)
  rw [List.length_cons] at eq
  omega

end Bill
end BeeKEMVariants.Dynamic.D1Transit
