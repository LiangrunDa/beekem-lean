module

public import Proofs.BeeKEMVariants.D1.Machine.TransitBillTags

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

variable {z M Q : ℕ} {A : Type} {p : ℕ → ℕ}
    {i : Fin (q z+1)} {req : Request (Fin (m z+1))}
    {I : Inputs S W m q r} {g : Labels} {a : Program}
    {x : Bits (s z)} {y : Bits (t z)}
    {v : Live.Wide.Select.Meter.Actor (Fin (m z+1)) (Side.Raw P bits m z × Word) A}
    {X : Side.Supply S q m z}
    {tr : Trace (q z+1) (m z+1) (P z).PK (P z).SK (Bits (bits z)) (Side.Memo A)}

variable {d : Fin (m z+1)} {j : ℕ}

variable {n l : ℕ} {rs : List Head.Link}

theorem from_issue (h : Routing.Aligned I g a x y v X tr p)
    (issued : Send.Issued tr i d rs) (before : i.val < l) :
    Routing.frame tr i = Meta.encode tr.anchor (Meta.letter (tr.idx i).state (g.group z)
      (auxTags g (List.ofFn x) tr l) (Meta.issued tr i d rs)) := by
  obtain ⟨j,got⟩ := issued_received tr issued
  obtain ⟨req,cmd⟩ : ∃ req, tr.cmd i = .inr req := by
    cases c : tr.cmd i with
    | inl _ => simp [Send.received,c,Stage.Index.plan] at got
    | inr r => exact ⟨r,rfl⟩
  rw [letter_ok g (List.ofFn x) tr issued before]
  rcases (h.steps i req cmd).delivery d j got with ⟨same,_⟩ | ⟨us,_,_,new,out⟩
  · have bad := congrArg List.length (same.symm.trans issued)
    rw [List.length_cons] at bad
    omega
  have eq := (List.cons.inj (new.symm.trans issued)).1
  rw [out,eq]

theorem from_post (h : Routing.Aligned I g a x y v X tr p)
    {e : Variants.C1.Event (Fin (m z+1))} (pub : tr.Posted i e) (before : i.val < l) :
    Routing.frame tr i = (Meta.submit I tr X i e (padded id (p z)) (g.group z)
      (Meta.tagAt tr (mainTags g (p z) (List.ofFn x) W tr l) i e)).value := by
  obtain ⟨req,_,cmd,_⟩ := Stage.Index.origin pub
  rw [main_ok g _ _ W tr pub before]
  exact (h.steps i req cmd).main e pub

theorem produced_iff (h : Routing.Aligned I g a x y v X tr p)
    (cover : n ≤ l) (f : Meta.Frame (Fin (m z+1))) :
    Meta.Produced tr W n (padded id (p z)) (g.group z)
        (mainTags g (p z) (List.ofFn x) W tr l) (auxTags g (List.ofFn x) tr l) f ↔
      Routing.released tr n f := by
  constructor
  · rintro (⟨i,lt,e,pub,rfl⟩ | ⟨i,lt,d,j,rs,got,issued,rfl⟩)
    · obtain ⟨req,_,cmd,_⟩ := Stage.Index.origin pub
      refine ⟨i,lt,⟨req,cmd⟩,?_⟩
      rw [from_post h pub (lt.trans_le cover)]
      exact Meta.checked_submit I tr h.ordinary h.honest pub (h.fit z) _ _
    obtain ⟨req,cmd⟩ : ∃ req, tr.cmd i = .inr req := by
      cases c : tr.cmd i with
      | inl => simp [c,Stage.Index.plan] at got
      | inr r => exact ⟨r,rfl⟩
    refine ⟨i,lt,⟨req,cmd⟩,?_⟩
    rw [from_issue h (d:=d) (rs:=rs) issued (lt.trans_le cover),Meta.letter,Meta.checked_attach]
  rintro ⟨i,lt,⟨req,cmd⟩,eq⟩
  by_cases pub : ∃ e, tr.Posted i e
  · obtain ⟨e,pub⟩ := pub
    rw [from_post h pub (lt.trans_le cover),
      Meta.checked_submit I tr h.ordinary h.honest pub (h.fit z)] at eq
    exact .inl ⟨i,lt,e,pub,(Option.some.inj eq).symm⟩
  by_cases recvd : ∃ d j, Send.received tr i d j
  · obtain ⟨d,j,got⟩ := recvd
    rcases (h.steps i req cmd).delivery d j got with ⟨_,silent⟩ | ⟨rs,_,_,issued,_⟩
    · rw [silent] at eq
      exact (Archive.checked_empty _ _ eq).elim
    rw [from_issue h issued (lt.trans_le cover),Meta.letter,Meta.checked_attach] at eq
    exact .inr ⟨i,lt,d,j,rs,got,issued,(Option.some.inj eq).symm⟩
  rw [(h.steps i req cmd).silent (not_exists.mp pub)
    (fun d ↦ not_exists.mp (not_exists.mp recvd d))] at eq
  exact (Archive.checked_empty _ _ eq).elim

def raw (tr : Trace (q z+1) (m z+1) (P z).PK (P z).SK (Bits (bits z)) (Side.Memo A))
    (i : Fin (q z+1)) : Word :=
  match tr.cmd i with
  | .inl _ => []
  | .inr _ => Routing.frame tr i

theorem released_iff (f : Meta.Frame (Fin (m z+1))) :
    Routing.released tr n f ↔ ∃ i, i.val < n ∧ Meta.checked tr.anchor (raw tr i) = some f := by
  constructor
  · rintro ⟨i,lt,⟨req,cmd⟩,eq⟩
    exact ⟨i,lt,by rw [raw,cmd]; exact eq⟩
  rintro ⟨i,lt,eq⟩
  cases cmd : tr.cmd i with
  | inl _ =>
    rw [raw,cmd] at eq
    exact (Archive.checked_empty _ _ eq).elim
  | inr req =>
    rw [raw,cmd] at eq
    exact ⟨i,lt,⟨req,cmd⟩,eq⟩

end Bill
end BeeKEMVariants.Dynamic.D1Transit
