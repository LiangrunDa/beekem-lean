module

public import Proofs.BeeKEMVariants.D1.Machine.TransitRoutingRelay

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Transit

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1 IdealSecret ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open TreeStack (size_pair size_unary)

variable {P : ℕ → Suite} {bits m q r s t : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

namespace Routing

open Stage Feedback D1Wire

variable {z M Q : ℕ} {A : Type} {p : ℕ → ℕ}
    {i : Fin (q z+1)} {req : Request (Fin (m z+1))}
    {I : Inputs S W m q r} {g : Labels} {a : Program}
    {x : Bits (s z)} {y : Bits (t z)}
    {v : Live.Wide.Select.Meter.Actor (Fin (m z+1)) (Side.Raw P bits m z × Word) A}
    {X : Side.Supply S q m z}
    {tr : Trace (q z+1) (m z+1) (P z).PK (P z).SK (Bits (bits z)) (Side.Memo A)}

variable {d : Fin (m z+1)} {j : ℕ}

variable {n : ℕ}

def released (tr : Trace (q z+1) (m z+1) (P z).PK (P z).SK (Bits (bits z)) (Side.Memo A)) (n : ℕ) (f : Meta.Frame (Fin (m z+1))) :=
  ∃ q : Fin (q z+1), q.val < n ∧ (∃ req, tr.cmd q = .inr req) ∧
    Meta.checked tr.anchor (frame tr q) = some f

theorem Aligned.extract (h : Aligned I g a x y v X tr p) (le : n ≤ q z+1)
    {frame : Meta.Frame (Fin (m z+1))} (seen : released tr n frame) :
    frame.fits ∧ frame.group = g.group z ∧ Meta.pool tr n (Meta.cachePacket frame) := by
  obtain ⟨q,lt,⟨req,cmd⟩,eq⟩ := seen
  have ok := h.steps q req cmd
  by_cases pub : ∃ e, tr.Posted q e
  · obtain ⟨e,posted⟩ := pub
    rw [ok.main e posted,Meta.checked_submit I tr h.ordinary h.honest posted (h.fit z)] at eq
    rw [← Option.some.inj eq]
    exact ⟨Meta.message_fits tr h.honest posted (h.fit z) _ _,rfl,Meta.archive_real tr posted lt le⟩
  by_cases got : ∃ y i, Send.received tr q y i
  · obtain ⟨y,i,received⟩ := got
    rcases ok.delivery y i received with ⟨_,silent⟩ | ⟨rs,_,_,issued,out⟩
    · rw [silent] at eq
      exact (Archive.checked_empty _ _ eq).elim
    rw [out,Send.letter,Meta.checked_attach] at eq
    rw [← Option.some.inj eq]
    have mem : Meta.issued tr q y rs ∈ (Meta.afterStation tr q y).files :=
      by
        unfold Send.Issued at issued
        rw [issued]
        exact List.mem_cons_self
    exact ⟨rfl,rfl,Meta.archive_later tr (q:=q) (y:=y) (i:=i) received lt le mem _ _⟩
  rw [ok.silent (not_exists.mp pub) (fun y ↦ not_exists.mp (not_exists.mp got y))] at eq
  exact (Archive.checked_empty _ _ eq).elim

theorem Aligned.pool (h : Aligned I g a x y v X tr p) (le : n ≤ q z+1) (item : Meta.Item (m z+1)) :
    Meta.pool tr n item ↔ ∃ f, released tr n f ∧ Meta.cachePacket f = item := by
  refine ⟨?_,?_⟩
  · intro src
    obtain ⟨_,made,rfl⟩ := (Meta.pool_iff tr le W (padded id (p z)) (g.group z)
      (fun _ _ ↦ []) (fun _ _ ↦ []) item).mp src
    rcases made with ⟨q,lt,e,pub,rfl⟩ | ⟨q,lt,y,i,rs,got,eq,rfl⟩
    · obtain ⟨req,_,cmd,_⟩ := Stage.Index.origin pub
      have ok := h.steps q req cmd
      refine ⟨Meta.message tr W q e (padded id (p z)) (g.group z)
        (Send.mainTag g (p z) (List.ofFn x) W tr q e),⟨q,lt,⟨req,cmd⟩,?_⟩,rfl⟩
      rw [ok.main e pub]
      exact Meta.checked_submit I tr h.ordinary h.honest pub (h.fit z) _ _
    obtain ⟨req,cmd⟩ : ∃ req, tr.cmd q = .inr req := by
      cases hd : tr.cmd q with
      | inl b => simp [hd,Stage.Index.plan] at got
      | inr req => exact ⟨req,rfl⟩
    have ok := h.steps q req cmd
    refine ⟨Send.letter tr g z (List.ofFn x) q (Meta.issued tr q y rs),⟨q,lt,⟨req,cmd⟩,?_⟩,rfl⟩
    rcases ok.delivery y i got with ⟨same,_⟩ | ⟨us,_,_,issued,out⟩
    · have ne := congrArg List.length eq
      rw [same,List.length_cons] at ne
      omega
    unfold Send.Issued at issued
    have head := (List.cons.inj (issued.symm.trans eq)).1
    rw [out,head,Send.letter,Meta.checked_attach]
  rintro ⟨frame,seen,rfl⟩
  exact (h.extract le seen).2.2

end Routing
end BeeKEMVariants.Dynamic.D1Transit
