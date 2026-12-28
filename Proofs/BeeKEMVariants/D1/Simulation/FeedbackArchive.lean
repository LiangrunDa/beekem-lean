module

public import Proofs.BeeKEMVariants.D1.Simulation.FeedbackClock

@[expose] public section

namespace BeeKEMVariants.Dynamic.Feedback

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1 IdealSecret
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime

variable {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {z M Q : ℕ} {A : Type}

namespace Archive
noncomputable section

open Stage D1Wire
open Live.Wide.Select.Meter (Actor)

variable {p : ℕ → ℕ} {q : Fin (t z+1)} {n : ℕ}
    (I : Inputs S W m t r) (g : Labels) (seed : Word)
    (v : Actor (Fin (m z+1)) (Side.Raw P bits m z × Word) A)
    (X : Side.Supply S t m z)
    (tr : Trace (t z+1) (m z+1) (P z).PK (P z).SK (Bits (bits z)) (Side.Memo A))

def Seen (n : ℕ) (frame : Meta.Frame (Fin (m z+1))) :=
  ∃ q : Fin (t z+1), q.val < n ∧ (∃ req, tr.cmd q = .inr req) ∧
    Meta.checked tr.anchor (Play.state tr (q.val+1)).1.2 = some frame

def Available (n : ℕ) (item : Meta.Item (m z+1)) :=
  ∃ frame, Seen tr n frame ∧ Meta.cachePacket frame = item

theorem checked_empty (anchor : Fin M) (a : Meta.Frame (Fin M)) :
    Meta.checked anchor [] ≠ some a := by
  intro h
  have len := congrArg List.length ((Meta.checked_iff _ _ _).mp h).2
  rw [Meta.length_exact,Meta.contextBits,List.length_nil] at len
  omega

variable {I g v seed X tr}

structure Aligned (I : Inputs S W m t r) (g : Labels) (seed : Word)
    (v : Actor (Fin (m z+1)) (Side.Raw P bits m z × Word) A)
    (X : Side.Supply S t m z)
    (tr : Trace (t z+1) (m z+1) (P z).PK (P z).SK (Bits (bits z)) (Side.Memo A))
    (p : ℕ → ℕ) : Prop where
  fits : Send.fits S W p
  ordinary : tr.π = Embedding.primitive S z
  honest : tr.lane = Recover.lane S z X
  correct : ∀ (q : Fin (t z+1)) (req : Request (Fin (m z+1))), tr.cmd q = .inr req →
    Send.Correct I g seed v X tr p q

theorem extract (a : Aligned I g seed v X tr p) (le : n ≤ t z+1)
    {frame : Meta.Frame (Fin (m z+1))} (seen : Seen tr n frame) :
    frame.fits ∧ frame.group = g.group z ∧ Meta.pool tr n (Meta.cachePacket frame) := by
  obtain ⟨q,lt,⟨req,cmd⟩,eq⟩ := seen
  have ok := a.correct q req cmd
  by_cases pub : ∃ e, tr.Posted q e
  · obtain ⟨e,posted⟩ := pub
    rw [ok.main e posted,Meta.checked_submit I tr a.ordinary a.honest posted (a.fits z)] at eq
    rw [← Option.some.inj eq]
    exact ⟨Meta.message_fits tr a.honest posted (a.fits z) _ _,rfl,Meta.archive_real tr posted lt le⟩
  by_cases got : ∃ y i, Send.received tr q y i
  · obtain ⟨y,i,received⟩ := got
    rcases ok.delivery y i received with ⟨_,silent⟩ | ⟨rs,_,_,issued,out⟩
    · rw [silent] at eq
      exact (checked_empty _ _ eq).elim
    rw [out,Send.letter,Meta.checked_attach] at eq
    rw [← Option.some.inj eq]
    have mem : Meta.issued tr q y rs ∈ (Meta.afterStation tr q y).files :=
      by
        unfold Send.Issued at issued
        rw [issued]
        exact List.mem_cons_self
    exact ⟨rfl,rfl,Meta.archive_later tr (q:=q) (y:=y) (i:=i) received lt le mem _ _⟩
  rw [ok.silent (not_exists.mp pub) (fun y ↦ not_exists.mp (not_exists.mp got y))] at eq
  exact (checked_empty _ _ eq).elim

theorem pool (a : Aligned I g seed v X tr p) (le : n ≤ t z+1) (item : Meta.Item (m z+1)) :
    Meta.pool tr n item ↔ Available tr n item := by
  refine ⟨?_,?_⟩
  · intro h
    obtain ⟨_,made,rfl⟩ := (Meta.pool_iff tr le W (padded id (p z)) (g.group z)
      (fun _ _ ↦ []) (fun _ _ ↦ []) item).mp h
    rcases made with ⟨q,lt,e,pub,rfl⟩ | ⟨q,lt,y,i,rs,got,eq,rfl⟩
    · obtain ⟨req,_,cmd,_⟩ := Stage.Index.origin pub
      have ok := a.correct q req cmd
      refine ⟨Meta.message tr W q e (padded id (p z)) (g.group z)
        (Send.mainTag g (p z) seed W tr q e),⟨q,lt,⟨req,cmd⟩,?_⟩,rfl⟩
      rw [ok.main e pub]
      exact Meta.checked_submit I tr a.ordinary a.honest pub (a.fits z) _ _
    obtain ⟨req,cmd⟩ : ∃ req, tr.cmd q = .inr req := by
      cases hd : tr.cmd q with
      | inl b => simp [hd,Stage.Index.plan] at got
      | inr req => exact ⟨req,rfl⟩
    have ok := a.correct q req cmd
    refine ⟨Send.letter tr g z seed q (Meta.issued tr q y rs),⟨q,lt,⟨req,cmd⟩,?_⟩,rfl⟩
    rcases ok.delivery y i got with ⟨same,_⟩ | ⟨us,_,_,issued,out⟩
    · have ne := congrArg List.length eq
      rw [same,List.length_cons] at ne
      omega
    unfold Send.Issued at issued
    have head := (List.cons.inj (issued.symm.trans eq)).1
    rw [out,head,Send.letter,Meta.checked_attach]
  rintro ⟨frame,seen,rfl⟩
  exact (extract a le seen).2.2

end
end Archive

end BeeKEMVariants.Dynamic.Feedback
