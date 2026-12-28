module

public import Proofs.BeeKEMVariants.D1.Machine.TransitRoutingRead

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

structure Aligned (I : Inputs S W m q r) (g : Labels) (a : Program)
    (x : Bits (s z)) (y : Bits (t z))
    (v : Live.Wide.Select.Meter.Actor (Fin (m z+1)) (Side.Raw P bits m z × Word) A)
    (X : Side.Supply S q m z)
    (tr : Trace (q z+1) (m z+1) (P z).PK (P z).SK (Bits (bits z)) (Side.Memo A))
    (p : ℕ → ℕ) : Prop where
  fit : Send.fits S W p
  ordinary : tr.π = Embedding.primitive S z
  honest : tr.lane = Recover.lane S z X
  steps : ∀ (i : Fin (q z+1)) (req : Request (Fin (m z+1))), tr.cmd i = .inr req →
    Correct I g a x y v X tr p i

def previous (anchor : Fin (M+1)) : ℕ → Word → List Word
  | 0,_ => []
  | n+1,w => previous anchor n (right w) ++ [read anchor (left w)]

theorem Aligned.previous_eq (h : Aligned I g a x y v X tr p) (n : ℕ) (le : n ≤ q z+1)
    (prior : ∀ i : Fin (q z+1), i.val < n → ∃ req, tr.cmd i = .inr req) :
    previous tr.anchor n (history S W true tr n) = records tr n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let i : Fin (q z+1) := ⟨n,le⟩
    obtain ⟨req,cmd⟩ := prior i (Nat.lt_succ_self _)
    have ok := h.steps i req cmd
    have old := ih (Nat.le_of_succ_le le) (fun j lt ↦ prior j (by omega))
    have eq : history S W true tr (n+1) = pair (cell tr i req) (history S W true tr n) :=
      update_cell cmd S W
    rw [eq,previous,left_pair,right_pair,old,ok.read_back h.fit h.ordinary h.honest cmd,cmd]
    rw [records,dite_eq_left (show n < q z+1 from le)]
    simp only [show tr.cmd ⟨n,le⟩ = _ from cmd]

    rfl

def inspect (Q : ℕ) (anchor : Fin (M+1)) (time : ℕ) (archive : Word) :=
  let pre := previous anchor time (right archive)
  need Q (rebuild M Q anchor.val pre) (read anchor (left archive))

theorem Aligned.inspect_eq (h : Aligned I g a x y v X tr p) (cmd : tr.cmd i = .inr req) :
    inspect (q z+1) tr.anchor i.val (history S W true tr (i.val+1)) =
      need (q z+1) (rebuild (m z) (q z+1) tr.anchor.val (records tr i.val))
        (item req ((tr.idx i).plan (tr.cmd i))) := by
  simp only [inspect,update_cell cmd S W,left_pair,right_pair]
  rw [h.previous_eq i.val i.isLt.le (fun j lt ↦ all_before tr cmd j lt.le),
    (h.steps i req cmd).read_back h.fit h.ordinary h.honest cmd]

theorem Aligned.active (h : Aligned I g a x y v X tr p) (cmd : tr.cmd i = .inr req)
    (got : Send.received tr i d j) :
    inspect (q z+1) tr.anchor i.val (history S W true tr (i.val+1)) =
      ((tr.base (i.val+1)).state.hist.inbox d \ (tr.idx i).state.hist.inbox d).sort.map
        (fun k ↦ Counts.name (Head.LocalName.address (tr.idx i).state k)) :=
  (h.inspect_eq cmd).trans (accessed tr cmd got)

theorem Aligned.quiet (h : Aligned I g a x y v X tr p) (cmd : tr.cmd i = .inr req)
    (no : ∀ d j, ¬Send.received tr i d j) :
    inspect (q z+1) tr.anchor i.val (history S W true tr (i.val+1)) = [] :=
  (h.inspect_eq cmd).trans (skipped tr cmd no)

end Routing
end BeeKEMVariants.Dynamic.D1Transit
