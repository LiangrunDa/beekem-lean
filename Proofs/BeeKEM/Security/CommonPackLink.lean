module

public import Proofs.BeeKEM.Security.CommonPackAnswers
public import Proofs.BeeKEM.Security.CommonPackMaterials
public import Proofs.BeeKEM.Security.CommonPackWallet

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M B : Nat}

variable (M : Mask m q) (hh : 0 < h) (g : MapKey P n) (fill : P.SK)
    (pad : Bits n) (j : Slot q) (v : Input P n m q h)

def sourceAt : Public.Inputs (User m) P :=
  Plain.clip q h (render M hh fill j v.pool v.side.1.1.1 v.frames)

def device : Device P n m where
  src := expose fill (book M v.side.1.1.1) (sourceAt M hh fill j v)
  out := Plain.read hh pad (blend g M v.side.1.1.1 v.side.2 j v.keys)
  test := check M (rebuild M j v.side.1.1.1 v.pool v.frames)
  listed := known (book M v.side.1.1.1)

def tape (b : Bool) : ReadTree.Policy (Bits n) :=
  ReadTree.cut (cut q b) (Position.extend v.side.1.1.2 pad)

theorem transcript_eq (k : Nat) (A : Derived.Tagged P n m q) (b : Bool) :
    let D := device M hh g fill pad j v
    transcript M hh g fill k A pad j b v =
      D.trace (tape pad v b) k 0 (none,∅) (A v.tags (.inl (.ready D.src.initial))) := by
  intro D
  exact D.script (tape pad v b) k 0 (none,∅) id _

variable {M N : Mask m q} {s : Slot q} (same : Before s M N)

local notation "d₁" => device M hh g fill pad j v
local notation "d₂" => device (partialMask s N) hh g fill pad j v

include same

theorem Before.matches_until (clean : Agrees v.side.1.1.1)
    (π : ReadTree.Policy (Bits n)) (k : Nat) : (d₁).AgreesUntil d₂ π k s := by
  intro st c r bound a y go ok
  have pre := same.truncated
  have init : (sourceAt M hh fill j v).initial = (sourceAt (partialMask s N) hh fill j v).initial :=
    pre.initial hh fill j v
  obtain ⟨gate,screen⟩ := Bool.and_eq_true _ _ |>.mp ok
  refine ⟨?_,Device.response_eq d₁ d₂ π k c r bound (pre.read hh g pad j v),
    (Bool.and_eq_true _ _).mpr ⟨?_,same.pass _ screen⟩⟩
  · by_cases comp : ∃ u, r = .compromise u
    · obtain ⟨u,rfl⟩ := comp
      exact (same.compromise (n := n) (st := st) (k := k) (u := u)
        (I := sourceAt M hh fill j v) (J := sourceAt (partialMask s N) hh fill j v)
        fill clean init screen).1
    · exact bound.same (I := (d₁).src) (J := (d₂).src) (k := k) (r := r) init
        (fun u _ t ↦ pre.patch hh fill j v u t) (not_exists.mp comp) go
  · exact (Device.gate_eq d₁ d₂ π k c r bound go (fun _ ↦ pre.check j v)).symm.trans gate

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack
