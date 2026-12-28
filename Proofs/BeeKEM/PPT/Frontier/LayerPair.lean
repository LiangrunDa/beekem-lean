module

public import Proofs.BeeKEM.PPT.Frontier.LayerSecurity
public import Proofs.BeeKEM.PPT.Frontier.LayerStatic

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open IdealSecret (Bits)

namespace Layers

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}

open Levels MeasureTheory IdealSecret SingleChallenge Batch.Path

variable {M Q h : Nat}

def prefixOK (h k : Nat) (i : Wide.Slot Q) (x : Transcript (User M)) : Bool :=
  Inspect.walletOK Q k (logCode x.log) (maskBits (Profile.through M h i).leaves)

def pairGroups (M h k : Nat) (i : Wide.Slot Q) : Groups M Q 2 where
  part _ x := if prefixOK h k i x then 0 else 1
  profile j := if j.val = 0 then Profile.through M h i else Profile.only M h i

def pairPlan (m q r : Nat → Nat) : Plans m q (Varying.height q) (fun _ ↦ 2) r :=
  fun z k ↦ {
    groups _ i := pairGroups (m z) (Varying.height q z) k i
    classify _ i := ⟨fun a x ↦ ⟨(pairGroups (m z) (Varying.height q z) k i).part a x,1⟩,
      fun _ _ ↦ rfl⟩
    deep := by
      intro _ i j
      simp only [pairGroups]
      split <;> simp [Profile.through, Profile.only]
  }

variable {S : Setup P bits} {W : Wire P}

theorem through_entry (p : Inputs S W m q r) (t : Seat m q r) :
    (through_printed p).entry (card t,0) =
      profileCode (Profile.through (m t.z) (Varying.height q t.z) t.i) :=
  (through_printed p).correct t 0

theorem only_entry (p : Inputs S W m q r) (t : Seat m q r) :
    (only_printed p).entry (card t,0) =
      profileCode (Profile.only (m t.z) (Varying.height q t.z) t.i) :=
  (only_printed p).correct t 0

def pair_printed (p : Inputs S W m q r) : Printed (pairPlan m q r) where
  rows := .const 2
  entry x := if x.2 = 0 then (through_printed p).entry (x.1,0) else (only_printed p).entry (x.1,0)
  fast := by
    have j := ComputableInPolyTime.snd cardEncoding encUnary
    have c := ComputableInPolyTime.fst cardEncoding encUnary
    exact (j.decide_eq' (.const 0)).ite_decide ((through_printed p).fast.comp (c.prod (.const 0)))
      ((only_printed p).fast.comp (c.prod (.const 0)))
  correct t a := by
    dsimp only
    rw [through_entry, only_entry]
    dsimp only [pairPlan, pairGroups]
    split <;> rfl
  pick x := if Inspect.walletOK (q x.1.1.1.1) x.1.1.1.2 (left (right x.2))
    ((through_printed p).entry (x.1,0)).1 then 0 else 1
  time := by
    have a := ComputableInPolyTime.fst cardEncoding encBits
    have v := ComputableInPolyTime.snd cardEncoding encBits
    have mask := (through_printed p).fast.comp (a.prod (.const 0))
    have flag := Inspect.walletOK_time (p.size.queries.comp a.fst'.fst'.fst') a.fst'.fst'.snd'
      (left_time (right_time v)) mask.fst'
    exact flag.ite (.const 0) (.const 1)
  value t x _ := by
    have eq (b : Bool) : (if b then 0 else 1 : Nat) = (if b then 0 else 1 : Fin 2).val := by
      cases b <;> rfl
    simp only [through_entry, pairPlan, pairGroups, reportCode, prefixOK, right_pair, left_pair,
      profileCode]
    exact eq _

end Layers

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
