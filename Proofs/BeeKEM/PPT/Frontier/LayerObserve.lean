module

public import Proofs.BeeKEM.PPT.Frontier.LayerObserveRaw

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Layers

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Levels.Meter
open AllowedTargets (combine)

variable {A : Type} {enc : A ↪ Word}
    {P : Nat → Suite} {bits m q r L : Nat → Nat} {S : Setup P bits} {W : Wire P}

open Flex.Machine (Address Target target)
open Levels (Groups)

local notation "H" => Varying.height q
local notation "R" => width L q
local notation "N" => sizes m q (Varying.height q)

variable {p : Inputs S W m q r} {D : FlexSheets P bits m q (Varying.height q) L} {f : Observer}

theorem observe_flex_key (b : Boxes p) (pos : ComputableInPolyTime R encUnary encNat)
    (shape : FlexShape S D) (time : Time f) (read : FlexReads p D f)
    (locates : Locates q L (fun z k ↦ (D z k).places)) :
    KeyBatch p p.tagged (n := fun z ↦ N z + 1)
      (fun z k ↦ DerivedCode.keys (D z k).places (D z k).device) := by
  obtain ⟨g,fast,atLoc⟩ := locates
  obtain ⟨old,pt,correct⟩ := Fields.observe_flex_key (D := FlexSheet.cells D)
    b pos shape time read (fun z k ↦ (D z k).device)
  refine ⟨step m q L g false old, step_time p.size pos fast false pt, ?_⟩
  intro z k a s y coins keys
  change step m q L g false old (((z,k),extras p z coins keys),
    pair (address a) (pair (tags p z (p.reserve.code z) s) (publicInput W z y))) =
      (DerivedCode.keys (D z k).places (D z k).device a s y coins keys).value
  rw [DerivedCode.keys]
  cases hit : target (L z * (q z+1)) (H z) a with
  | none => exact step_miss (L := L) (q := q) hit false old _ _
  | some t =>
    let j := (D z k).places t.index
    have eq := correct z k a (localize j s).value y coins keys
    change old (((z,k),extras p z coins keys),pair (address a)
      (pair (tags p z (p.reserve.code z) (localize j s).value) (publicInput W z y))) = _ at eq
    rw [step_hit (L := L) (q := q) hit (atLoc z k t.index), patch_flex p z j, eq]
    simp only [Flex.Machine.hk, width, hit]
    split <;> rfl

theorem observe_flex_cipher (b : Boxes p) (pos : ComputableInPolyTime R encUnary encNat)
    (shape : FlexShape S D) (time : Time f) (read : FlexReads p D f)
    (locates : Locates q L (fun z k ↦ (D z k).places)) :
    CipherBatch S W p.tagged (n := N)
      (fun z k ↦ DerivedCode.cipher (D z k).places (D z k).device) := by
  obtain ⟨g,fast,atLoc⟩ := locates
  obtain ⟨ask,old,pt,st,messages,correct⟩ := Fields.observe_flex_cipher (D := FlexSheet.cells D)
    b pos shape time read (fun z k ↦ (D z k).device)
  refine ⟨first m q L g ask, step m q L g false old, first_time p.size pos fast pt,
    step_time p.size pos fast false st, ?_, ?_⟩
  · intro z k a s y
    change first m q L g ask ((z,k),
      pair (address a) (pair (tags p z (p.reserve.code z) s) (publicInput W z y))) =
      queryPair S z (DerivedCode.cipher (D z k).places (D z k).device a s y)
    rw [DerivedCode.cipher]
    cases hit : target (L z * (q z+1)) (H z) a with
    | none =>
      have eq := messages z k a s y
      rw [first_miss (L := L) (q := q) hit]
      simp only [Flex.Machine.se, width, hit] at eq
      exact eq
    | some t =>
      let j := (D z k).places t.index
      have eq := messages z k a (localize j s).value y
      rw [first_hit (L := L) (q := q) hit (atLoc z k t.index), patch_flex p z j]
      simp only [Flex.Machine.se, width, hit] at eq
      exact eq
  · intro z k a s y ct
    change step m q L g false old (((z,k),cipherCode W z ct),
      pair (address a) (pair (tags p z (p.reserve.code z) s) (publicInput W z y))) =
      queryBit (DerivedCode.cipher (D z k).places (D z k).device a s y) ct
    rw [DerivedCode.cipher]
    cases hit : target (L z * (q z+1)) (H z) a with
    | none => exact step_miss (L := L) (q := q) hit false old _ _
    | some t =>
      let j := (D z k).places t.index
      have eq := correct z k a (localize j s).value y ct
      change old (((z,k),cipherCode W z ct),pair (address a)
        (pair (tags p z (p.reserve.code z) (localize j s).value) (publicInput W z y))) = _ at eq
      rw [step_hit (L := L) (q := q) hit (atLoc z k t.index), patch_flex p z j, eq]
      simp only [Flex.Machine.se, width, hit, queryBit]
      split <;> rfl

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Layers
