module

public import Proofs.BeeKEM.PPT.Frontier.IntakeChoose
public import Proofs.BeeKEM.PPT.Frontier.IntakeSilentKey
public import Proofs.BeeKEM.PPT.Frontier.IntakeSilentEnc

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels (Groups Trials Profile)
open Live.Wide.Select.Levels.Online
open Live.Wide.Select.Levels.Online.Adaptive (Policy Listing Jobs)
open AllowedTargets (combine)
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc address decode decode_value splitRow rows
  rowCount direction width FlexSheet FlexSheets RawSheet RawSheets)
open Select.Meter.Actor (Tagged select)
open Phase.Private (fix)

namespace Intake

open Phase.Private.Window
open Moving (size)

open Levels.Meter
open Flex.Machine (target Target)
open Fold (bit)
variable {P : Suite} {n m q h l l' : Nat} {I : Type}
local notation "N" => Wide.count m q h
local notation "W" => Groups.FlexTape P n m q h

namespace Menu
variable (Z : Menu P n m q h l l' I)

theorem group_identity [Fintype I] (index : I → Bool) (name : Bool → I)
    (score : I → ℝ) (paid : Bool → ℝ)
    (blank : ∀ d, name (index d) ≠ d → score d = 0)
    (matchScore : ∀ b, index (name b) = b → score (name b) = paid b)
    (skip : ∀ b, index (name b) ≠ b → paid b = 0) :
    ∑ d, score d = ∑ b, paid b := by
  let f (d : I) (b : Bool) := if index d = b then score d else 0
  have one (d : I) : score d = ∑ b, f d b := by simp [f]
  rw [Finset.sum_congr rfl (fun d _ ↦ one d),Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_eq_single_of_mem (name b) (Finset.mem_univ _) ?_]
  · dsimp only [f]
    split
    · exact matchScore b ‹_›
    exact (skip b ‹_›).symm
  intro d _ ne
  unfold f
  split
  · rename_i eq
    exact blank d (by rw [eq]; exact Ne.symm ne)
  rfl

def useKey (d : I) (t : KeyTape P n m q h) :=
  DerivedCode.request (Z.small d).places (Z.small d).device t.1 t.2.1
    (keySwap (Z.order d) t).2.2

def useEnc (d : I) (t : EncTape P n m q h) :=
  DerivedCode.encrypt (Z.small d).places (Z.small d).device t.1 t.2.1
    (encSwap (Z.order d) t).2.2

theorem label_independent (b : Bool) (x : Fin (l*(q+1))) (t : KeyTape P n m q h)
    (w : (Batch.Pair P × Batch.Pair P) × P.DK) (z : Bool) :
    Z.keyLabel b x t (OneKey.Meter.challenge (P := P) z w) =
      Z.keyLabel b x t (OneKey.Meter.challenge (P := P) true w) := rfl

variable [DecidableEq I] (ok : Z.Correct)
include ok

theorem key_off (d : I) (t : KeyTape P n m q h) (u : Target (l*(q+1)) h)
    (hit : target (l*(q+1)) h t.1 = some u) (w : (Batch.Pair P × Batch.Pair P) × P.DK)
    (ne : Z.keyLabel (Z.assigned d u.index t.2.1) u.index t
      (OneKey.Meter.challenge (P := P) true w) ≠ d) :
    keyPlay true (Z.useKey d t) w = keyPlay false (Z.useKey d t) w := by
  apply key_silent
  intro v eq peer vs keys
  obtain rfl := Option.some.inj (hit.symm.trans eq)
  rw [(ok d u.index u.branch).2.2]
  apply ite_eq_right
  exact fun e ↦ ne ((Z.key_eq d t u hit _).symm.trans e)

theorem enc_off (d : I) (t : EncTape P n m q h) (u : Target (l*(q+1)) h)
    (hit : target (l*(q+1)) h t.1 = some u) (w : P.DK × P.Coins)
    (ne : Z.encLabel u.index t ≠ d) :
    encPlay true (Z.useEnc d t) w = encPlay false (Z.useEnc d t) w := by
  apply enc_silent
  intro v eq s vs keys
  obtain rfl := Option.some.inj (hit.symm.trans eq)
  rw [(ok d u.index u.branch).2.2]
  apply ite_eq_right
  exact fun e ↦ ne ((Z.enc_eq d t u hit).symm.trans e)

end Menu

end Intake

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
