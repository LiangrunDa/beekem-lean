module

public import Proofs.BeeKEM.PPT.Frontier.IntakeGroup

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

variable [DecidableEq I] (ok : Z.Correct)
include ok

theorem key_on (d : I) (t : KeyTape P n m q h) (u : Target (l*(q+1)) h)
    (hit : target (l*(q+1)) h t.1 = some u) (y : OneKey.Meter.Input P)
    (eq : Z.keyLabel (Z.assigned d u.index t.2.1) u.index t y = d) :
    (Z.useKey d t y).value = (Z.keyTest (Z.assigned d u.index t.2.1) t y).value := by
  simp only [keyTest,hit,eq,ite_true]
  obtain ⟨place,fill,next⟩ := ok d u.index u.branch
  refine key_redirect (Z.small d) Z.wide t.1 _ t.2.1 u _ hit (target_move hit (Z.send d u.index))
    rfl rfl place fill _ y ?_
  intro peer vs out
  exact (next _ _ _ vs out).trans (ite_eq_left ((Z.key_eq d t u hit y).trans eq))

theorem enc_on (d : I) (t : EncTape P n m q h) (u : Target (l*(q+1)) h)
    (hit : target (l*(q+1)) h t.1 = some u) (w : P.DK × P.Coins)
    (eq : Z.encLabel u.index t = d) (z : Bool) :
    encPlay z (Z.useEnc d t) w = encPlay z (Z.encTest () t) w := by
  simp only [encTest,hit,eq]
  obtain ⟨place,fill,next⟩ := ok d u.index u.branch
  refine enc_redirect (Z.small d) Z.wide t.1 _ t.2.1 u _ hit (target_move hit (Z.send d u.index))
    rfl rfl place fill _ w z ?_
  intro s vs out
  exact (next _ _ _ vs out).trans (ite_eq_left ((Z.enc_eq d t u hit).trans eq))

theorem key_merge [Fintype I] (t : KeyTape P n m q h) (w : (Batch.Pair P × Batch.Pair P) × P.DK) :
    ∑ d, (bit (keyPlay true (Z.useKey d t) w) - bit (keyPlay false (Z.useKey d t) w)) =
    ∑ b, (bit (keyPlay true (Z.keyTest b t) w) - bit (keyPlay false (Z.keyTest b t) w)) := by
  cases hit : target (l*(q+1)) h t.1 with
  | none =>
    have eq (d : I) : keyPlay true (Z.useKey d t) w = keyPlay false (Z.useKey d t) w :=
      key_silent _ _ _ _ _ (fun u e ↦ (by rw [hit] at e; contradiction))
    simp only [eq,sub_self,Finset.sum_const_zero]
    simp [keyPlay,keyTest,hit]
  | some u =>
    let y := OneKey.Meter.challenge (P := P) true w
    apply group_identity (fun d ↦ Z.assigned d u.index t.2.1) (fun b ↦ Z.keyLabel b u.index t y)
    · intro d ne
      rw [Z.key_off ok d t u hit w ne,sub_self]
    · intro b eq
      let d := Z.keyLabel b u.index t y
      have claim : Z.assigned d u.index t.2.1 = b := eq
      have same (z : Bool) : keyPlay z (Z.useKey d t) w = keyPlay z (Z.keyTest b t) w := by
        refine (Z.key_on ok d t u hit (OneKey.Meter.challenge (P := P) z w) ?_).trans ?_
        · rw [claim]; rfl
        rw [claim]
        rfl
      exact congrArg₂ (· - ·) (congrArg bit (same true)) (congrArg bit (same false))
    · intro b ne
      change Z.assigned (Z.keyLabel b u.index t y) u.index t.2.1 ≠ b at ne
      simp only [keyPlay,keyTest,hit]
      rw [Z.label_independent b u.index t w false]
      dsimp only [y] at ne
      rw [ite_eq_right ne,ite_eq_right ne,sub_self]

theorem enc_merge [Fintype I] (t : EncTape P n m q h) (w : P.DK × P.Coins) :
    ∑ d, (bit (encPlay true (Z.useEnc d t) w) - bit (encPlay false (Z.useEnc d t) w)) =
    ∑ b, (bit (encPlay true (Z.encTest b t) w) - bit (encPlay false (Z.encTest b t) w)) := by
  conv_rhs => rw [Fintype.sum_unique]
  cases hit : target (l*(q+1)) h t.1 with
  | none =>
    have eq (d : I) : encPlay true (Z.useEnc d t) w = encPlay false (Z.useEnc d t) w :=
      enc_silent _ _ _ _ _ (fun u e ↦ (by rw [hit] at e; contradiction))
    simp only [eq,sub_self,Finset.sum_const_zero]
    simp [encPlay,encTest,hit,Single.Meter.serve]
  | some u =>
    rw [Finset.sum_eq_single_of_mem (Z.encLabel u.index t) (Finset.mem_univ _) ?_]
    · exact congrArg₂ (· - ·) (congrArg bit (Z.enc_on ok _ t u hit w rfl true))
        (congrArg bit (Z.enc_on ok _ t u hit w rfl false))
    intro d _ ne
    rw [Z.enc_off ok d t u hit w (Ne.symm ne),sub_self]

end Menu

end Intake

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
