module

public import Proofs.BeeKEM.PPT.Frontier.GroupedNames

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Live.Wide.Select.Levels.Online
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc)
open Phase.Private (flexPlayer totalFlex)
open Phase.Private.Window

namespace Grouped

variable {M Q h k : Nat} {hh : 0 < h} {i : Wide.Slot Q} {t : Transcript (User M)}
open TracePlan (roster chosen required)
open Exposure (wallet)
open ScreenLog (masked)
open Neighborhood (Coord)
open Finset Classical

def Initial (k : Nat) (i : Wide.Slot Q) (t : Transcript (User M)) (n : Nat) : Prop :=
  ∃ x : User M, x.val = n ∧ Sum.inl x ∈ roster i t ∧ x ∈ LeafChoice.blocked k t

variable (run : Replay.RealLog Q hh k t) (hit : Screen.Accept k i.val t)
include run hit

theorem initial_iff (now : chosen (required hh i t) = roster i t) (n : Nat) :
    Conflict hh k i t n ↔ Initial k i t n := by
  rw [Conflict,now]
  constructor
  · rintro ⟨x,rfl,s,ask,a,on,held⟩
    cases a with
    | inl y =>
      obtain ⟨rfl,lt⟩ := Exposure.initial_mem.mp held
      exact ⟨_,rfl,on,not_not.mp fun no ↦
        lt.not_ge (TracePlan.not_blocked.mp no s ask)⟩
    | inr j =>
      exact (Accounting.row_safe run hit on (Exposure.mem_revealed.mpr ⟨_,_,ask,held⟩)).elim
  rintro ⟨x,rfl,on,blocked⟩
  have late := mt (TracePlan.not_blocked (k := k) (t := t) (b := x)).mpr
    (not_not.mpr blocked)
  push Not at late
  obtain ⟨s,ask,lt⟩ := late
  exact ⟨x,rfl,s,ask,.inl x,on,Exposure.initial_mem.mpr ⟨rfl,lt⟩⟩

theorem initial_size : (roster i t).toLeft.card ≤ M := by
  have high : (roster i t).card ≤ M + 1 :=
    Finset.card_image_le.trans (TracePlan.members_le i t)
  have pos : 0 < (roster i t).toRight.card := Finset.card_pos.mpr
    ⟨i,Finset.mem_toRight.mpr (Subview.self_roster run hit.2.2)⟩
  rw [← Finset.card_toLeft_add_card_toRight] at high
  omega

theorem initial_unique (few : M ≤ 1) {n l : Nat} (one : Initial k i t n)
    (two : Initial k i t l) : n = l := by
  obtain ⟨x,rfl,hx,_⟩ := one
  obtain ⟨y,rfl,hy,_⟩ := two
  exact congrArg Fin.val (card_le_one.mp ((initial_size run hit).trans few) x
    (mem_toLeft.mpr hx) y (mem_toLeft.mpr hy))

theorem duo_mem (lo : 1 ≤ k) (few : M ≤ 1) (R : Finset Nat) {n : Nat} :
    n ∈ domain hh user R k i t ↔ n ∈ R ∧ ¬ Initial k i t n := by
  rw [domain,mem_filter,by_name lo (run.ready hit),
    initial_iff run hit (run.duo_roster few hit.2.2)]

end Grouped

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
