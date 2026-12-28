module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointBookRecoveryFixedFamily
public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointBookRecoveryChoiceCode
public import Proofs.BeeKEM.Security.PhasePrivateWindowBookMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints

open ClockRows
open ClockRows.Names (label Stable Codes Fast Steady)
open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Serial throughRow)
open Learning.BatchFit.Prune
open Learning.HeldOut (Trace)
open Cost (Tick ViewBound)
open ScanRows.Intervals.Breaks (Truth)

namespace Rows

open Check (preMark)
open Pack (Online)
open Pack.Meter (Routine)

namespace Recovery

namespace Choice

open Live.Wave
open Growing.RepeatedRecovery.Broadcast.CommonRound
open Wide.Select.Meter (Actor)
open Private (Original Tagged RawFast FlexFast DrawCode rawPlayer flexPlayer count)

namespace Compact

def hi (again : Bool) : Wide.Slot 52 := if again then 15 else 8

def ends : Fixed.Ends queries size :=
  fun _ _ _ s ↦ ⟨hi (decide (s = 1)),4⟩

theorem cheap : Fixed.Limit ends :=
  ⟨_,PolyBound.const 4,fun _ _ _ _ _ ↦ le_rfl⟩

def ledger := Fixed.book options ends (fun _ ↦ Nat.zero_lt_succ _)

theorem fast : ledger.Fast := Fixed.fast (PolyBound.const 2) small cheap

set_option maxRecDepth 7000 in
set_option maxHeartbeats 3000000 in
theorem anchor (again : Bool) : Fixed.Anchor (hi again) (sample again).log := by
  apply Fixed.tested (d := offset again + 3)
  simp only [Fixed.test,Cost.check,Cost.relevant,← Check.Eval.ids_eq]
  cases again <;> decide +kernel

theorem covered (j z k : Nat) (again : Bool) :
    Fixed.Includes options ends j z k (sample again) := by
  refine ⟨number again,?_⟩
  have end_eq : (ends j z k (number again)).value = hi again := by cases again <;> rfl
  rw [lower_eq,early_eq,end_eq]
  exact ⟨passed again,anchor again⟩

theorem path {P : Suite} {n : Nat} {vote : Vote} {flip b : Bool}
    {rs : List (Request (User 2))} {hello : Response (User 2) P (n+1)}
    (ok : Check.Paths.Path ((Machine.code (code flip vote P n)).player 53 hello) rs b) :
    ∃ again, rs = requests again := by
  have lim : Program.Limited (code flip vote P n) 52 := ⟨35,extra flip vote,le_rfl⟩
  obtain ⟨ys,_,eq⟩ := Program.requests lim ok
  exact ⟨(select flip (hello :: ys)).value,eq⟩

variable (vote : Vote) (P : Nat → Suite) (n : Nat → Nat)

theorem raw : Fixed.Raw options ends (plain vote P n) := by
  intro z k _ _ j _ initial rs b ok
  change Check.Paths.Path ((Private.fix (plain vote P n) j.val z).player 53 _) rs b at ok
  rw [Private.fix_eq] at ok
  obtain ⟨again,rfl⟩ := path (n := n z) (vote := vote) (flip := coin j.val) ok
  exact covered j.val z k again

theorem flex : Fixed.Flex options ends (derived vote P n) := by
  intro z k _ _ j tags initial rs b ok
  change Check.Paths.Path (((Private.fix (derived vote P n) j.val z) tags).value.player 53 _) rs b at ok
  rw [Private.fix_eq] at ok
  obtain ⟨again,rfl⟩ := path (n := n z) (vote := vote)
    (flip := coin j.val != decide (tags 0 = tags 1)) ok
  exact covered j.val z k again

open MeasureTheory Oracle Private.Window
open Private (RawSecure FlexSecure)
open Sampling (Setup)

variable {P : Nat → Suite} {h n unit : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (hh : ∀ z, 0 < h z) (S : Setup P (widths n)) (vote : Vote)
    (room : ∀ z, Nat.clog 2 54 < h z) (ok : S.Fast)
    (ph : PolyBound h) (pu : PolyBound unit) (correct : Negligible S.error)
include room ok ph pu correct

local notation "R" => Book.raw ledger hh S (Last.plainOnly queries (plain vote P n)) unit
local notation "T" => Book.flex ledger hh S (Last.tagOnly (derived vote P n)) unit

theorem raw_secure
    (hk : RandomBits.Unary.HKR S.S S.T queries (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Original.sharedClass S.T R)))
    (se : RandomBits.Unary.CPA S.S S.T queries (Atomic.length P (widths n))
      (RandomBits.Original.encryptionClass S.T R))
    (out : RandomBits.Unary.Root S.S S.T queries S.e (RandomBits.Original.publicClass S.T R)) :
    RawSecure hh S (plain vote P n) queries :=
  ledger.raw_all hh S (plain vote P n) room ok (PolyBound.const 2) (PolyBound.const 52)
    ph (PolyBound.const 1) pu (PolyBound.const 2) fast correct hk se out
    (plain_fast vote P n) (raw vote P n).all

theorem flex_secure
    (hk : RandomBits.Unary.HKR S.S S.T queries (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Tagged.sharedClass S.T T)))
    (se : RandomBits.Unary.CPA S.S S.T queries (Atomic.length P (widths n))
      (RandomBits.Tagged.encryptionClass S.T T)) :
    FlexSecure hh S (derived vote P n) :=
  ledger.flex_all hh S (derived vote P n) room ok (PolyBound.const 2) (PolyBound.const 52)
    ph (PolyBound.const 1) pu (PolyBound.const 2) fast correct hk se
    (derived_fast vote P n) (flex vote P n).all

end Compact

end Choice

end Recovery

end Rows

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
