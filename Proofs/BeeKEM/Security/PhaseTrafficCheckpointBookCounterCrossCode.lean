module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointBookCounterCross
public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointBookRecoveryProgram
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

namespace Counter

namespace Cross

open Live.Wave
open Growing.RepeatedRecovery.Broadcast.CommonRound
open Wide.Select.Meter (Actor)
open Private (Original Tagged RawFast FlexFast DrawCode rawPlayer flexPlayer count)

open Recovery

abbrev users (_ : Nat) := 1
abbrev queries (_ : Nat) := 29
abbrev tosses (_ : Nat) := 1
abbrev widths (n : Nat → Nat) := fun z ↦ n z+1
abbrev size (_ : Nat) := 1

def options : Options.Choices users size := fun _ _ _ _ ↦ ⟨Vector.replicate 2 true,2⟩
def ends : Pinned.Ends queries size := fun _ _ _ _ ↦ ⟨11,1⟩
def rules : Plans users queries := Counter.fixed (fun _ _ ↦ plan)
def ledger := Counter.pinned (fun _ ↦ Nat.zero_lt_succ _) options rules ends

theorem quick : ledger.Fast :=
  pinned_fast (PolyBound.const 1) (PolyBound.const 29)
    ⟨_,PolyBound.const 2,fun _ _ _ _ _ ↦ le_rfl⟩ (fixed_cheap (PolyBound.const 1) _)
    ⟨_,PolyBound.const 1,fun _ _ _ _ _ ↦ le_rfl⟩

theorem covered (j z k : Nat) (more : Bool) :
    Includes options rules (some ends) j z k (sample more) := by
  refine ⟨0,?_,?_⟩
  · have same : Options.marks options j z k 0 = fun _ ↦ true := by
      funext x
      change (Vector.replicate 2 true)[x.val] = true
      rw [Vector.getElem_replicate]
    rw [same]
    exact stages more
  rintro _ h
  cases h
  exact pinned more

abbrev Vote := Bool → Bool → Bool → Bool
abbrev History (P : Suite) (n : Nat) := List (Response (User 1) P (n+1))

variable {P : Suite} {n : Nat} (flip : Bool) (vote : Vote)

def peek (hs : History P n) (j : Nat) (base : Bool) : Tick Bool :=
  match hs[j]? with
  | some (.inr (some v)) => ⟨v 0,j+6⟩
  | _ => ⟨base,j+6⟩

theorem peek_steps (hs : History P n) (j : Nat) (base : Bool) :
    (peek hs j base).steps = j+6 := by
  unfold peek
  split <;> rfl

def select (hs : History P n) : Tick Bool :=
  let v := peek hs 12 false
  ⟨flip != v.value,v.steps+2⟩

theorem select_cost (hs : History P n) : (select flip hs).steps = 20 := by
  simp only [select,peek_steps]

def code (P : Suite) (n : Nat) : Recovery.Program.Code P 1 (n+1) where
  front := start
  extend hs :=
    let b := select flip hs
    ⟨finish b.value,b.steps+19⟩
  test hs :=
    let b := select flip hs
    let i := offset b.value + 1
    let a := peek hs i false
    let c := peek hs (i+1) false
    ⟨vote b.value a.value c.value,b.steps+a.steps+c.steps+12⟩

theorem cost : Machine.Limit (code flip vote P n) 30 96 := by
  constructor
  · exact Nat.le_of_ble_eq_true rfl
  · intro hs _
    simp only [code,select_cost]
    decide
  intro hs _
  simp only [code,select_cost,peek_steps,offset]
  split <;> decide

theorem length (hs : History P n) : ((code flip vote P n).extend hs).value.length ≤ 18 := by
  change (finish (select flip hs).value).length ≤ 18
  cases (select flip hs).value <;> decide

def coin (j : Nat) := decide (j % 2 = 1)

variable (Pk : Nat → Suite) (bits : Nat → Nat)

def program : Recovery.Program.Plain Pk users (widths bits) tosses :=
  fun z j ↦ ⟨code (coin j.val) vote (Pk z) (bits z),12⟩

def withTags : Recovery.Program.PublicTags Pk users (widths bits) queries tosses :=
  fun z j ↦ ⟨fun tags ↦ ⟨code (coin j.val != decide (tags 0 = tags 1)) vote
    (Pk z) (bits z),16⟩,2⟩

abbrev plain := Recovery.Program.original (program vote Pk bits)
abbrev derived := Recovery.Program.tagged (withTags vote Pk bits)

theorem plain_fast : RawFast queries (plain vote Pk bits) := by
  apply Recovery.Program.Bounded.fast _ (PolyBound.const 29)
  exact ⟨_,PolyBound.const 96,fun _ _ ↦ ⟨Nat.le_of_ble_eq_true rfl,cost ..⟩⟩

theorem derived_fast : FlexFast (derived vote Pk bits) := by
  apply Recovery.Program.TagBounded.fast _ (PolyBound.const 29)
  exact ⟨_,PolyBound.const 96,fun _ _ ↦ ⟨Nat.le_of_ble_eq_true rfl,
    fun _ ↦ ⟨Nat.le_of_ble_eq_true rfl,cost ..⟩⟩⟩

theorem path {P : Suite} {n : Nat} {vote : Vote} {flip b : Bool}
    {rs : List (Request (User 1))} {hello : Response (User 1) P (n+1)}
    (ok : Check.Paths.Path ((Machine.code (code flip vote P n)).player 30 hello) rs b) :
    ∃ more, rs = requests more := by
  have lim : Recovery.Program.Limited (code flip vote P n) 29 := ⟨18,length flip vote,le_rfl⟩
  obtain ⟨ys,_,eq⟩ := Recovery.Program.requests lim ok
  exact ⟨(select flip (hello :: ys)).value,eq⟩

variable (vote : Vote) (P : Nat → Suite) (n : Nat → Nat)

theorem raw : Counter.Raw options rules (some ends) (plain vote P n) := by
  intro z k _ _ j _ initial rs b ok
  change Check.Paths.Path ((Private.fix (plain vote P n) j.val z).player 30 _) rs b at ok
  rw [Private.fix_eq] at ok
  obtain ⟨more,rfl⟩ := path (n := n z) (vote := vote) (flip := coin j.val) ok
  exact covered j.val z k more

theorem flex : Counter.Flex options rules (some ends) (derived vote P n) := by
  intro z k _ _ j tags initial rs b ok
  change Check.Paths.Path (((Private.fix (derived vote P n) j.val z) tags).value.player 30 _) rs b at ok
  rw [Private.fix_eq] at ok
  obtain ⟨more,rfl⟩ := path (n := n z) (vote := vote)
    (flip := coin j.val != decide (tags 0 = tags 1)) ok
  exact covered j.val z k more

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
    (room : ∀ z, Nat.clog 2 31 < h z) (ok : S.Fast)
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
  ledger.raw_all hh S (plain vote P n) room ok (PolyBound.const 1) (PolyBound.const 29)
    ph (PolyBound.const 1) pu (PolyBound.const 1) quick correct hk se out
    (plain_fast vote P n) (raw vote P n).fixed

theorem flex_secure
    (hk : RandomBits.Unary.HKR S.S S.T queries (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Tagged.sharedClass S.T T)))
    (se : RandomBits.Unary.CPA S.S S.T queries (Atomic.length P (widths n))
      (RandomBits.Tagged.encryptionClass S.T T)) :
    FlexSecure hh S (derived vote P n) :=
  ledger.flex_all hh S (derived vote P n) room ok (PolyBound.const 1) (PolyBound.const 29)
    ph (PolyBound.const 1) pu (PolyBound.const 1) quick correct hk se
    (derived_fast vote P n) (flex vote P n).fixed

end Cross

end Counter

end Rows

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
