module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointBookRecoveryChoice
public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointCheckSwitchActor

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

abbrev users (_ : Nat) := 2
abbrev queries (_ : Nat) := 52
abbrev tosses (_ : Nat) := 1
abbrev widths (n : Nat → Nat) := fun z ↦ n z+1
abbrev size (_ : Nat) := 2

def options : Choices users queries size :=
  fun _ _ _ s ↦
    let b := decide (s = 1)
    ⟨(cut b,Vector.replicate 3 b),8⟩

def number (again : Bool) : Fin 2 := if again then 1 else 0

theorem lower_eq (j z k : Nat) (again : Bool) :
    lower options j z k (number again) = cut again := by cases again <;> rfl

theorem early_eq (j z k : Nat) (again : Bool) :
    early options j z k (number again) = fun _ ↦ again := by
  funext x
  change (Vector.replicate 3 (decide (number again = 1)))[x.val] = again
  rw [Vector.getElem_replicate]
  cases again <;> rfl

theorem small : Budget options := ⟨_,PolyBound.const 8,fun _ _ _ _ _ ↦ le_rfl⟩

def ledger : Private.Window.Book users queries (fun _ ↦ 108) (fun _ ↦ 2) :=
  book (fun _ ↦ Nat.zero_lt_succ _) options

theorem quick : ledger.Fast := fast (PolyBound.const 2) small

abbrev Vote := Bool → Bool → Bool → Bool → Bool
abbrev History (P : Suite) (n : Nat) := List (Response (User 2) P (n+1))

variable {P : Suite} {n : Nat} (flip : Bool) (vote : Vote)

def select (hs : History P n) : Tick Bool :=
  let v := Check.Switch.first hs 18 false
  ⟨flip != v.value,v.steps+2⟩

theorem select_cost (hs : History P n) : (select flip hs).steps = 26 := by
  simp only [select,Check.Switch.first_steps]

def code (P : Suite) (n : Nat) : Program.Code P 2 (n+1) where
  front := start
  extend hs :=
    let b := select flip hs
    ⟨finish b.value,b.steps+36⟩
  test hs :=
    let b := select flip hs
    let i := offset b.value + 1
    let a := Check.Switch.first hs i false
    let c := Check.Switch.first hs (i+1) false
    let d := Check.Switch.first hs (i+2) false
    ⟨vote b.value a.value c.value d.value,b.steps+a.steps+c.steps+d.steps+20⟩

theorem cost : Machine.Limit (code flip vote P n) 53 184 := by
  constructor
  · exact Nat.le_of_ble_eq_true rfl
  · intro hs _
    simp only [code,select_cost]
    decide
  intro hs _
  simp only [code,select_cost,Check.Switch.first_steps,offset]
  split <;> decide

theorem extra (hs : History P n) : ((code flip vote P n).extend hs).value.length ≤ 35 := by
  change (finish (select flip hs).value).length ≤ 35
  cases (select flip hs).value <;> decide

theorem checked (j z k : Nat) {Pk : Nat → Suite} {bits : Nat → Nat} :
    Program.Checked (Pk := Pk) (bits := widths bits) options j z k
      (code flip vote (Pk z) (bits z)) := by
  refine ⟨⟨35,extra flip vote,le_rfl⟩,?_⟩
  intro initial ys _
  let b := (select flip (.inl (.ready initial) :: ys)).value
  refine ⟨number b,?_⟩
  rw [early_eq,lower_eq]
  exact Audit.test_iff.mpr (passed b)

def coin (j : Nat) := decide (j % 2 = 1)

variable (Pk : Nat → Suite) (bits : Nat → Nat)

def program : Program.Plain Pk users (widths bits) tosses :=
  fun z j ↦ ⟨code (coin j.val) vote (Pk z) (bits z),12⟩

def withTags : Program.PublicTags Pk users (widths bits) queries tosses :=
  fun z j ↦ ⟨fun tags ↦ ⟨code (coin j.val != decide (tags 0 = tags 1)) vote
    (Pk z) (bits z),16⟩,2⟩

abbrev plain := Program.original (program vote Pk bits)
abbrev derived := Program.tagged (withTags vote Pk bits)

theorem plain_fast : RawFast queries (plain vote Pk bits) := by
  apply Program.Bounded.fast _ (PolyBound.const 52)
  exact ⟨_,PolyBound.const 184,fun _ _ ↦ ⟨Nat.le_of_ble_eq_true rfl,cost ..⟩⟩

theorem derived_fast : FlexFast (derived vote Pk bits) := by
  apply Program.TagBounded.fast _ (PolyBound.const 52)
  exact ⟨_,PolyBound.const 184,fun _ _ ↦ ⟨Nat.le_of_ble_eq_true rfl,
    fun _ ↦ ⟨Nat.le_of_ble_eq_true rfl,cost ..⟩⟩⟩

theorem raw : Raw options (plain vote Pk bits) := by
  apply Program.raw
  exact fun _ _ _ _ _ ↦ checked ..

theorem flex : Flex options (derived vote Pk bits) := by
  apply Program.flex
  exact fun _ _ _ _ _ _ ↦ checked ..

end Choice

end Recovery

end Rows

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
