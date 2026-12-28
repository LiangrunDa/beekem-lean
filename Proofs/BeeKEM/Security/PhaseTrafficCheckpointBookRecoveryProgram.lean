module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointBookRecoveryQuick
public import Proofs.BeeKEM.Security.LiveBroadcastCommonMachine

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

namespace Program

open Check.Paths (Path)
open Live.Wave
open Growing.RepeatedRecovery.Broadcast.CommonRound
open Wide.Select.Meter (Actor)
open Private (Original Tagged RawFast FlexFast DrawCode rawPlayer flexPlayer count)

abbrev Code (P : Suite) (m n : Nat) := Machine.Routine (User m) (Response (User m) P n)

variable {U : Type} {P : Suite} {n m q : Nat} {C : Code P m n}

theorem responses {pre rs : List (Request U)}
    {tail : Tail U P n} {hs : List (Response U P n)} {b : Bool}
    (path : Path (perform tail pre hs) rs b) :
    ∃ ys, ys.length = pre.length ∧ ∃ rest,
      rs = pre ++ rest ∧ Path (tail (hs ++ ys)) rest b := by
  induction pre generalizing hs rs with
  | nil =>
    exact ⟨[],rfl,rs,rfl,by simpa only [List.append_nil,perform] using path⟩
  | cons req pre ih =>
    rw [perform] at path
    cases path with
    | ask y next =>
      obtain ⟨ys,n,rest,rfl,h⟩ := ih next
      exact ⟨y :: ys,congrArg Nat.succ n,rest,rfl,by simpa using h⟩

def Limited (C : Code P m n) (q : Nat) : Prop :=
  ∃ cap, (∀ hs, (C.extend hs).value.length ≤ cap) ∧ C.front.length + cap ≤ q+1

theorem requests {hello : Response (User m) P n} {rs : List (Request (User m))} {b : Bool}
    (budget : Limited C q)
    (path : Path ((Machine.code C).player (q+1) hello) rs b) :
    ∃ ys : List (Response (User m) P n), ys.length = C.front.length ∧
      rs = C.front ++ (C.extend (hello :: ys)).value := by
  obtain ⟨d,cap,room⟩ := budget
  rw [Machine.compiled C cap room] at path
  obtain ⟨ys,len,rest,eq,h⟩ := responses (hs := [hello]) (pre := C.front)
    (tail := Machine.finish C) path
  obtain ⟨_,ls,rfl,last⟩ := Check.Paths.performed (front := (C.extend (hello :: ys)).value)
    (hist := hello :: ys) (tail := fun hs ↦ .stop (C.test hs).value) h
  cases last
  exact ⟨ys,len,by simpa only [List.append_nil] using eq⟩

section Family

variable {Pk : Nat → Suite} {bits users slots r L : Nat → Nat}

abbrev states (P : Nat → Suite) (m n : Nat → Nat) :=
  fun z ↦ Machine.State (User (m z)) (Response (User (m z)) (P z) (n z))

abbrev Plain (P : Nat → Suite) (m n r : Nat → Nat) :=
  DrawCode r (fun z ↦ Code (P z) (m z) (n z))

abbrev PublicTags (P : Nat → Suite) (m n q r : Nat → Nat) :=
  DrawCode r (fun z ↦ (Wide.Slot (q z) → (P z).PK) → Tick (Code (P z) (m z) (n z)))

def original (A : Plain Pk users bits r) :
    Original Pk bits users (states Pk users bits) r :=
  fun z i ↦ ⟨Machine.code (A z i).value,(A z i).steps+1⟩

def tagged (T : PublicTags Pk users bits slots r) :
    Tagged Pk bits users slots (states Pk users bits) r :=
  fun z i ↦
    let t := T z i
    ⟨fun x ↦ ⟨Machine.code (t.value x).value,(t.value x).steps+1⟩,t.steps+1⟩

variable {A : Plain Pk users bits r} {T : PublicTags Pk users bits slots r}
    {E : Choices users slots L}

def Bounded (q : Nat → Nat) (A : Plain Pk users bits r) : Prop :=
  ∃ u, PolyBound u ∧ ∀ z j, (A z j).steps ≤ u z ∧
    Machine.Limit (A z j).value (q z+1) (u z)

def TagBounded (T : PublicTags Pk users bits slots r) : Prop :=
  ∃ u, PolyBound u ∧ ∀ z j, (T z j).steps ≤ u z ∧ ∀ tags,
    ((T z j).value tags).steps ≤ u z ∧
    Machine.Limit ((T z j).value tags).value (slots z+1) (u z)

theorem Bounded.fast (ok : Bounded slots A) (poly : PolyBound slots) :
    RawFast slots (original A) := by
  obtain ⟨u,p,run⟩ := ok
  exact ⟨⟨_,p.add (PolyBound.const 1),fun z j ↦ Nat.succ_le_succ (run z j).1⟩,_,
    ((poly.add (PolyBound.const 1)).add p).add (PolyBound.const 10),
    fun z j ↦ Machine.within _ (run z j).2⟩

theorem TagBounded.fast (ok : TagBounded T) (poly : PolyBound slots) :
    FlexFast (tagged T) := by
  obtain ⟨u,p,run⟩ := ok
  refine ⟨⟨_,p.add (PolyBound.const 1),fun z j ↦ Nat.succ_le_succ (run z j).1⟩,_,
    ((poly.add (PolyBound.const 1)).add p).add (PolyBound.const 10),?_⟩
  intro z j tags
  obtain ⟨cheap,exec⟩ := (run z j).2 tags
  exact ⟨show ((T z j).value tags).steps+1 ≤ slots z+1+u z+10 by omega,
    Machine.within _ exec⟩

def Checked (E : Choices users slots L) (j z k : Nat)
    (C : Code (Pk z) (users z) (bits z)) : Prop :=
  Limited C (slots z) ∧
  ∀ initial ys, ys.length = C.front.length →
    ∃ s, Audit.test (lower E j z k s) (early E j z k s)
      (Quick.run none (C.front ++ (C.extend (.inl (.ready initial) :: ys)).value)) = true

theorem Checked.path {j z k : Nat} {B : Code (Pk z) (users z) (bits z)}
    (ok : Checked E j z k B) (initial rs b)
    (p : Path ((Machine.code B).player (slots z+1) (.inl (.ready initial))) rs b) :
    ∃ s, AtCut (lower E j z k s) (early E j z k s) (Check.Eval.run none rs) := by
  obtain ⟨ys,len,rfl⟩ := requests ok.1 p
  obtain ⟨s,good⟩ := ok.2 initial ys len
  rw [Quick.run_eq] at good
  exact ⟨s,Audit.test_iff.mp good⟩

theorem raw
    (ok : ∀ z k, 1 ≤ k → k ≤ slots z+2 → ∀ j, Checked E j.val z k (A z j).value) :
    Raw E (original A) := by
  intro z k hk le j _ initial rs b path
  change Path ((Private.fix (original A) j.val z).player (slots z+1) _) rs b at path
  rw [Private.fix_eq] at path
  exact (ok z k hk le j).path initial rs b path

theorem flex
    (ok : ∀ z k, 1 ≤ k → k ≤ slots z+2 → ∀ j tags,
      Checked E j.val z k ((T z j).value tags).value) :
    Flex E (tagged T) := by
  intro z k hk le j tags initial rs b path
  change Path (((Private.fix (tagged T) j.val z) tags).value.player (slots z+1) _) rs b at path
  rw [Private.fix_eq] at path
  exact (ok z k hk le j tags).path initial rs b path

end Family
end Program

end Recovery

end Rows

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
