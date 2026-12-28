module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointBookCounterLocalBoard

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

namespace Local

open Private.Window
open Sampling (Setup)
open Private (Original Tagged rawPlayer flexPlayer count protocol)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat}
    {σ : Nat → Type} {hh : ∀ z, 0 < h z} {S : Setup P bits}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {X : Nat → Derived.Actors P bits m q} {A : Original P bits m σ r}
    {T : Tagged P bits m q σ r}

variable {L : Nat → Nat} {pos : ∀ z, 0 < L z} {F : Flags m q} {R : Programs F}
    {E : Options.Choices m L} {C : Plans m q}

def book (pos : ∀ z, 0 < L z) (E : Options.Choices m L) {F : Flags m q} (R : Programs F) :=
  Options.assemble pos (fun z ↦ Nat.succ_pos (q z+1)) (Options.compiled q E) R

theorem fast (pm : PolyBound m) (budget : Options.Budget E) (ready : Timely R) :
    (book pos E R).Fast :=
  Options.assemble_fast (Options.ready q pm budget) ready

def Policy (r : Nat → Nat) (E : Options.Choices m L) (F : Flags m q)
    (X : Nat → Derived.Actors P bits m q) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ (j : Fin (count r z)) tags,
    Board.Covers (F j.val z k) (Options.marks E j.val z k) (X j.val z tags)

theorem Policy.all (ok : Policy r E F X) : (book pos E R).All hh S f r X := by
  refine Options.assemble_all ?_
  intro z k hk le j ω
  exact Board.Covers.last (protocol S hh m q z) (f z) k (fun _ ↦ false) ω k (pos z)
    (ok z k hk le j (Derived.tags ω.1))

def Raw (E : Options.Choices m L) (F : Flags m q) (A : Original P bits m σ r) :=
  Policy r E F (fun j z _ ↦ rawPlayer q A j z)

def Flex (E : Options.Choices m L) (F : Flags m q) (T : Tagged P bits m q σ r) :=
  Policy r E F (flexPlayer T)

theorem Raw.all (ok : Raw E F A) : (book pos E R).RawAll hh S r A := Policy.all ok
theorem Flex.all (ok : Flex E F T) : (book pos E R).FlexAll hh S r T := Policy.all ok

theorem Raw.counter (ok : Raw E (flags C) A) : (Counter.book pos E C).RawAll hh S r A :=
  Raw.all (R := programs C) ok

theorem Flex.counter (ok : Flex E (flags C) T) : (Counter.book pos E C).FlexAll hh S r T :=
  Flex.all (R := programs C) ok

theorem singleton {E₀ : Seeds m} (ok : ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ (j : Fin (count r z)) tags,
    Allowed (F j.val z k) (marks E₀ j.val z k) (X j.val z tags)) :
    (build E₀ R).All hh S f r X := by
  intro z k hk le j ω
  exact Allowed.last (protocol S hh m q z) (f z) k (fun _ ↦ false) ω k
    (ok z k hk le j (Derived.tags ω.1))

end Local

end Counter

end Rows

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
