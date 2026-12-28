module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointBookCounterPinned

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

open Private.Window
open Sampling (Setup)
open Private (Original Tagged rawPlayer flexPlayer count protocol)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat}
    {σ : Nat → Type} {hh : ∀ z, 0 < h z} {S : Setup P bits}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {X : Nat → Derived.Actors P bits m q} {A : Original P bits m σ r}
    {T : Tagged P bits m q σ r}

open Recovery.Quick (run run_eq)
variable {L : Nat → Nat}

def book (pos : ∀ z, 0 < L z) (E : Options.Choices m L) (C : Plans m q) :=
  Options.assemble pos (fun z ↦ Nat.succ_pos (q z+1)) (Options.compiled q E) (programs C)

def pinned (pos : ∀ z, 0 < L z) (E : Options.Choices m L) (C : Plans m q) (V : Pinned.Ends q L) :=
  Pinned.book E V (programs C) pos

variable {pos : ∀ z, 0 < L z} {E : Options.Choices m L} {C : Plans m q} {V : Pinned.Ends q L}
    {opt : Option (Pinned.Ends q L)}

theorem fast (pm : PolyBound m) (pq : PolyBound q) (init : Options.Budget E)
    (cheap : Cheap C) : (book pos E C).Fast :=
  Options.assemble_fast (Options.ready q pm init) (timely pm pq cheap)

theorem pinned_fast (pm : PolyBound m) (pq : PolyBound q) (init : Options.Budget E)
    (cheap : Cheap C) (ends : Pinned.Limit V) : (pinned pos E C V).Fast :=
  Pinned.fast pm init ends (timely pm pq cheap)

def Includes (E : Options.Choices m L) (C : Plans m q) (opt : Option (Pinned.Ends q L))
    (j z k : Nat) (t : Trace (m z)) : Prop :=
  ∃ s, Stages (C j z k).value (Options.marks E j z k s) t ∧
    ∀ V, opt = some V → Pinned.End (V j z k s).value t.log

def Runs (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (r : Nat → Nat) (E : Options.Choices m L) (C : Plans m q) (opt : Option (Pinned.Ends q L))
    (X : Nat → Derived.Actors P bits m q) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ (j : Fin (count r z)) ω,
    Includes E C opt j.val z k (Learning.Joint.run k (protocol S hh m q z) (f z) (X j.val z) ω false)

theorem Runs.all (ok : Runs hh S f r E C none X) :
    (book pos E C).All hh S f r X := by
  refine Options.assemble_all ?_
  intro z k hk le j ω
  obtain ⟨s,seen,_⟩ := ok z k hk le j ω
  exact ⟨s,Stages.last (protocol S hh m q z) (f z) k ω
    (fun _ ↦ false) (X j.val z (Derived.tags ω.1)) k seen⟩

theorem Runs.fixed (ok : Runs hh S f r E C (some V) X) :
    (pinned pos E C V).All hh S f r X := by
  refine Pinned.all ?_
  intro z k hk le j ω
  obtain ⟨s,seen,keep⟩ := ok z k hk le j ω
  let D := protocol S hh m q z
  let Y := X j.val z (Derived.tags ω.1)
  let w := fun _ : Nat ↦ false
  exact ⟨s,Pinned.last D (f z) k ω w Y k (seen.schedule
    (Learning.Replayed.derived D (f z) Y k w ω.1 ω.2)
    (Truth.derived D (f z) Y k w ω) (Opening.chronology D (f z) Y k w ω)) (keep V rfl)⟩

def Policy (r : Nat → Nat) (E : Options.Choices m L) (C : Plans m q)
    (opt : Option (Pinned.Ends q L)) (X : Nat → Derived.Actors P bits m q) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ (j : Fin (count r z)) tags initial rs b,
    Check.Paths.Path (X j.val z tags (.inl (.ready initial))) rs b →
      Includes E C opt j.val z k (run none rs)

theorem Policy.runs (ok : Policy r E C opt X) : Runs hh S f r E C opt X := by
  intro z k hk le j ω
  let D := protocol S hh m q z
  let Y := X j.val z (Derived.tags ω.1)
  obtain ⟨rs,b,path,eq⟩ := Check.Paths.run D (f z) k ω.1 ω.2 (fun _ ↦ false) Y
  have yes := ok z k hk le j _ _ _ _ path
  change Includes E C opt j.val z k (Public.visible ((D.derived (f z)).game.run Y k
    (fun _ ↦ false) (ω.1,ω.2)))
  rw [eq,← run_eq]
  exact yes

def Raw (E : Options.Choices m L) (C : Plans m q) (opt : Option (Pinned.Ends q L))
    (A : Original P bits m σ r) : Prop :=
  Policy r E C opt (fun j z _ ↦ rawPlayer q A j z)

def Flex (E : Options.Choices m L) (C : Plans m q) (opt : Option (Pinned.Ends q L))
    (T : Tagged P bits m q σ r) : Prop :=
  Policy r E C opt (flexPlayer T)

theorem Raw.all (ok : Raw E C none A) : (book pos E C).RawAll hh S r A := (Policy.runs ok).all
theorem Flex.all (ok : Flex E C none T) : (book pos E C).FlexAll hh S r T := (Policy.runs ok).all

theorem Raw.fixed (ok : Raw E C (some V) A) : (pinned pos E C V).RawAll hh S r A :=
  (Policy.runs ok).fixed
theorem Flex.fixed (ok : Flex E C (some V) T) : (pinned pos E C V).FlexAll hh S r T :=
  (Policy.runs ok).fixed

end Counter

end Rows

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
