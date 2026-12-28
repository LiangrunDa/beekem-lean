module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPositionSlot

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

open Varying (height poly_height)
open Registration
open Phase.Private.Binary.Universal (freeze freeze_raw freeze_flex)
open Phase.Private.Window.Sampler.Bucket (half)
open Family.Policies

variable {r : Nat → Nat}

open Pinned (Schedule)
open Pinned.Ancestry (Tokens)
open Spot (component variation Score Additive)
open FinalTests (event)

open Forecast (expanded longer upper)
open Storage (Screens)
open Agreement

namespace ByRequest

open Phase.Private.Window
open Cost (Tick ViewBound scanBound scan_poly)
open Survives.Position (record)
open Survives.Focus (atSlot)
open Padded.Direct.Multiple (FlexTest RawTest)

variable {s : Schedule q} {B : Policies.Rules m q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

abbrev Test (m q : Nat → Nat) :=
  ∀ z, Nat → Slot (q z) → Slot (q z) → Transcript (User (m z)) → Prop

structure Check (m q : Nat → Nat) where
  bad : Test m q
  run : ∀ z, Nat → Slot (q z) → Transcript (User (m z)) → Tick Bool
  eval : ∀ z k p t, (run z k p t).value = true ↔
    ∀ i : Slot (q z), Screen.Marked i.val t → ¬ bad z k p i t
  cheap : ∃ u, PolyBound u ∧ ∀ z k, 1 ≤ k → ∀ p t,
    t.log.length ≤ q z+1 → ViewBound t.log (q z+1) → (run z k p t).steps ≤ u z

def whole (u : Test m q) (z k : Nat) (t : Transcript (User (m z))) :=
  ∀ (p i : Slot (q z)), Screen.Marked i.val (record p.val t) → ¬ u z k p i (record p.val t)

theorem moves (u : Test m q) {t v : Transcript (User (m z))}
    (sim : Storage.Many.Follows t v) (yes : whole u z k t) : whole u z k v := by
  intro p i mark
  have same := Survives.Position.match_record sim mark
  rw [← same] at mark ⊢
  exact yes p i mark

def condition (pq : PolyBound q) (C : Check m q) : Transfer.Condition m q where
  rule z k := ⟨whole C.bad z k,fun sim yes ↦ moves _ sim yes⟩
  test := ⟨fun z k t ↦ Cost.every (List.finRange (q z+1)) fun p ↦
    let a := C.run z k p (record p.val t)
    ⟨a.value,scanBound t.log.length 8 + a.steps + 6⟩,by
      obtain ⟨u,pu,fee⟩ := C.cheap
      let n := pq.add (PolyBound.const 1)
      refine ⟨_,scan_poly n (((scan_poly n (PolyBound.const 8)).add pu).add (PolyBound.const 6)),?_⟩
      intro z k pos t len views
      exact Cost.every_steps List.length_finRange.le fun p _ ↦ Nat.add_le_add_right
        (Nat.add_le_add (Cost.scan_mono len le_rfl)
          (fee z k pos p _ ((Survives.Position.length p.val t).trans_le len)
            (Survives.Position.views _ views))) 6⟩
  eval z k t := by
    simp only [Cost.every_true,List.mem_finRange,forall_const,C.eval,whole]

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
