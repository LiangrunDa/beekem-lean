module

public import Proofs.BeeKEM.Security.SelectLevelsFoldAxisKeep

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

namespace Static

open Policies.Reach (Solo)
open Share.Paid (constant)
open Folded

namespace LocalTests

open Transfer (meet Classes)
open Transfer.Output (active Sub)
open Shape (High witness)
open Wide.Select.Meter (first_value)

variable {u v : Many.Test m q}

def recorded (m q : Nat → Nat) : Many.Test m q := fun z _ i t ↦
  Native.present (height q z) i t

def free (m q : Nat → Nat) : Many.Test m q := fun z k i t ↦
  Native.present (height q z) i t ∧ Cuts.Full (Varying.positive q z) k i t

theorem observe (u : Many.Test m q) : Sub u (meet u (recorded m q)) :=
  ⟨0,fun _ _ _ _ _ _ _ run hit yes ↦ ⟨yes,Native.present_of_hit run hit⟩⟩

def tag (z k : Nat) (i : Slot (q z)) (t : Transcript (User (m z))) : Fin 2 :=
  if (Conflict.scan (m := m) (q := q) z k i t).value.isSome then 0 else 1

theorem tag_iff {i : Slot (q z)} {t : Transcript (User (m z))}
    (pres : Native.present (height q z) i t) :
    tag (m := m) (q := q) z k i t = 0 ↔ ¬ Cuts.Full (Varying.positive q z) k i t := by
  constructor
  · intro yes
    unfold tag at yes
    split at yes
    · rename_i seen
      obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp seen
      rw [Conflict.scan,first_value] at ha
      have pos := List.find?_some ha
      exact (Conflict.iff_clash.mpr ⟨pres,a,(Conflict.probe_iff pres a).mp pos⟩).2
    contradiction
  intro no
  obtain ⟨a,hit,_⟩ := Conflict.found (m := m) (q := q) (z := z) (k := k) (i := i) (t := t) ⟨pres,no⟩
  simp only [tag,hit,Option.isSome_some,↓reduceIte]

variable (pm : PolyBound m) (pq : PolyBound q)

def groups : Grouping m q where
  size _ := 2
  poly := PolyBound.const 2
  part := tag (m := m) (q := q)
  code z k := ⟨fun i t ↦ ⟨tag (m := m) (q := q) z k i t,
    ((Conflict.groups pm pq).code z k |>.run i t).steps + 1⟩,fun _ _ ↦ rfl⟩
  time := by
    obtain ⟨p,poly,cost⟩ := (Conflict.groups pm pq).time
    exact ⟨_,poly.add (PolyBound.const 1),fun z k pos i t len views ↦
      Nat.add_le_add_right (cost z k pos i t len views) 1⟩

def branch (j : Pinned.Choice (groups pm pq)) : Many.Test m q := fun z k i t ↦
  Native.present (height q z) i t ∧
    ((j z).val = 0 ↔ ¬ Cuts.Full (Varying.positive q z) k i t)

def split : Classes (recorded m q) where
  groups := groups pm pq
  part := branch pm pq
  sound := by
    intro j z k _ _ i t _ _ pres eq
    refine ⟨pres,?_⟩
    rw [← eq]
    exact (Fin.val_inj (a := tag (m := m) (q := q) z k i t) (b := 0)).trans (tag_iff pres)

def counts : Classes (free m q) where
  groups := Shape.groups pm pq
  part j := witness (Shape.always (Shape.decode pm pq j))
  sound := by
    intro j z k _ _ i t _ _ yes eq
    change Shape.encode (m z) (q z)
      (Shape.tuple (Cuts.read (Varying.positive q z) k i t).value) = j z at eq
    rw [Native.Pricing.read _ yes.1] at eq
    exact ⟨yes.1,yes.2,congrArg some ((Shape.encode (m z) (q z)).eq_symm_apply.mpr eq)⟩

end LocalTests

end Static

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
