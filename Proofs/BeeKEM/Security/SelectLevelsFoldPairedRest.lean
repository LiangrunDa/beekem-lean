module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPairedHigh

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

namespace Share

open Concentration Finset
open Attention (Law mass)
open Policies.Reach (Solo Entry Pool budget budget_poly)

open Folded
open Cuts (Full price)
open Separator

namespace Paid

variable {W : Law m} {u : Event m q}

abbrev Extra (m q : Nat → Nat) := Nat → Policies.Rules m q

variable (pm : PolyBound m) (pq : PolyBound q)

theorem power (b : Nat) : PolyBound (fun z : Nat ↦ z^b) := ⟨b,0,fun _ _ ↦ le_rfl⟩

noncomputable def enlarged (W : Law m) (E : Extra m q) (b : Nat) :=
  join (book W pq b) (join (menu pm pq (power b)) (E b))

def remainder (W : Law m) (E : Extra m q) (R : Nat → Nat) : Event m q :=
  fun z ↦ Wallet.clear (missedBy (enlarged pm pq W E (R z))) z

variable {E : Extra m q} {R : Nat → Nat}

theorem remainder_iff (x : Point (m z) (q z)) :
    remainder pm pq W E R z k x ↔
      (rest W pq R z k x ∧ (missedBy (menu pm pq (power (R z))) z k x ∧
      missedBy (E (R z)) z k x)) ∧ ¬ Wallet.conflict m q z k x.2 := by
  simp only [remainder,enlarged,Wallet.clear,missed_join,rest]

theorem diffuse (rise : ∀ n, ∃ l, ∀ z ≥ l, n ≤ R z) :
    Diffuse W (remainder pm pq W E R) :=
  (diffuse_rest W pq rise).sub fun _ _ x yes ↦ ((remainder_iff pm pq x).mp yes).1.1

theorem forced {t : Transcript (User (m z))} {p : Slot (q z)}
    (run : Replay.RealLog (q z) (Varying.positive q z) k t)
    (yes : remainder pm pq W E R z k (p,t)) :
    missedBy (E (R z)) z k (p,t) ∧ ¬ Wallet.conflict m q z k t ∧
    ∃ i : Slot (q z), Screen.Marked i.val (record p.val t) ∧ Screen.Accept k i.val t ∧
      CountTests.expensive m q (fun z ↦ z^(R z)) z k i t := by
  obtain ⟨⟨_,low,miss⟩,clear⟩ := (remainder_iff pm pq _).mp yes
  exact ⟨miss,clear,high pm pq (power (R z)) run ⟨low,clear⟩⟩

theorem costly_sub (W : Law m) (E : Extra m q) (R : Nat → Nat) :
    RealSub q (anyAt (remainder pm pq W E R)) (costly m q (fun z ↦ z^(R z))) := by
  rintro z k _ _ t run ⟨p,yes⟩
  obtain ⟨_,clear,i,_,hit,large⟩ := forced pm pq run yes
  exact ⟨⟨i,hit,large⟩,clear⟩

end Paid

end Share

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
