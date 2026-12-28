module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPairedLower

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

def constant {n Q : Nat} (F : Mask n Q) : Adaptive.Policy n Q where
  initial := F.initial
  rows _ := F.row
  past _ _ _ _ := rfl

noncomputable def item {n Q L : Nat} (i : Slot Q) (a : Fin (Paired.width n Q L)) : Mask n Q :=
  let f := Paired.list n Q L a
  Cuts.mask i f.1 f.2

theorem serves {n Q h k L : Nat} {i : Slot Q} {t : Transcript (User n)} {hh : 0 < h}
    (run : Replay.RealLog Q hh k t) (hit : Screen.Accept k i.val t)
    (full : Full hh k i t) (low : price hh k i t ≤ L) :
    ∃ a : Fin (Paired.width n Q L), Covers (item i a) hh k i t := by
  let d : Paired.Problem n Q :=
    ((Cuts.initial hh i t,LeafChoice.blocked k t),(Cuts.old hh i t,Cuts.held k i t))
  obtain ⟨a,yes⟩ := Paired.universal (d := d) (L := L) ⟨full.initial_clear,full.row_clear,low⟩
  exact ⟨a,(Cuts.covered_iff run hit).mpr ⟨full,yes.1.1,yes.1.2,yes.2⟩⟩

variable (pm : PolyBound m) (pq : PolyBound q) (pL : PolyBound L)

noncomputable def menu : Policies.Rules m q where
  size z := (q z+1) * Paired.width (m z) (q z) (L z)
  poly := (pq.add (PolyBound.const 1)).mul (Paired.poly pm pq pL)
  entry z _ j :=
    let a : Slot (q z) × Fin (Paired.width (m z) (q z) (L z)) := finProdFinEquiv.symm j
    constant (item a.1 a.2)
  read z _ _ := ⟨fun _ ↦ ⟨_,q z+1⟩,fun _ ↦ rfl⟩
  fee := ⟨_,pq.add (PolyBound.const 1),fun _ _ _ _ _ _ _ ↦ le_rfl⟩

variable {i : Slot (q z)} {t : Transcript (User (m z))}

theorem hit (run : Replay.RealLog (q z) (Varying.positive q z) k t)
    (ok : Screen.Accept k i.val t) (full : Full (Varying.positive q z) k i t)
    (low : price (Varying.positive q z) k i t ≤ L z) (s : Transcript (User (m z))) :
    ∃ a, Covers (((menu pm pq pL).entry z k a).atLog s) (Varying.positive q z) k i t := by
  obtain ⟨a,yes⟩ := serves run ok full low
  refine ⟨finProdFinEquiv (i,a),?_⟩
  simp only [menu,Equiv.symm_apply_apply]
  exact yes

end Paid

end Share

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
