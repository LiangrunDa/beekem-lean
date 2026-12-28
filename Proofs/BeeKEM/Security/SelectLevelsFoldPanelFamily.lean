module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPanelBack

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

namespace Transfer

open Survives (Safe Fixed)
open Phase.Private.Window
variable {D : Condition m q} {s : Schedule q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

open Survives.Position (record)
open Cost (Tick ViewBound scanBound scan_poly)

variable {E : Condition m q} {u v : Many.Test m q}

namespace Supported

open Storage.Many (Follows follows)

namespace UniformTests

namespace Certificates

namespace Local

open Wide.Select.Meter (Classifier)

variable {M Q n c : Nat} {F H : EndFilter.Test (User M)} {part : Partition M Q n}
    {g : Score m} {δ : ℝ≥0∞}

namespace Choice

open Finset
variable {u l : Nat} {p : 0 < u} {tag : Partition M Q l}
    {B : Fin l → Menu M Q c}

namespace Census

open Phase.Learning Phase.Learning.BatchFit.Prune
open Lottery.Retry (mean)
open Tally (yes portion margin)
open Joint (Pair)
variable {I : Type}

namespace Panel

open Adaptive (Encoder)
open Adaptive.CommonBits (BitsAt Pattern)
open PartialCover (Directory)

variable {N w b d : Nat} {Y : I → Pair M} {a : Transcript (User M) → Prop}
    {C : Fin w → Encoder M Q N} {t : Transcript (User M)} {i : Slot Q}

variable {J : Nat → Type} {Z : ∀ z, Nat → J z → Pair (m z)}
    {W : Attention.Law m} {A₀ : PublicEvent m}

def Realized (q : Nat → Nat) (Z : ∀ z, Nat → J z → Pair (m z)) :=
  ∀ z k j, Replay.RealLog (q z) (Varying.positive q z) k (Z z k j false)

def Grouped (q : Nat → Nat) (Z : ∀ z, Nat → J z → Pair (m z)) (A₀ : PublicEvent m) :=
  ∃ N w b d : Nat → Nat, PolyBound N ∧ PolyBound w ∧ PolyBound b ∧ PolyBound d ∧
    (∀ z, 0 < b z) ∧ ∀ z k, 1 ≤ k → k ≤ q z+2 →
      ∃ v ≤ w z, ∃ C : Fin v → Encoder (m z) (q z) (N z),
        (∀ j, (C j).Within (d z)) ∧ Batch (Z z k) (A₀ z k) (Varying.positive q z) k C (b z)

def Covered (q : Nat → Nat) (Z : ∀ z, Nat → J z → Pair (m z)) (A₀ : PublicEvent m) :=
  ∃ L, PolyBound L ∧ ∃ D : Plans m q L,
    ∀ z k, 1 ≤ k → k ≤ q z+2 → Matches (Z z k) (A₀ z k) (Varying.positive q z) k (D z k)

theorem budget_mono (N b d : Nat) (le : w ≤ l) :
    budget M Q N w (Adaptive.CommonBits.width N w b) d ≤
      budget M Q N l (Adaptive.CommonBits.width N l b) d := by
  unfold budget Adaptive.CommonBits.width PartialCover.bound Adaptive.CommonBits.length
  gcongr

theorem Grouped.covered (pm : PolyBound m) (pq : PolyBound q) (run : Realized q Z)
    (ok : Grouped q Z A₀) : Covered q Z A₀ := by
  obtain ⟨N,w,b,d,pn,pw,pb,pd,pos,good⟩ := ok
  let L := fun z ↦ budget (m z) (q z) (N z) (w z)
    (Adaptive.CommonBits.width (N z) (w z) (b z)) (d z)
  have ex (z k : Nat) : ∃ D : Plan (m z) (q z) (L z),
      1 ≤ k → k ≤ q z+2 → Matches (Z z k) (A₀ z k) (Varying.positive q z) k D := by
    by_cases valid : 1 ≤ k ∧ k ≤ q z+2
    · obtain ⟨v,le,C,fast,test⟩ := good z k valid.1 valid.2
      obtain ⟨D,yes⟩ := test.plan (pos z) (run z k) fast
      exact ⟨D.pad (budget_mono _ _ _ le),fun _ _ ↦ yes⟩
    exact ⟨⟨1,Recovery.Vary.one _ _,Recovery.Vary.code _ _,fun _ ↦ Menu.empty ..,
      budget_pos ..,fun _ _ _ _ ↦ budget_pos ..⟩,fun lo hi ↦ (valid ⟨lo,hi⟩).elim⟩
  choose D hd using ex
  exact ⟨L,budget_poly pm pq pn pw (Adaptive.CommonBits.width_poly pn pw pb) pd,D,hd⟩

theorem Covered.grouped (pm : PolyBound m) (pq : PolyBound q) (run : Realized q Z)
    (ok : Covered q Z A₀) : Grouped q Z A₀ := by
  obtain ⟨L,pl,D,good⟩ := ok
  have cost : PolyBound fun z ↦ combined (L z) := (pl.mul pl).add pl
  refine ⟨_,_,_,_,(pm.add (PolyBound.const 1)).add pq,cost,PolyBound.const 1,
    Adaptive.Policy.sep_poly pm pq cost,fun _ ↦ Nat.succ_pos _,?_⟩
  intro z k pos cap
  let U := pack (D z k).menu (D z k).width
  exact ⟨U.size,U.bound,encode U,quick U,(good z k pos cap).batch (run z k)⟩

theorem grouped_iff (pm : PolyBound m) (pq : PolyBound q) (run : Realized q Z) :
    Grouped q Z A₀ ↔ Covered q Z A₀ :=
  ⟨Grouped.covered pm pq run,Covered.grouped pm pq run⟩

end Panel

end Census

end Choice

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
