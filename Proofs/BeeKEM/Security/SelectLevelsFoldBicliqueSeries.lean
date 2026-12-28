module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBicliqueReverse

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

namespace PairCount

variable {J : Nat → Type} {Z : ∀ z, Nat → J z → Pair (m z)}
    {W : Attention.Law m} {A₀ : PublicEvent m}

def BothReal (q : Nat → Nat) (Z : ∀ z, Nat → J z → Pair (m z)) :=
  ∀ z k x, Replay.RealLog (q z) (Varying.positive q z) k (traceAt (Z z k) x)

theorem real (run : Realized q Z) (lift : ∀ z k i b, ∃ j, Z z k j false = Z z k i b) :
    BothReal q Z := by
  rintro z k ⟨i,b⟩
  obtain ⟨j,eq⟩ := lift z k i b
  change Replay.RealLog (q z) (Varying.positive q z) k (Z z k i b)
  rw [← eq]
  exact run z k j

variable [∀ z, Fintype (J z)]

def Small (q : Nat → Nat) (Z : ∀ z, Nat → J z → Pair (m z)) : Prop :=
  ∀ e : Nat, ∃ N w l d : Nat → Nat, PolyBound N ∧ PolyBound w ∧ PolyBound l ∧ PolyBound d ∧
    ∃ t : Nat, ∀ z ≥ t, ∀ k, 1 ≤ k → k ≤ q z+2 →
      ∃ v ≤ w z, ∃ C : Fin v → Encoder (m z) (q z) (N z),
        (∀ j, (C j).Within (d z)) ∧
        ∃ D : Assignment (Z z k) (Varying.positive q z) k C (l z),
          (z^e)^2 * (l z*(N z+1)*pairs D) ≤ Fintype.card (J z)^2

theorem Small.approx (pm : PolyBound m) (pq : PolyBound q) (run : BothReal q Z)
    (low : Small q Z) : Approx q Z := by
  intro e
  obtain ⟨N,w,l,d,pn,pw,pl,pd,t,all⟩ := low e
  let L := fun z ↦ budget (m z) (q z) (N z) (w z) (l z) (d z)
  have ex (z k : Nat) : ∃ B : Plan (m z) (q z) (L z),
      t ≤ z → 1 ≤ k → k ≤ q z+2 →
        ∀ b, z^e * (misses (Z z k) (Varying.positive q z) k B b).card ≤ Fintype.card (J z) := by
    by_cases valid : t ≤ z ∧ 1 ≤ k ∧ k ≤ q z+2
    · obtain ⟨v,le,C,fast,D,few⟩ := all z valid.1 k valid.2.1 valid.2.2
      obtain ⟨B,less⟩ := tiny D (run z k) fast few
      have inc : budget (m z) (q z) (N z) v (l z) (d z) ≤ L z := by
        unfold L budget
        gcongr
      exact ⟨B.pad inc,fun _ _ _ ↦ less⟩
    exact ⟨⟨1,Recovery.Vary.one _ _,Recovery.Vary.code _ _,fun _ ↦ Menu.empty ..,
      budget_pos ..,fun _ _ _ _ ↦ budget_pos ..⟩,fun late lo hi ↦ (valid ⟨late,lo,hi⟩).elim⟩
  choose B yes using ex
  exact ⟨L,budget_poly pm pq pn pw pl pd,B,t,fun z hz k ↦ yes z k hz⟩

end PairCount

end Panel

end Census

end Choice

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
