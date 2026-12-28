module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRichPersonal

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

namespace Counters

open RunBook.Restriction.Personal (Addr request policy preserved fit_iff)
open PairCount (traceAt)
open Twin.Rank (score sample_iff)
open Branching (fits)
variable {U : I → Transcript (User M)} {e : Nat} {allHits : Bool}
    {B₁ : Fin l → Addr M Q → Bool} {D₁ : Finset (Addr M Q → Bool)}

namespace Patterns

open Branching
open Phase.Learning.BatchFit.Prune.Filtered
variable {f : Addr M Q → Bool} {x : I × Slot Q}

variable {J : Nat → Type} {Z : ∀ z, Nat → J z → Pair (m z)} [∀ z, Fintype (J z)]

open Phase.Learning.BatchFit.Many.Meter (pow_poly)

def Budget (q : Nat → Nat) (allHits : Bool) (Z : ∀ z, Nat → J z → Pair (m z)) :=
  ∀ a : Nat, ∃ L, PolyBound L ∧ ∃ t, ∀ z ≥ t, ∀ k, 1 ≤ k → k ≤ q z+2 →
    ∃ (f : Addr (m z) (q z) → Bool) (e : Nat),
      let U := traceAt (Z z k)
      let p := Varying.positive q z
      let R := rank U p k allHits f e
      R ≤ L z ∧ z^a * ((failures U p (q z) k allHits).card + (R+1)*e) ≤ Fintype.card (J z)

def Low (q : Nat → Nat) (allHits : Bool) (Z : ∀ z, Nat → J z → Pair (m z)) (d : Nat) :=
  ∀ a : Nat, ∃ t, ∀ z ≥ t, ∀ k, 1 ≤ k → k ≤ q z+2 →
    ∃ (f : Addr (m z) (q z) → Bool) (e : Nat),
      let U := traceAt (Z z k)
      let p := Varying.positive q z
      limited U p k allHits f e d ∧
        z^a * ((failures U p (q z) k allHits).card + e) ≤ Fintype.card (J z)

theorem allowance {z a b N n c e r s : Nat}
    (fee : n+1 ≤ z^b) (le : c ≤ n*r+1)
    (small : z^(a+b) * (s + r*e) ≤ N) (extra : 1 ≤ r) :
    z^a * (s + c*e) ≤ N := by
  rw [pow_add,mul_assoc] at small
  refine le_trans (Nat.mul_le_mul_left _ ?_) small
  rw [mul_add,← mul_assoc]
  apply Nat.add_le_add
  · exact Nat.le_mul_of_pos_left _ ((Nat.succ_pos _).trans_le fee)
  apply Nat.mul_le_mul_right
  exact le.trans ((show n*r+1 ≤ (n+1)*r by rw [add_mul,one_mul]; omega).trans
    (Nat.mul_le_mul_right r fee))

theorem Budget.affordable (ok : Budget q allHits Z) (pm : PolyBound m) (pq : PolyBound q)
    (run : PairCount.BothReal q Z) : Affordable q allHits Z := by
  rw [affordable_iff]
  obtain ⟨b,n,fee⟩ := (area_poly pm pq).add (PolyBound.const 1)
  intro a
  obtain ⟨L,pl,t,use⟩ := ok (a+b)
  refine ⟨L,pl,max n t,fun z hz k pos cap ↦ ?_⟩
  obtain ⟨hn,ht⟩ := max_le_iff.mp hz
  obtain ⟨f,e,le,small⟩ := use z ht k pos cap
  obtain ⟨D,size,loss⟩ := use_rank (allHits := allHits) (run z k) f e
  refine ⟨D,size.trans le,(Nat.mul_le_mul_left _ loss).trans
    (allowance (fee z hn) ?_ small (Nat.succ_pos _))⟩
  rw [mul_comm]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_succ _)) 1

theorem bound_poly (pm : PolyBound m) (pq : PolyBound q) (d : Nat) :
    PolyBound (fun z ↦ VCD.bound (area (m z) (q z)) d) :=
  (PolyBound.const (d+1)).mul (pow_poly ((area_poly pm pq).add (PolyBound.const 1)) d)

theorem Low.budget (ok : Low q allHits Z d) (pm : PolyBound m) (pq : PolyBound q) :
    Budget q allHits Z := by
  have width := bound_poly pm pq d
  obtain ⟨b,n,fee⟩ := width.add (PolyBound.const 1)
  intro a
  obtain ⟨t,use⟩ := ok (a+b)
  refine ⟨_,width,max n t,fun z hz k pos cap ↦ ?_⟩
  obtain ⟨hn,ht⟩ := max_le_iff.mp hz
  obtain ⟨f,e,yes,small⟩ := use z ht k pos cap
  have bound := rank_le yes
  refine ⟨f,e,bound,?_⟩
  refine allowance (r := 1) (fee z hn) ?_ ?_ (le_refl _)
  · rw [mul_one]; exact Nat.succ_le_succ bound
  rwa [one_mul]

end Patterns

end Counters

end Panel

end Census

end Choice

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
