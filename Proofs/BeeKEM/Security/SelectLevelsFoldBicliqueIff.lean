module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBicliqueSeries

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

theorem charge {a v t n l r e : Nat}
    (conflict : e ≤ 4*n*(l+r)) (wide : 8*v ≤ t) (hi : a^2*t*l ≤ n)
    (lo : a^2*t*r ≤ n) : a^2 * (1*v*e) ≤ n^2 := by
  have both : a^2 * (8*v) * l + a^2 * (8*v) * r ≤ n+n :=
    Nat.add_le_add ((Nat.mul_le_mul_right l (Nat.mul_le_mul_left _ wide)).trans hi)
      ((Nat.mul_le_mul_right r (Nat.mul_le_mul_left _ wide)).trans lo)
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  calc
    _ ≤ 2 * (a^2 * (1*v*(4*n*(l+r)))) := by gcongr
    _ = n * (a^2 * (8*v) * l + a^2 * (8*v) * r) := by ring
    _ ≤ n * (n+n) := Nat.mul_le_mul_left _ both
    _ = 2 * n^2 := by ring

variable {J : Nat → Type} {Z : ∀ z, Nat → J z → Pair (m z)}
    {W : Attention.Law m} {A₀ : PublicEvent m}

variable [∀ z, Fintype (J z)]

theorem of_approx (pm : PolyBound m) (pq : PolyBound q) (run : BothReal q Z)
    (ok : Approx q Z) : Small q Z := by
  intro e
  let N := fun z ↦ m z+1+q z
  have pn : PolyBound N := (pm.add (PolyBound.const 1)).add pq
  obtain ⟨a,t,high⟩ := (PolyBound.const 8).mul (pn.add (PolyBound.const 1))
  obtain ⟨L,pl,B,t',low⟩ := ok (e*2+a)
  have cost : PolyBound fun z ↦ combined (L z) := (pl.mul pl).add pl
  refine ⟨N,_,_,_,pn,cost.add (PolyBound.const 1),PolyBound.const 1,
    Adaptive.Policy.sep_poly pm pq (cost.add (pq.add (PolyBound.const 1))),
    max t t',?_⟩
  intro z late k pos cap
  obtain ⟨ht,ht'⟩ := max_le_iff.mp late
  let A := B z k
  let Y := Z z k
  let p := Varying.positive q z
  refine ⟨(base A).size+1,Nat.succ_le_succ (base A).bound,
    extend (base A),steps _,assign Y p k A,?_⟩
  have few (b : Bool) : (z^e)^2 * z^a * (misses Y p k A b).card ≤ Fintype.card (J z) := by
    rw [← pow_mul,← pow_add]
    exact low z ht' k pos cap b
  exact charge (backward Y p k A (run z k)) (high z ht) (few true) (few false)

theorem small_iff (pm : PolyBound m) (pq : PolyBound q) (run : Realized q Z)
    (lift : ∀ z k i b, ∃ j, Z z k j false = Z z k i b) :
    Small q Z ↔ Sparse q Z := by
  rw [sparse_iff pm pq run lift]
  exact ⟨Small.approx pm pq (real run lift),of_approx pm pq (real run lift)⟩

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
