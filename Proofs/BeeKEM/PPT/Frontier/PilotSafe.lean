module

public import Proofs.BeeKEM.PPT.Frontier.PilotBatch
public import Proofs.BeeKEM.PPT.Frontier.PilotPlan

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Live.Wide.Select.Levels.Online
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc)
open Phase.Private (flexPlayer totalFlex)
open Phase.Private.Window

namespace Pilot

variable {P : Nat → Suite} {bits m q r s L d N : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r}
    {T : Phase.Private.Tagged P bits m q σ r}
    {U : Nat → Phase.Private.Tagged P bits m q σ r}
    {z : Nat}

local notation "H" => Varying.height q
local notation "pos" => Varying.positive q

open Training (Draws side)
open Lottery.AddressSampler (rank)

open Sampler.Bucket (half)
open Training (label draw)
open Lottery.Retry (mean)
open Phase.Private (count)

open Adaptive (Listing axisRate)
open Notice (transform)
open Family (cut)
open RandomBits (clipped clipped_pos clipped_le)
open Records.Digits (full)
open Residual (Amount magnitude)
open scoped ENNReal

def chosenPlan (m q r : Nat → Nat) :=
  Moving.gated (gate m q) (plan m q r)

theorem safe (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r) (N : Nat → Nat) :
    Porch.Safe (survey S T N) (chosenPlan m q (bundle S m q r N)) := by
  intro z k a i ids pk sk sk' u j eq
  let y := split S m q r N z a
  let v := label S m q r N z y.1
  let f := candidates S T N z k v.1 i v.2 ids pk
  change ((Notice.branch (plan m q (bundle S m q r N)) z k a i
    (pack (unique (f sk) y.2.val))).policy j).initial u = true →
    pack (unique (f sk') y.2.val) = pack (unique (f sk) y.2.val)
  rw [plan_initial]
  intro on
  have op : Opens (unique (f sk) y.2.val) u := by
    cases h : unique (f sk) y.2.val with
    | none => simp only [h,Option.getD_none,closed,Bool.false_eq_true] at on
    | some F => exact ⟨_,rfl,by simpa only [h,Option.getD_some] using on⟩
  apply congrArg pack
  refine unique_safe (f sk) (f sk') y.2.val u ?_ ?_ op
  · intro l
    exact predict_safe S T z k v.1 i _ _ ids pk sk sk' u eq
  intro l
  exact predict_safe S T z k v.1 i _ _ ids pk sk' sk u (fun x h ↦ (eq x h).symm)

abbrev Table (P : Nat → Suite) (bits m q : Nat → Nat) (z : Nat) :=
  Plain.Tapes P bits m q (Varying.height q) z

def view (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (z k : Nat) (a : Fin (count r z)) (i : Wide.Slot (q z)) (b : Bool)
    (w : Table P bits m q z) :=
  Training.observed (pos z) (S.K z) (S.e z) (transform S m q z) k
    (flexPlayer T a.val z) (S.pad z) i b w

def Good (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (z k : Nat) (a : Fin (count r z)) (i : Wide.Slot (q z)) (b : Bool)
    (w : Table P bits m q z) :=
  let t := view S T z k a i b w
  Wide.Valid (S.K z) w.1.1.1 ∧ Function.Injective (Wide.table w.1.1.1) ∧
  Screen.Accept k i.val t ∧ Cuts.Full (pos z) k i t

def Match (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (z k : Nat) (a : Fin (count r z)) (i : Wide.Slot (q z)) (b : Bool)
    (x y : Table P bits m q z) :=
  ∃ c, predict S T z k a i c y = some (Training.allowed (q z) k (view S T z k a i b x))

theorem self (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (z k : Nat) (a : Fin (count r z)) (i : Wide.Slot (q z)) (b : Bool)
    (w : Table P bits m q z) (ok : Good S T z k a i b w) :
    Match S T z k a i b w w := by
  obtain ⟨val,inj,hit,_⟩ := ok
  refine ⟨b,?_⟩
  have same : trace S T z k a i b w = view S T z k a i b w :=
    Training.align (pos z) (S.K z) (S.e z) (transform S m q z) (flavor S true z)
      (S.fill z) k (flexPlayer T a.val z) (S.pad z) w.1.1.1 _
      (Training.matches_mode S true m q z)
      (Select.Meter.Actor.tagged_limit (Phase.Private.fix T a.val) z) (Family.space q z) val hit.1.2
  simp only [predict,inj,ite_true,same]

end Pilot

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
