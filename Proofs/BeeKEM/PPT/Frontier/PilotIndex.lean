module

public import Proofs.BeeKEM.PPT.Frontier.PilotCompare
public import Proofs.BeeKEM.PPT.Frontier.PilotCount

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

open Classical

abbrev Vec (S : Setup P bits) (m q N : Nat → Nat) (z : Nat) :=
  Fin (count (Training.extra S m q N) z)

abbrev block (S : Setup P bits) (m q N : Nat → Nat) (z : Nat) :=
  Sampler.code (Training.width S m q) N z

def atIndex (S : Setup P bits) (m q r N : Nat → Nat) (z : Nat)
    (a : Fin (count r z)) (v : Vec S m q N z) (j : Fin (factor N z)) :=
  Extra.join (Training.tape S m q r N) (addressBits N) z
    (Extra.join r (Training.extra S m q N) z (a,v),j)

theorem played_at (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (N : Nat → Nat) (z : Nat) (a : Fin (count r z)) (v : Vec S m q N z)
    (j : Fin (factor N z)) :
    flexPlayer (actor S N T) (atIndex S m q r N z a v j).val z = flexPlayer T a.val z := by
  exact (Extra.flex_play (addressBits N) (Extra.expand (Training.extra S m q N) T) z
    (Extra.join r (Training.extra S m q N) z (a,v)) j).trans
    (Extra.flex_play (Training.extra S m q N) T z a v)

noncomputable def choices (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (N : Nat → Nat) (z k : Nat) (a : Fin (count r z)) (i : Wide.Slot (q z))
    (v : Blocks S m q N z) (w : Table P bits m q z) :=
  candidates S T N z k a i v (Derived.tags w.1.1.1) (Intake.initial w.1.1.1)
    (fun u ↦ (w.1.1.1.1 (Wide.init u)).2)

theorem chosen_at (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (N : Nat → Nat) (z k : Nat) (a : Fin (count r z)) (i : Wide.Slot (q z))
    (v : Vec S m q N z) (j : Fin (factor N z))
    (w : Table P bits m q z) (val : Wide.Valid (S.K z) w.1.1.1) :
    chosen S T N z k (atIndex S m q r N z a v j) i
        (Levels.adjust (Training.blank (m z) (q z)) w.1.1.1) =
      unique (choices S T N z k a i (block S m q N z v) w) j.val := by
  have sk : (fun u ↦ (S.K z).sk (Intake.initial w.1.1.1 u)) =
      (fun u ↦ (w.1.1.1.1 (Wide.init u)).2) := funext fun u ↦ val.1 (Wide.init u)
  simp only [chosen,atIndex,split,Training.label,Equiv.symm_apply_apply,Sampler.ticket_join]
  unfold choices
  rw [← sk]
  rfl

theorem choices_iff (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (N : Nat → Nat) (z k : Nat) (a : Fin (count r z)) (i : Wide.Slot (q z))
    (b : Bool) (v : Blocks S m q N z) (w : Table P bits m q z) :
    (∃ j, choices S T N z k a i v w j =
      some (Training.allowed (q z) k (view S T z k a i b w))) ↔
    ∃ j, Match S T z k a i b w (combine w (side S m q z (finFunctionFinEquiv.symm v j))) := by
  let e := pairAt (N z)
  constructor
  · rintro ⟨j,ok⟩
    exact ⟨(e j).1,Training.direction (e j).2,ok⟩
  rintro ⟨j,c,ok⟩
  obtain ⟨d,rfl⟩ := Training.direction_onto c
  refine ⟨e.symm (j,d),?_⟩
  unfold choices candidates
  rw [show pairAt (N z) (e.symm (j,d)) = _ from e.apply_symm_apply _]
  exact ok

theorem indicator_eq {p q : Prop} [Decidable p] [Decidable q] (same : p ↔ q) :
    (if p then (1 : ℝ) else 0) = if q then 1 else 0 := by
  simp only [same]

theorem index_mean (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (N : Nat → Nat) (z k : Nat) (a : Fin (count r z)) (i : Wide.Slot (q z))
    (b : Bool) (v : Vec S m q N z) (w : Table P bits m q z)
    (val : Wide.Valid (S.K z) w.1.1.1) :
    let t := view S T z k a i b w
    (factor N z : ℝ) * (mean fun j : Fin (factor N z) ↦
      if Screen.Accept k i.val t ∧ event S T N z k (atIndex S m q r N z a v j) i
        (Levels.adjust (Training.blank (m z) (q z)) w.1.1.1) t then (1 : ℝ) else 0) =
    if Found S T N z k a i b (block S m q N z v) w then (1 : ℝ) else 0 := by
  intro t
  let f := choices S T N z k a i (block S m q N z v) w
  let F := Training.allowed (q z) k t
  let A := Good S T z k a i b w
  have bound : degree N z < factor N z := Sampler.Bucket.up _
  refine Eq.trans ?_ ((unique_mean f F A bound).trans ?_)
  · apply congrArg ((factor N z : ℝ) * ·)
    apply congrArg mean
    funext j
    have tab : Wide.table (Levels.adjust (Training.blank (m z) (q z)) w.1.1.1) =
        Wide.table w.1.1.1 := rfl
    simp only [event,tab,chosen_at S T N z k a i v j w val,A,Good,val,true_and,f,F,t]
    apply indicator_eq
    tauto
  apply indicator_eq
  unfold Found
  rw [← choices_iff]
  exact and_comm

end Pilot

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
