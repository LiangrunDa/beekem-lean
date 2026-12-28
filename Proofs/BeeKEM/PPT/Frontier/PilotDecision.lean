module

public import Proofs.BeeKEM.PPT.Frontier.PilotTrial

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

open Classical
variable {M Q l : Nat}

def Opens (v : Option (Mask M Q)) (u : User M) : Prop :=
  ∃ F, v = some F ∧ F.initial u = true

def New (f : Fin l → Option (Mask M Q)) (j : Fin l) : Prop :=
  ∀ i, i < j → f i ≠ f j

noncomputable def unique (f : Fin l → Option (Mask M Q)) (j : Nat) : Option (Mask M Q) :=
  if h : j < l then
    if New f ⟨j,h⟩ then f ⟨j,h⟩ else none
  else none

theorem unique_some (f : Fin l → Option (Mask M Q)) (j : Fin l) (F : Mask M Q) :
    unique f j.val = some F ↔ New f j ∧ f j = some F := by
  unfold unique
  rw [dite_eq_left j.isLt]
  split <;> simp_all

theorem unique_safe (f g : Fin l → Option (Mask M Q)) (j : Nat) (u : User M)
    (agree : ∀ i, Opens (f i) u → g i = f i) (back : ∀ i, Opens (g i) u → f i = g i)
    (on : Opens (unique f j) u) : unique g j = unique f j := by
  obtain ⟨F,yes,used⟩ := on
  rw [yes]
  by_cases low : j < l
  · let a : Fin l := ⟨j,low⟩
    obtain ⟨first,ok⟩ := (unique_some f a F).mp yes
    have same := agree a ⟨F,ok,used⟩
    refine (unique_some g a F).mpr ⟨?_,same.trans ok⟩
    intro i lt e
    have eq := back i ⟨F,e.trans (same.trans ok),used⟩
    exact first i lt (eq.trans (e.trans same))
  simp only [unique,low,dite_false,reduceCtorEq] at yes

theorem predict_safe (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (z k : Nat) (a : Fin (Phase.Private.count r z)) (i : Wide.Slot (q z)) (bit : Bool)
    (w : Plain.Tapes P bits m q (Varying.height q) z)
    (ids : Wide.Slot (q z) → (P z).PK) (pk : User (m z) → (P z).PK)
    (sk sk' : User (m z) → (P z).SK) (u : User (m z)) (eq : ∀ v, v ≠ u → sk v = sk' v) :
    let v (s : User (m z) → (P z).SK) := predict S T z k a i bit (implant ids pk s w)
    Opens (v sk) u → v sk' = v sk := by
  intro v on
  obtain ⟨F,yes,used⟩ := on
  simp only [v,predict,implant,public_eq ids pk sk' sk w.1.1.1] at yes ⊢
  by_cases inj : Function.Injective (Wide.table (graft ids pk sk w.1.1.1))
  · simp only [inj,ite_true] at yes ⊢
    obtain rfl := Option.some.inj yes
    have same := stable (pos z) (flavor S true z) (S.fill z) (S.pad z) ids pk sk sk' w.1.1.1
      inj eq (flexPlayer T a.val z) (Select.Meter.Actor.tagged_limit (Phase.Private.fix T a.val) z)
      k (FlexEnd.At.cut i bit) (Position.extend w.1.1.2 (S.pad z)) used
    exact congrArg (fun t ↦ some (Training.allowed (q z) k t)) same.symm
  simp only [inj,ite_false]

end Pilot

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
