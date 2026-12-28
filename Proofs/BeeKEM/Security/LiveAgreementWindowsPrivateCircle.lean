module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsPrivateRun
public import Proofs.BeeKEM.Security.PhaseCostPruneSamplingCircleActor

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Rotation

open IdealSecret SingleChallenge Wide Wide.Select MeasureTheory
open Phase.Private (Original Tagged)
open Phase.Learning
open Phase.Learning.BatchFit.Prune
open Polar.Stagger (Dispatch States)
open Wide.Select.Meter (Actor)
open Cost (Tick)

variable {P : Nat → Suite} {bits m q r h u : Nat → Nat}

namespace PrivateCircle

open Phase.Private (rawGame rawActor flexGame flexActor protocol)
open Sampling.Circle (width queries fees)
open Growing.All (People)
open Lottery.AddressSampler (rank encode_value)

variable {n t d : Nat → Nat}

def pick (m j : Nat) : People m × Bool :=
  (⟨j/2 % (m+2),Nat.mod_lt _ (Nat.succ_pos _)⟩,decide (j%2 = 1))

def choice {l : Nat} (m : Nat) (u : Bits l) : People m × Bool :=
  pick m (rank l u).val

theorem choice_onto {l m : Nat} (room : 2*(m+2) ≤ 2^l) :
    Function.Surjective (choice (l := l) m) := by
  rintro ⟨a,b⟩
  have small : a.val < m+2 := a.isLt
  let i : Fin (2^l) := ⟨2*a.val + b.toNat,by cases b <;> simp <;> omega⟩
  refine ⟨(rank l).symm i,?_⟩
  rw [choice,Equiv.apply_symm_apply,pick]
  apply Prod.ext
  · apply Fin.ext
    change (2*a.val+b.toNat)/2 % (m+2) = a.val
    rw [show (2*a.val+b.toNat)/2 = a.val by cases b <;> simp; omega]
    exact Nat.mod_eq_of_lt small
  · change decide ((2*a.val+b.toNat)%2 = 1) = b
    cases b <;> simp

section

variable (P : Nat → Suite) (n m t d r : Nat → Nat)

def plain : Raw P (width n) (Sampling.Circle.seats m) r :=
  fun z i ↦ ⟨Sampling.Circle.dispatch (P z) (n z) (m z) (t z) (d z)
    (some (pick (m z) i.val)),10⟩

def withTags : Flex P (width n) (Sampling.Circle.seats m) (queries m t d) r :=
  fun z i ↦ ⟨fun _ ↦ plain P n m t d r z i,2⟩

theorem paid : Paid (queries m t d) (fees m t d) (plain P n m t d r) := by
  intro z i
  exact ⟨by simp only [plain,fees,Sampling.Circle.price]; omega,Sampling.Circle.fits _ _ _ _ _ _⟩

theorem paid_tags : PaidTags (fees m t d) (withTags P n m t d r) := by
  intro z i
  exact ⟨by simp only [withTags,fees,Sampling.Circle.price]; omega,
    fun _ ↦ paid P n m t d r z i⟩

end

variable (S : Sampling.Setup P (width n)) (hh : ∀ z, 0 < h z) (m t d r : Nat → Nat)

local notation "M" => Sampling.Circle.seats m
local notation "Q" => queries m t d
local notation "XR" => (direct (plain P n m t d r))
local notation "XT" => (tagged (withTags P n m t d r))

theorem raw_eq (z k : Nat) (w : Nat → Bool)
    (x : Phase.Private.Sample P (width n) M Q h r z) :
    (rawGame S hh M Q r z).run (rawActor XR Q z) k w x =
      Sampling.Circle.play (protocol S hh M Q z) Data.unchanged
        k (t z) (d z) (some (choice (m z) x.1)) w x.2 := by
  rw [run_raw]
  simp only [Phase.Private.read,plain,choice,encode_value]
  apply congrArg (fun a ↦ ((protocol S hh M Q z).derived Data.unchanged).game.run a k w x.2)
  exact (Sampling.Circle.fits (P z) (n z) (m z) (t z) (d z) _).player

theorem raw_all (z k : Nat) (w : Nat → Bool)
    (x : Phase.Private.Sample P (width n) M Q h r z) :
    let v := (rawGame S hh M Q r z).run (rawActor XR Q z) k w x
    Sampling.Circle.Parallel k (t z) (d z) v ∧ Verified (Q z) k v := by
  dsimp only
  refine ⟨?_,raw_verified ..⟩
  rw [raw_eq]
  exact Sampling.Circle.parallel ..

theorem flex_eq (z k : Nat) (w : Nat → Bool)
    (x : Phase.Private.Sample P (width n) M Q h r z) :
    (flexGame S hh M Q r z).run (flexActor XT z) k w x =
      Sampling.Circle.play (protocol S hh M Q z) (Derived.transform (S.enc z) (S.decode z))
        k (t z) (d z) (some (choice (m z) x.1)) w x.2 := by
  rw [run_flex]
  simp only [Phase.Private.read,withTags,plain,choice,encode_value]
  apply congrArg (fun a ↦ ((protocol S hh M Q z).derived (Derived.transform (S.enc z) (S.decode z))).game.run a k w x.2)
  exact (Sampling.Circle.fits (P z) (n z) (m z) (t z) (d z) _).player

theorem flex_all (z k : Nat) (w : Nat → Bool)
    (x : Phase.Private.Sample P (width n) M Q h r z) :
    let v := (flexGame S hh M Q r z).run (flexActor XT z) k w x
    Sampling.Circle.Parallel k (t z) (d z) v ∧ Verified (Q z) k v := by
  dsimp only
  refine ⟨?_,flex_verified ..⟩
  rw [flex_eq]
  exact Sampling.Circle.parallel ..

end PrivateCircle

end Observe.Windows.Rotation

end Proofs.BeeKEM.Security.Live.Agreement
