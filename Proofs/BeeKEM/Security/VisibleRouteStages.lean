module

public import Proofs.BeeKEM.Security.VisibleRouteBoundary

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Prefix

open Agreement IdealSecret SingleChallenge Batch.Path MeasureTheory
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Levels.Family

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {d : Target.Selectors m q} (a : Nat → Nat)

def flex (T : Tagged P bits m q σ r) : Tagged P bits m q (Memory P m σ) r :=
  fun z j ↦ ⟨tagged (a z) (T z j).value,(T z j).steps+2⟩

def raw (A : Phase.Private.Original P bits m σ r) :
    Phase.Private.Original P bits m (Memory P m σ) r :=
  fun z j ↦ ⟨machine (a z) (A z j).value,(A z j).steps+2⟩

theorem flex_player (T : Tagged P bits m q σ r) (j z : Nat) :
    flexPlayer (flex a T) j z = fun ids ↦ run (a z) (flexPlayer T j z ids) :=
  funext fun ids ↦ select (a z) (fix T j z) ids

theorem raw_player (q : Nat → Nat) (A : Phase.Private.Original P bits m σ r) (j z : Nat) :
    rawPlayer q (raw a A) j z = run (a z) (rawPlayer q A j z) :=
  realizes (a z) (fix A j z) (q z+1)

theorem flex_fast (pq : PolyBound q) (ok : FlexFast T) : FlexFast (flex a T) := by
  obtain ⟨⟨p,pp,start⟩,_,pa,old⟩ := ok
  exact ⟨⟨_,pp.add (PolyBound.const 2),fun z j ↦ Nat.add_le_add_right (start z j) 2⟩,
    _,price_poly (pq.add (PolyBound.const 1)) pa,fun z j ↦ fits (a z) (old z j)⟩

theorem raw_fast (pq : PolyBound q) (ok : RawFast q A) : RawFast q (raw a A) := by
  obtain ⟨⟨p,pp,start⟩,_,pa,old⟩ := ok
  exact ⟨⟨_,pp.add (PolyBound.const 2),fun z j ↦ Nat.add_le_add_right (start z j) 2⟩,
    _,price_poly (pq.add (PolyBound.const 1)) pa,fun z j ↦ within (a z) (old z j)⟩

theorem flex_before (ok : Target.FlexBefore d T) : Target.FlexBefore d (flex a T) := by
  intro z j ids
  rw [flex_player]
  exact before (a z) (ok z j ids)

theorem raw_before (ok : Target.RawBefore d A) : Target.RawBefore d (raw a A) := by
  intro z j
  rw [raw_player]
  exact before (a z) (ok z j)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (C : FlexCase P bits m q) (B : RawCase P bits m q) (z k : Nat)

noncomputable def flexGap (z k a : Nat) : ℝ :=
  diff (Derived.rate (hh z) (S.K z) (S.e z) (S.enc z) (S.decode z) (S.S z)
    (fun ids ↦ run a (flexPlayer C.player 0 z ids)) k)

noncomputable def rawGap (z k a : Nat) : ℝ :=
  diff (Plain.rate (q := q z) (hh z) (S.K z) (S.e z) (S.S z)
    (run a (rawPlayer q B.player 0 z)) k)

theorem flex_total : totalFlex hh S (flex a C.player) z k = flexGap hh S C z k (a z) := by
  unfold totalFlex
  rw [one_tape,Residual.flexTotal,flex_player]
  rfl

theorem raw_total : totalRaw m q h hh S (raw a B.player) z k = rawGap hh S B z k (a z) := by
  unfold totalRaw
  rw [one_tape,Residual.rawTotal,raw_player]
  rfl

theorem flex_begin : flexGap hh S C z k 0 = totalFlex hh S (VisibleRoute.flex C.player) z k :=
  (flex_total (fun _ ↦ 0) hh S C z k).symm

theorem raw_begin : rawGap hh S B z k 0 = totalRaw m q h hh S (VisibleRoute.raw B.player) z k :=
  (raw_total (fun _ ↦ 0) hh S B z k).symm

def length (m q : Nat → Nat) := fun z ↦ (q z+1) * (m z+1)

theorem poly (pm : PolyBound m) (pq : PolyBound q) : PolyBound (length m q) :=
  (pq.add (PolyBound.const 1)).mul (pm.add (PolyBound.const 1))

theorem pos (m q : Nat → Nat) (z : Nat) : 0 < length m q z :=
  Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)

theorem flex_end : flexGap hh S C z k (length m q z) = totalFlex hh S C.player z k := by
  unfold totalFlex
  rw [one_tape,Residual.flexTotal]
  have done (ids : Slot (q z) → (P z).PK) :
      run (length m q z) (flexPlayer C.player 0 z ids) = flexPlayer C.player 0 z ids :=
    finish (Actor.tagged_limit (fix C.player 0) z ids)
  simp only [flexGap,done]

theorem raw_end : rawGap hh S B z k (length m q z) = totalRaw m q h hh S B.player z k := by
  unfold totalRaw
  rw [one_tape,Residual.rawTotal]
  have done : run (length m q z) (rawPlayer q B.player 0 z) = rawPlayer q B.player 0 z :=
    finish (Actor.originals_limit q (fix B.player 0) z)
  rw [rawGap,done]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Prefix
