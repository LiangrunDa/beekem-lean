module

public import Proofs.BeeKEM.Security.PhaseLearningTeachMerge

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Teach

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open Pack (Feature throughRow)
open Pack.Feature (Cell)
open Pack.Keyed (Policy)
open HeldOut (Trace)

variable {P : Suite} {m q B W h t w k D : Nat}

abbrev KeysUsed (m q B W : Nat) := Finset (Fin B × Cell m q W)

namespace Plan

variable (C : Plan m q B W) (keys : KeysUsed m q B W) (x v : Trace m) (i : Fin B)

def request (a : Fin B × Cell m q W) : Prop :=
  a ∈ keys ∧ C.report x a

def Supplies : Prop :=
  (∀ u, (least q v).initial u = true → C.request keys x (i,.inl u)) ∧
    ∀ s, (least q v).row s = true → C.request keys x (i,C.field.row v s)

def Transfers (pool : Set (Trace m)) (k : Nat) : Prop :=
  ∃ i, C.Supplies keys x v i ∧ C.Compatible v i pool k

theorem limit (t : Nat) : Limit Set.univ (Seen (t := t) (C.request keys)) keys.card :=
  seen_limit_on _ keys t (fun _ _ h ↦ h.1)

variable {C keys x v i} {pool : Set (Trace m)} {Y : Fin t → Trace m}

theorem Supplies.below (sup : C.Supplies keys x v i) (seen : Seen (C.request keys) Y x) :
    Below (least q v) (C.picked v Y i) := by
  constructor
  · intro u yes
    obtain ⟨j,_,r⟩ := seen _ (sup.1 u yes)
    exact (C.picked_initial v Y i u).mpr ⟨j,r⟩
  · intro s yes
    obtain ⟨j,_,r⟩ := seen _ (sup.2 s yes)
    exact (C.picked_row v Y i s).mpr ⟨j,r⟩

theorem Transfers.hit (ok : C.Transfers keys x v pool k)
    (seen : Seen (C.request keys) Y x) (clean : ∀ j, Y j ∈ pool)
    (a : Draw P m q h) :
    (Policy.profile (fun _ ↦ C.learn P h Y) a).Qualifies k v := by
  obtain ⟨i,sup,compat⟩ := ok
  exact (C.qualifies v Y a).mpr ⟨i,compat.fit clean (sup.below seen)⟩

def Listed (keys : KeysUsed m q B W) (C : Plan m q B W) (x : Trace m) : Prop :=
  ∀ a, C.report x a → a ∈ keys

theorem supplies_of_prefix (listed : Listed keys C x)
    (keep : C.keep x = true) (same : least q x = least q v)
    (pre : ∀ s : Wide.Slot q, (least q v).row s = true →
      throughRow s x.log = throughRow s v.log) :
    C.Supplies keys x v (C.group x) := by
  have mk (c) (required : C.required x c = true) : C.request keys x (C.group x,c) := by
    have yes := (C.report_iff x).mpr ⟨keep,rfl,required⟩
    exact ⟨listed _ yes,yes⟩
  constructor
  · intro u hit
    apply mk
    rw [required,same]
    exact hit
  intro s hit
  apply mk
  simp only [Feature.row,required,pre s hit,same,hit,beq_self_eq_true,Bool.and_self]

end Plan

end Proofs.BeeKEM.Security.Live.Phase.Learning.Teach
