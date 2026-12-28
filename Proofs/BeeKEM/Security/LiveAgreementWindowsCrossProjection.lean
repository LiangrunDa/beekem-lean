module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsCrossTime
public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDPanelGreedy
public import Proofs.BeeKEM.Security.PhaseLearningSteadyDirect
public import Proofs.BeeKEM.Security.PhaseLearningSteadyFront

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Cross

open IdealSecret SingleChallenge Wide Wide.Select
open Wide.Select.Timing

open Phase.Learning
open Phase.Learning.HeldOut (Trace)
open Phase.Learning.BatchFit.Prune.Filtered
open Common.Pack

namespace Projection

variable {m q k d W n L : Nat} {i j : Wide.Slot q} {x : User m}
  {t v : Trace m} {xs : Set (Trace m)} {use : Common.Access m}

theorem word_of_prefix (hit : Common.Targets use t.log i)
    (pre : Journal.key t.log <+: Journal.key v.log) :
    Journal.word i t = Journal.word i v := by
  obtain ⟨u,sent⟩ := hit.2
  have mem : Query.update u (i.val+1) ∈ Journal.key t.log :=
    List.mem_filter.mpr ⟨sent,Journal.keep_of_pos (Nat.succ_pos _)⟩
  obtain ⟨tail,eq⟩ := pre
  rw [Journal.word,Journal.word,← Journal.filtered,← Journal.filtered,← eq]
  exact (Journey.cut_before _ ⟨_,mem,rfl⟩).symm

theorem transfer (left : Replayed t) (right : Replayed v)
    (same : Journal.word i t = Journal.word i v)
    (path : RosterDepends t.dag t.log i j) :
    RosterDepends v.dag v.log i j ∧ Journal.word j t = Journal.word j v := by
  induction path with
  | refl => exact ⟨.refl,same⟩
  | tail _ edge ih =>
    refine ⟨ih.1.tail ?_,Journal.earlier left right ih.2 edge.lt⟩
    rw [← Journal.row_iff right,← ih.2]
    exact (Journal.row_iff left).mpr edge

theorem transfer_need (left : Replayed t) (right : Replayed v)
    (same : Journal.word i t = Journal.word i v)
    (need : RosterNeeds t.dag t.log i x) : RosterNeeds v.dag v.log i x := by
  obtain ⟨j,path,last⟩ := need
  obtain ⟨h,eq⟩ := transfer left right same path
  refine ⟨j,h,?_⟩
  rw [← Journal.initial_iff right,← eq]
  exact (Journal.initial_iff left).mpr last

structure Roots (use : Common.Access m) (t : Trace m) (chosen : Wide.Slot q → Prop) : Prop where
  target : ∀ i, chosen i → Common.Targets use t.log i
  covers : ∀ j, Common.Targets use t.log j →
    ∃ i, chosen i ∧ RosterDepends t.dag t.log i j

theorem Roots.all (use : Common.Access m) (t : Trace m) :
    Roots (q := q) use t (Common.Targets use t.log) :=
  ⟨fun _ h ↦ h, fun i _h ↦ ⟨i,_h,.refl⟩⟩

variable {chosen : Wide.Slot q → Prop}

theorem Roots.le (l : Roots use t chosen) (r : Roots use v chosen)
    (left : Replayed t) (right : Replayed v)
    (same : ∀ i, chosen i → Journal.word i t = Journal.word i v) :
    (∀ x, (Common.least q use t).initial x = true → (Common.least q use v).initial x = true) ∧
    (∀ j, (Common.least q use t).row j = true → (Common.least q use v).row j = true) := by
  constructor
  · intro u h
    obtain ⟨a,target,j,path,need⟩ := Common.least_initial.mp h
    obtain ⟨i,kept,hops⟩ := l.covers a target
    exact Common.least_initial.mpr ⟨i,r.target i kept,
      transfer_need left right (same _ kept) ⟨j,hops.trans path,need⟩⟩
  intro j h
  obtain ⟨a,target,path⟩ := Common.least_row.mp h
  obtain ⟨i,kept,hops⟩ := l.covers a target
  exact Common.least_row.mpr ⟨i,r.target i kept,
    (transfer left right (same _ kept) (hops.trans path)).1⟩

theorem Roots.eq (l : Roots use t chosen) (r : Roots use v chosen)
    (left : Replayed t) (right : Replayed v)
    (same : ∀ i, chosen i → Journal.word i t = Journal.word i v) :
    Common.least q use t = Common.least q use v := by
  have a := l.le r left right same
  have b := r.le l right left fun i h ↦ (same i h).symm
  apply Mask.mk.injEq _ _ _ _ |>.mpr
  exact ⟨funext fun u ↦ Bool.eq_iff_iff.mpr ⟨a.1 u,b.1 u⟩,
    funext fun j ↦ Bool.eq_iff_iff.mpr ⟨a.2 j,b.2 j⟩⟩

theorem sparse {α : Type} [Fintype α] (F : Feature m q W) (k : Nat)
    (label : Trace m → α)
    (same : ∀ t ∈ xs, ∀ v ∈ xs, label t = label v →
      Common.least q (Common.all m) t = Common.least q (Common.all m) v) :
    VCD.Input.sparse F k xs (Fintype.card α) := by
  classical
  apply VCD.Input.Thin.shrink
  intro s f inj ok
  have lift (p : s) : ∃ t ∈ xs, VCD.side F k true t = f p.val := by
    obtain ⟨t,mem,_,eq⟩ := ok _ p.2
    exact ⟨_,mem,eq⟩
  choose a mem given using lift
  have pin : Function.Injective (fun p : s ↦ label (a p)) := by
    intro u v eq
    apply Subtype.ext
    apply inj u.2 v.2
    rw [← given u,← given v]
    exact congrArg Neighborhood.value (same _ (mem u) _ (mem v) eq)
  simpa using Fintype.card_le_of_injective _ pin

end Projection

end Observe.Windows.Cross

end Proofs.BeeKEM.Security.Live.Agreement
