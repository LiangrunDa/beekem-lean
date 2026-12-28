module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsChronoOnce
public import Proofs.BeeKEM.Security.GeneralRecoveryDelivery

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Chrono

open IdealSecret SingleChallenge Wide Wide.Select Wide.Select.Timing
open Wide.Select.Common.Pack
open Neighborhood (Coord value)
open Phase.Learning
open Phase.Learning.HeldOut (Trace)
open Phase.Learning.BatchFit.Prune

variable {m q k d W n L : Nat} {i j a b : Wide.Slot q} {x : User m}
    {s : View} {t v : Trace m} {c : Coord m q}

variable {lo hi : Nat} {keep : User m → Bool}

def Relevant (t : Trace m) (i b : Wide.Slot q) : Prop :=
  i = b ∨ ∃ a, a.val+1 ∈ t.dag.atEvent (i.val+1) ∧ RosterRow t.dag t.log a b

theorem relevant (path : RosterDepends t.dag t.log i b) : Relevant t i b := by
  rcases path.cases_tail with eq | ⟨a,sub,edge⟩
  · exact .inl eq.symm
  exact .inr ⟨a,RosterDepends.in_view sub,edge⟩

def Recent (t : Trace m) (keep : User m → Bool) (lo : Nat) (b : Wide.Slot q) : Prop :=
  (∀ x, RosterInitial t.dag t.log b x → keep x = true) ∧
  ∀ j, RosterRow t.dag t.log b j → lo ≤ j.val+1

def Current (t : Trace m) (keep : User m → Bool) (lo : Nat) (b : Wide.Slot q) : Prop :=
  ∀ x, InUse t.dag t.log b x →
    (keep x = true ∨ Renewed t.log (t.dag.past (b.val+1)) x) ∧
    ∀ e ∈ t.dag.past (b.val+1), Query.update x e ∈ t.log → e < lo →
      ∃ r ∈ t.dag.past (b.val+1), Query.update x r ∈ t.log ∧ lo ≤ r

theorem Current.recent (h : Current t keep lo b) : Recent t keep lo b := by
  constructor
  · intro x hit
    obtain ⟨_,_,_,_,old⟩ := hit.1
    exact (h x (inUse_of_initial hit)).1.resolve_right old
  rintro j ⟨a,x,sent,diff,old,rot,last,source⟩
  by_contra! lt
  obtain ⟨r,past,up,ge⟩ := (h x ⟨active_of_source source,a,sent,diff⟩).2 _ old rot lt
  exact lt.not_ge (ge.trans (last.2 _ (Finset.mem_insert_of_mem past) up))

def Sweep (t : Trace m) (keep : User m → Bool) (lo : Nat) (i : Wide.Slot q) : Prop :=
  lo ≤ i.val+1 ∧ ∀ b, Relevant t i b → lo ≤ b.val+1 → Recent t keep lo b

theorem Sweep.low (h : Sweep t keep lo i) (path : RosterDepends t.dag t.log i b) :
    lo ≤ b.val+1 := by
  induction path with
  | refl => exact h.1
  | tail sub edge ih => exact (h.2 _ (relevant sub) ih).2 _ edge

theorem Sweep.initial (h : Sweep t keep lo i) (leaf : RosterNeeds t.dag t.log i x) :
    keep x = true := by
  obtain ⟨b,path,edge⟩ := leaf
  exact (h.2 _ (relevant path) (h.low path)).1 _ edge

def window (q : Nat) (keep : User m → Bool) (lo hi : Nat) : Mask m q :=
  ⟨keep, fun j ↦ decide (lo ≤ j.val+1 ∧ j.val+1 ≤ hi)⟩

def Opened (t : Trace m) (q : Nat) (keep : User m → Bool) (lo hi : Nat) : Prop :=
  ∀ i : Wide.Slot q, Common.Targets (Common.all m) t.log i →
    i.val+1 ≤ hi ∧ Sweep t keep lo i

theorem Opened.covers (h : Opened t q keep lo hi) (c : Coord m q)
    (hit : need q t c = true) : value (window q keep lo hi) c = true := by
  cases c with
  | inl x =>
    obtain ⟨i,asked,leaf⟩ := Common.least_initial.mp hit
    exact (h i asked).2.initial leaf
  | inr j =>
    obtain ⟨i,asked,path⟩ := Common.least_row.mp hit
    exact decide_eq_true ⟨(h i asked).2.low path,
      Upper.covers (fun i ask ↦ (h i ask).1) j hit⟩

theorem Opened.serve (h : Opened t q keep lo hi)
    (wallet : (window q keep lo hi).OutsideWallet t.log k) :
    Serves k t (value (window q keep lo hi)) :=
  fun c ↦ ⟨h.covers c, Labeling.wallet_iff_permitted.mp wallet c⟩

theorem Opened.once (le : challengeCount t.log ≤ 1)
    (hit : Common.Targets (Common.all m) t.log i) (h : Sweep t keep lo i) :
    Opened t q keep lo (i.val+1) := by
  intro j ok
  obtain rfl := Phase.Private.Single.unique le hit ok
  exact ⟨le_rfl,h⟩

end Observe.Windows.Chrono

end Proofs.BeeKEM.Security.Live.Agreement
