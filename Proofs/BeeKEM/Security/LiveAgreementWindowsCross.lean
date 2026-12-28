module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsOnly
public import Proofs.BeeKEM.Security.GeneralSelectMiddle
public import Proofs.BeeKEM.Security.GeneralSelectBoundary
public import Proofs.BeeKEM.Security.CommonIntervalTiming

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Cross

open IdealSecret SingleChallenge Wide Wide.Select
open Wide.Select.Timing

variable {m q n k d : Nat} {g : DAG} {qs : List (Query (User m))}
  {x : User m} {s : View} {i a b j : Wide.Slot q} {use : Common.Access m}
  {t : Transcript (User m)}

def count (g : DAG) (qs : List (Query (User m))) (x : User m) (j : Wide.Slot q) : Nat :=
  counter qs (g.atEvent (j.val+1)) x

def Touches (g : DAG) (qs : List (Query (User m))) (x : User m) (s : View)
    (j : Wide.Slot q) : Prop :=
  RosterNeeds g qs j x ∨ ∃ u, RosterDepends g qs j u ∧ u.val+1 ∈ s ∧
    Query.update x (u.val+1) ∈ qs

theorem Touches.up (child : Touches g qs x s b) (edge : RosterRow g qs a b) :
    Touches g qs x s a := by
  rcases child with ⟨j,path,init⟩ | ⟨j,path,seen,rot⟩
  · exact .inl ⟨j,path.head edge,init⟩
  exact .inr ⟨j,path.head edge,seen,rot⟩

structure Edge (g : DAG) (qs : List (Query (User m))) (x : User m) (s : View)
    (i a b : Wide.Slot q) : Prop where
  path : RosterDepends g qs i a
  step : RosterRow g qs a b
  used : Touches g qs x s b
  fresh : counter qs s x < count g qs x a
  past : count g qs x b ≤ counter qs s x
  unread : ¬ Asked qs (b.val+1)

def Boundary (g : DAG) (qs : List (Query (User m))) (k : Nat)
    (x : User m) (s : View) (i : Wide.Slot q) : Prop :=
  ∀ a b, Edge g qs x s i a b → Interval g qs k (count g qs x b) x s

theorem Boundary.gap (passed : Boundary g qs k x s i) (log : EntryLog g qs)
    (safe : BeePred g k qs) (point : Checkpoint qs (i.val+1))
    (leak : Query.compromise x s ∈ qs) (seen : ∃ e ∈ s, IsUpdate qs e)
    (path : RosterDepends g qs i j) (need : Touches g qs x s j) :
    Gap k (count g qs x j) (counter qs s x) := by
  induction path with
  | refl => exact point.gap log safe leak seen
  | @tail a b via edge ih =>
    rcases ih (need.up edge) with newer | early
    · rcases lt_or_ge (counter qs s x) (count g qs x b) with late | old
      · exact .inl late
      by_cases hit : Asked qs (b.val+1)
      · obtain ⟨_,u,_,_,_,up,_⟩ := edge
        exact Checkpoint.gap ⟨hit,Nat.succ_pos _,u,up⟩ log safe leak seen
      exact (passed a b ⟨via,edge,need,newer,old,hit⟩).gap log safe leak
    · have le : count g qs x b ≤ count g qs x a :=
        counter_depends (Relation.ReflTransGen.single edge.required)
      exact .inr ((Nat.add_le_add_right le k).trans early)

def First (g : DAG) (qs : List (Query (User m))) (k : Nat)
    (x : User m) (s : View) (i : Wide.Slot q) : Prop :=
  let r := Timing.rank qs s x (Scan.lastAdd qs s x)
  Interval g qs k r x s ∨
    ((∃ e ∈ s, IsUpdate qs e) ∧ ∃ j, RosterDepends g qs i j ∧ RosterInitial g qs j x ∧
      r ≤ count g qs x j ∧ count g qs x j ≤ counter qs s x)

theorem First.enough (init : First g qs k x s i) (passed : Boundary g qs k x s i)
    (log : EntryLog g qs) (safe : BeePred g k qs) (point : Checkpoint qs (i.val+1))
    (leak : Query.compromise x s ∈ qs) :
    k ≤ Scan.later qs s x (Scan.lastAdd qs s x) := by
  have sum := Timing.rank_add (qs := qs) (s := s) (x := x) (r := Scan.lastAdd qs s x)
  rcases init with ok | ⟨seen,j,path,leaf,below,above⟩
  · have gap := ok.gap log safe leak
    unfold Gap at gap
    omega
  · have gap := (passed.gap log safe point leak seen path (.inl ⟨j,.refl,leaf⟩)).resolve_left
      above.not_gt
    omega

def Rule (g : DAG) (qs : List (Query (User m))) (k : Nat) (i : Wide.Slot q) : Prop :=
  ∀ x s, Query.compromise x s ∈ qs → Boundary g qs k x s i ∧
    (RosterNeeds g qs i x → First g qs k x s i)

theorem Rule.wallet (rule : Rule g qs k i) (log : EntryLog g qs)
    (safe : BeePred g k qs) (point : Checkpoint qs (i.val+1)) :
    (rosterLeast g qs i).OutsideWallet qs k := by
  intro x s leak
  obtain ⟨edge,leaf⟩ := rule x s leak
  constructor
  · intro marked
    exact (leaf (rosterLeast_initial.mp marked)).enough edge log safe point leak
  intro j marked seen up
  have gap := edge.gap log safe point leak ⟨_,seen,x,up⟩ (rosterLeast_row.mp marked)
    (.inr ⟨j,.refl,seen,up⟩)
  refine le_trans ?_ Scan.later_le
  rw [Scan.later_eq]
  exact (log.gap_iff_after (log.toActual.event (Nat.succ_pos _) ⟨x,up⟩)
    (log.toActual.snapshot leak) (Archive.LastRotation.self _ _ _ _) up).mp gap seen

def Checked (q : Nat) (use : Common.Access m) (k : Nat) (t : Transcript (User m)) : Prop :=
  ∀ i : Wide.Slot q, Common.Targets use t.log i → Rule t.dag t.log k i

theorem Checked.clear (ok : Checked q use k t) (log : EntryLog t.dag t.log)
    (safe : BeePred t.dag k t.log) : Common.clear q use k t = true := by
  rw [Common.clear,Scan.outsideWallet_iff,Common.least_wallet_iff]
  exact fun i hit ↦ (ok i hit).wallet log safe (Common.Targets.checkpoint hit)

end Observe.Windows.Cross

end Proofs.BeeKEM.Security.Live.Agreement
