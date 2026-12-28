module

public import Proofs.BeeKEM.Security.PhaseTrafficLongStage
public import Proofs.BeeKEM.Security.GeneralTimingDuties

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.LongWindow

open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Timing
open Pack (Feature Online Serial throughRow)
open Learning.BatchFit.Prune (Between)

variable {m q k e : Nat} {x : User m} {s : View} {i : Wide.Slot q}
    {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}
    {X : Mask m q} {use : Common.Access m}

variable {a : User m} {d c l : Nat} {j : Wide.Slot q}

def Anchored (g : DAG) (qs : List (Query (User m))) (d : Nat) :=
  ∃ c ∈ g.atEvent d, Asked qs c

theorem anchored (ask : Asked qs c) (past : c ∈ g.atEvent d) : Anchored g qs d :=
  ⟨c,past,ask⟩

theorem Anchored.after (h : Anchored g qs d) (safe : BeePred g 0 qs)
    (leak : Query.compromise x s ∈ qs) (mem : e ∈ s) (up : IsUpdate qs e) :
    ∃ l ∈ g.atEvent d, Query.update x l ∈ qs ∧ e < l := by
  obtain ⟨r,here,u,n,asked⟩ := h
  obtain ⟨o,latest,prev⟩ := ctou_covers (g := g) mem up
  rcases safe _ _ _ asked _ _ leak _ latest with fs | pc | cf
  · obtain ⟨pos,_⟩ := fs
    exact (Nat.lt_irrefl _ pos).elim
  · obtain ⟨l,rot,later,inEvent⟩ := pc
    exact ⟨l,g.event_subset (g.event_closed _) here inEvent,rot,
      g.ranked (before_of_at_before prev later)⟩
  · obtain ⟨pos,_⟩ := cf
    exact (Nat.lt_irrefl _ pos).elim

theorem Anchored.unseen (h : Anchored g qs d) (safe : BeePred g 0 qs)
    (leak : Query.compromise x s ∈ qs) (up : Query.update x e ∈ qs)
    (last : Archive.LastRotation g qs d x e) : e ∉ s := by
  intro seen
  obtain ⟨l,prior,rot,le⟩ := h.after safe leak seen ⟨x,up⟩
  exact le.not_ge (last.2 _ prior rot)

def Contact (g : DAG) (qs : List (Query (User m))) (d : Nat) (x : User m) (s : View) :=
  (Renewed qs (g.past d) x ∧ ∃ e ∈ g.past d, Query.update x e ∈ qs ∧ e ∉ s) ∨
  (Anchored g qs d ∧
    (Renewed qs (g.past d) x ∨ (∃ e ∈ s, IsUpdate qs e) ∧ InOrder qs (g.past d) x))

theorem Contact.renewed (h : Contact g qs d x s) (log : Actual g qs)
    (safe : BeePred g 0 qs) (leak : Query.compromise x s ∈ qs)
    (pos : 0 < d) (up : Query.update a d ∈ qs) (ne : x ≠ a) :
    Renewed qs (g.past d) x := by
  rcases h with ⟨fresh,_⟩ | ⟨anchor,fresh | ⟨⟨e,mem,old⟩,early⟩⟩
  · exact fresh
  · exact fresh
  obtain ⟨u,prior,rot,lt⟩ := anchor.after safe leak mem old
  have strict := (Finset.mem_insert.mp prior).resolve_left fun eq ↦
    ne (log.unique _ pos x a (eq ▸ rot) up)
  exact ⟨u,strict,(Nat.zero_le _).trans_lt lt,rot,early _ strict rot⟩

theorem Contact.unseen (h : Contact g qs d x s) (log : EntryLog g qs)
    (safe : BeePred g 0 qs) (leak : Query.compromise x s ∈ qs)
    (pos : 0 < d) (sent : IsUpdate qs d) (up : Query.update x l ∈ qs)
    (last : Archive.LastRotation g qs d x l) : l ∉ s := by
  rcases h with ⟨_,e,prior,rot,new⟩ | ⟨anchor,_⟩
  · intro seen
    have lt := log.later leak (log.past d pos sent _ prior) rot new l seen up
    exact lt.not_ge (last.2 _ (Finset.mem_insert_of_mem prior) rot)
  exact anchor.unseen safe leak up last

def PendingContacts (g : DAG) (qs : List (Query (User m))) (i : Wide.Slot q) :=
  ∀ j, RosterDepends g qs i j → ∀ x s, Query.compromise x s ∈ qs →
    InUse g qs j x → Contact g qs (j.val+1) x s

theorem PendingContacts.initial (h : PendingContacts g qs i) (log : Actual g qs)
    (safe : BeePred g 0 qs) (leak : Query.compromise x s ∈ qs) : ¬ RosterNeeds g qs i x := by
  rintro ⟨u,path,init⟩
  have yes := h u path x s leak (inUse_of_initial init)
  obtain ⟨z,up,ne,_,old⟩ := init.1
  exact old (yes.renewed log safe leak (Nat.succ_pos _) up ne)

theorem PendingContacts.row (h : PendingContacts g qs i) (log : EntryLog g qs)
    (safe : BeePred g 0 qs) (leak : Query.compromise x s ∈ qs) (ask : Asked qs (i.val+1))
    (path : RosterDepends g qs i j) (up : Query.update x (j.val+1) ∈ qs) :
    j.val+1 ∉ s := by
  rcases path.cases_tail with eq | ⟨b,trail,edge⟩
  · subst j
    exact (anchored ask (Finset.mem_insert_self _ _)).unseen safe leak up
      (Archive.LastRotation.self ..)
  have seen := h b trail x s leak (inUse_of_row log.toActual edge up)
  obtain ⟨a,u,sent,_,_,rot,last,_⟩ := edge
  obtain rfl := log.unique _ (Nat.succ_pos _) x u up rot
  exact seen.unseen log safe leak (Nat.succ_pos _) ⟨_,sent⟩ up last

theorem PendingContacts.wallet (h : PendingContacts g qs i) (log : EntryLog g qs)
    (safe : BeePred g 0 qs) (ask : Asked qs (i.val+1)) :
    (rosterLeast g qs i).OutsideWallet qs k := by
  intro u v leak
  exact ⟨fun init ↦ (h.initial log.toActual safe leak (rosterLeast_initial.mp init)).elim,
    fun _ mark mem up ↦ (h.row log safe leak ask (rosterLeast_row.mp mark) up mem).elim⟩

def Contacts (q : Nat) (t : Transcript (User m)) :=
  ∀ i : Wide.Slot q, Checkpoint t.log (i.val+1) → PendingContacts t.dag t.log i

theorem Contacts.clear (h : Contacts q t) (log : EntryLog t.dag t.log)
    (safe : BeePred t.dag 0 t.log) : Clear q t := by
  apply Scan.outsideWallet_iff.mpr
  apply Common.least_wallet_iff.mpr
  intro j hit
  have point := (Common.all_iff _ _).mp hit
  exact (h j point).wallet log safe point.1

theorem Contacts.long (h : Contacts q t) (log : EntryLog t.dag t.log)
    (safe : BeePred t.dag k t.log) (long : t.log.length < k) : Clear q t :=
  h.clear log (Phase.large long safe 0)

theorem Contacts.duties (h : Contacts q t) (log : RealLog t.dag t.log)
    (safe : BeePred t.dag 0 t.log) (pos : 0 < k) (point : Checkpoint t.log (i.val+1)) :
    Duties t.dag t.log k i :=
  duties_of_wallet log pos ((h i point).wallet log.toEntryLog safe point.1)

end Proofs.BeeKEM.Security.Live.Phase.Traffic.LongWindow
