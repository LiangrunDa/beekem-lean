module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsCrossGatherLog

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Cross.Projection.Gather

open SingleChallenge IdealSecret Live.Wave Live.Growing
open Live.Growing.RepeatedRecovery

variable {U Ω : Type} {P : Suite} {n m q k r : Nat} {a x : U} {xs : List U}
    {i j : Nat} {v : View} {g d : Public.Group U P}

variable [DecidableEq U] (I : Public.Inputs U P) (k r : Nat)

def final (d : Public.Group U P) (a : U) (xs : List U) :=
  Broadcast.rolled I r d (a :: xs)

theorem full_run (good : (a :: xs).Nodup) :
    ∃ v d, Run I k (none,∅) (requests a xs r) (some (final I r d a xs),used a xs)
        (log a xs r (final I r d a xs)) ∧ Completed v a xs d := by
  obtain ⟨v,d,early,ok⟩ := Gather.run I k good
  have later := Broadcast.rolled.run I k (used a xs) r ok.active (List.Subset.refl _)
  rw [ok.rank] at later
  exact ⟨v,d,(early.append later).append (Broadcast.expose_run I k (used a xs) _ _),ok⟩

namespace Completed

variable (ok : Completed v a xs d) (good : (a :: xs).Nodup)

local notation "z" => final I r d a xs
local notation "qs" => log a xs r (z)

include ok

theorem present (sent : Source a xs x i) : i ∈ d.seen := by
  rcases sent with guest|⟨_,rfl⟩
  · exact d.closed _ ok.last (ok.sent _ _ guest).1
  exact ok.last

theorem earlier (guest : (x,i) ∈ xs.zipIdx (startIndex xs)) :
    i ∈ (z).net.dag.past (lastIndex xs) ∧ i ∉ v ∧ (z).net.dag.past i = v := by
  have old := (Broadcast.rolled.trail I r d (a :: xs)).old
  change i ∈ (Broadcast.rolled I r d (a :: xs)).net.dag.past _ ∧ _ ∧
    (Broadcast.rolled I r d (a :: xs)).net.dag.past i = _
  rw [old.past _ ok.last,old.past _ (ok.present (Or.inl guest))]
  exact ok.sent _ _ guest

theorem active_final (inside : x ∈ a :: xs) :
    ((z).net.materialize ((z).net.dag.past (lastIndex xs))).Member x := by
  have old := (Broadcast.rolled.trail I r d (a :: xs)).old
  unfold final
  rw [old.past _ ok.last,(old.restrict (d.closed _ ok.last)).materialize]
  exact ok.visible x inside

include good

theorem rotated (inside : x ∈ a :: xs) :
    ∃ lo, Broadcast.Rotated I d.seen x lo r (z) ∧
      ∀ j < r, Query.update x (lo+j) ∈ qs := by
  obtain ⟨lo,done,sent⟩ := Broadcast.rolled.every I r good ok.sync inside
  rw [ok.rank] at sent
  exact ⟨lo,done,fun _ lt ↦ List.mem_append_left _ (List.mem_append_right _ (sent _ lt))⟩

theorem all_seen (inside : x ∈ a :: xs) : d.seen ⊆ (z).inbox x := by
  obtain ⟨_,done,_⟩ := ok.rotated I r good inside
  rw [done.window.view]
  exact Finset.subset_union_left

theorem safe (pos : 0 < k) (le : k ≤ r) : BeePred (z).net.dag k qs := by
  intro u c e ask y s leak o ho
  have row : Source a xs u e := (entry_mem ask).1
  obtain ⟨inside,rfl⟩ : y ∈ a :: xs ∧ s = (z).inbox y := entry_mem leak
  obtain ⟨lo,done,sent⟩ := ok.rotated I r good inside
  exact .inl (done.window.forward sent pos le (ok.present row) ho)

theorem exact_window : BeePred (z).net.dag k qs ↔ 0 < k ∧ k ≤ r := by
  refine ⟨fun pred ↦ ?_,fun h ↦ ok.safe I k r good h.1 h.2⟩
  have pivot : Source a xs a (lastIndex xs) := Or.inr ⟨rfl,rfl⟩
  have sub : startLog a xs ⊆ qs := start_prefix.subset
  have leak : Query.compromise a ((z).inbox a) ∈ qs :=
    List.mem_append_right _ (List.mem_map.mpr ⟨a,List.mem_cons_self,rfl⟩)
  have got := ok.all_seen I r good (x := a) List.mem_cons_self ok.last
  obtain ⟨o,ho,above⟩ := ctou_covers (g := (z).net.dag) got ⟨a,sub pivot.received.1⟩
  have classified := pred.classify (sub pivot.received.2) leak ho
  obtain ⟨pos,_,chain,first,last⟩ := classified.1.mp
    ((Finset.mem_insert.mp above).resolve_left classified.2.2.2)
  have enough := chain.many_after ((z).localClosed a) (ctou_seen ho).1 pos last first
  obtain ⟨lo,done,_⟩ := ok.rotated I r good (x := a) List.mem_cons_self
  have bound : ((rotations qs ((z).inbox a) a).filter (lastIndex xs < ·)) ⊆
      Finset.Ico lo (lo+r) := by
    intro e mem
    obtain ⟨rot,gt⟩ := Finset.mem_filter.mp mem
    have inbox := (mem_rotations.mp rot).1
    rw [done.window.view] at inbox
    refine (Finset.mem_union.mp inbox).resolve_left fun inOld ↦ ?_
    have small : e < d.rank := lt_nextId inOld
    rw [ok.rank] at small
    omega
  exact ⟨pos,by simpa using enough.trans (Finset.card_le_card bound)⟩

end Completed

end Observe.Windows.Cross.Projection.Gather

end Proofs.BeeKEM.Security.Live.Agreement
