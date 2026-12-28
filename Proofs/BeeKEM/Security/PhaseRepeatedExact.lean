module

public import Proofs.BeeKEM.Security.PhaseRepeatedSafe

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Cycles

open Growing Live.Wave IdealSecret

variable {U : Type} {P : Suite} {n k q r j : Nat} {a b : U} {xs : List U}
variable {d i p c f : Nat} {rs : List Nat} {x : U} {s v : View}

theorem marker_predecessor (mem : (p,r) ∈ markers d rs) :
    p = d ∨ ∃ i j, (i,j) ∈ markers d rs ∧ p = i+j+1 := by
  induction rs generalizing d with
  | nil => contradiction
  | cons l ls ih =>
    rw [markers,List.mem_cons] at mem
    rcases mem with eq | rest
    · exact .inl (Prod.mk.inj eq).1
    right
    rcases ih rest with eq | ⟨i,j,old,eq⟩
    · exact ⟨d,l,List.mem_cons_self,eq⟩
    · exact ⟨i,j,List.mem_cons_of_mem _ old,eq⟩

theorem marked (mem : r ∈ rs) (d : Nat) : ∃ p, (p,r) ∈ markers d rs := by
  induction rs generalizing d with
  | nil => contradiction
  | cons l ls ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · exact ⟨d,List.mem_cons_self⟩
    obtain ⟨p,prev⟩ := ih rest (d+l+1)
    exact ⟨p,List.mem_cons_of_mem _ prev⟩

theorem fsu_count {dag : DAG} {qs : List (Query U)} {o : Nat} (positive : 0 < p)
    (proof : FSU dag k qs (p-1) x o) (lastGate : o < p+r) : 0 < k ∧ k ≤ r := by
  obtain ⟨pos,f,steps,head,tail⟩ := proof
  refine ⟨pos,?_⟩
  have sub : Finset.univ.image f ⊆ Finset.Ico p (p+r) := by
    intro u hu
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hu
    have lower := (dag.ranked head).trans_le
      (steps.strictMono.monotone (show (⟨0,pos⟩ : Fin k) ≤ z from Nat.zero_le _))
    have upper : f z ≤ o := (Finset.mem_insert.mp (steps.before_end pos tail z)).elim
      Eq.le (fun h ↦ (dag.ranked h).le)
    exact Finset.mem_Ico.mpr ⟨by omega,upper.trans_lt lastGate⟩
  simpa [Finset.card_image_of_injective _ steps.strictMono.injective] using Finset.card_le_card sub

variable [DecidableEq U] (I : Public.Inputs U P) {g : Public.Group U P}
    (h : Growing.Joined a b xs v (xs.length+4) g)

local notation "start" => (xs.length+6)
local notation "G" => Network.dag (Public.Group.net (last I a g rs))
local notation "Y" => history a b xs g.seen rs

include h

theorem previous (mem : (p,r) ∈ markers start rs) :
    p-1 ∈ g.seen ∪ Finset.Ico start (p+r) ∧ IsUpdate Y (p-1) ∧
      ∃ u c, Query.challenge u c (p-1) ∈ Y := by
  rcases marker_predecessor mem with eq | ⟨i,j,old,eq⟩
  · rw [eq]
    have pair := first_pair a b xs g.seen rs
    exact ⟨Finset.mem_union_left _ h.secondMem,⟨b,pair.2.2.2⟩,b,1,pair.2.1⟩
  · have lo := (marker_bounds old).1
    rw [eq,Nat.add_sub_cancel]
    refine ⟨Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega,by omega⟩),
      ⟨a,List.mem_append_right _ (timeline_rotated old le_rfl)⟩,a,i+j,List.mem_append_right _ ?_⟩
    exact timeline_ask.mpr ⟨rfl,rfl,i,j,old,rfl⟩

theorem required (ok : BeePred G k Y) (mem : r ∈ rs) : 0 < k ∧ k ≤ r := by
  obtain ⟨p,here⟩ := marked mem start
  have lo := (marker_bounds here).1
  obtain ⟨seen,up,u,c,ask⟩ := previous h here
  obtain ⟨o,frontier,before⟩ := ctou_covers (g := G) seen up
  have leak : Query.compromise a (g.seen ∪ Finset.Ico start (p+r)) ∈ Y :=
    (history_leak h.distinct).mpr ⟨rfl,p,r,here,rfl⟩
  have classify := ok.classify ask leak frontier
  have prior := (Finset.mem_insert.mp before).resolve_left classify.2.2.2
  apply fsu_count (by omega) (classify.1.mp prior)
  rcases Finset.mem_union.mp (ctou_seen frontier).1 with old | new
  · have rank : o < g.rank := lt_nextId old
    rw [h.next] at rank
    omega
  exact (Finset.mem_Ico.mp new).2

theorem safe_iff : BeePred G k Y ↔ ∀ r ∈ rs, 0 < k ∧ k ≤ r := by
  refine ⟨fun ok _ mem ↦ required I h ok mem,?_⟩
  cases rs with
  | nil =>
    intro _ u c i hit x s leak
    exact (no_leak h.distinct (by simpa only [history,timeline,List.append_nil] using leak)).elim
  | cons l ls =>
    intro ok
    exact safe I h (ok l List.mem_cons_self).1 (fun _ mem ↦ (ok _ mem).2)

end Cycles
end Proofs.BeeKEM.Security.Live.Phase
