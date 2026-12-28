module

public import Proofs.BeeKEM.Security.PhaseTrafficBandsTable
public import Proofs.BeeKEM.Security.GeneralTimingReal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Traffic

open Wide Wide.Select
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

namespace Bands

open Wide.Select.Common.Pack

variable {r h : Nat}

variable {v : View} {xs : List View}

def Gap (k : Nat) (qs : List (Query (User m))) (x : User m) (s v : View) : Prop :=
  (Scan.personalEvents qs v x \ Scan.personalEvents qs s x).card ≤ k

theorem Gap.recent (gap : Gap k qs x s v) (time : Timeline g qs) (leak : Query.compromise x s ∈ qs)
    (pos : 0 < e) (up : Query.update x e ∈ qs) (miss : e ∉ s) (seen : e ∈ v) :
    Scan.issuedAfter qs v x e < k := by
  obtain ⟨a,b,r,cut⟩ := time.locate leak
  have below := le_of_not_gt (mt (cut.seen_iff pos up).mpr miss)
  have fresh : e ∈ Scan.personalEvents qs v x := Scan.mem_personalEvents.mpr ⟨seen,.inr up⟩
  let after := (Scan.personalEvents qs v x).filter (e < ·)
  have sub : insert e after ⊆ Scan.personalEvents qs v x \ Scan.personalEvents qs s x := by
    intro j hit
    obtain ⟨mem,ge⟩ : j ∈ Scan.personalEvents qs v x ∧ e ≤ j := by
      rcases Finset.mem_insert.mp hit with rfl|h
      · exact ⟨fresh,le_rfl⟩
      · obtain ⟨m,lt⟩ := Finset.mem_filter.mp h
        exact ⟨m,lt.le⟩
    exact Finset.mem_sdiff.mpr ⟨mem,fun h ↦ (below.trans ge).not_gt
      (cut.inside j (Scan.mem_personalEvents.mp h).1)⟩
  have bound := (Finset.card_le_card sub).trans gap
  rw [Finset.card_insert_of_notMem (show e ∉ after by simp [after])] at bound
  exact bound

theorem recent_of_chain (chain : (s :: xs).IsChain (Gap k qs x)) (time : Timeline g qs)
    (leaks : ∀ w ∈ s :: xs, Query.compromise x w ∈ qs)
    (pos : 0 < e) (up : Query.update x e ∈ qs) (miss : e ∉ s)
    (hit : v ∈ s :: xs) (seen : e ∈ v) :
    ∃ w ∈ s :: xs, e ∈ w ∧ Scan.issuedAfter qs w x e < k := by
  induction xs generalizing s with
  | nil =>
    have eq := List.mem_singleton.mp hit
    exact False.elim (miss (eq ▸ seen))
  | cons w xs ih =>
    obtain ⟨step,tail⟩ := List.isChain_cons_cons.mp chain
    by_cases done : e ∈ w
    · exact ⟨w,by simp,done,step.recent time (leaks _ (by simp)) pos up miss done⟩
    have later := (List.mem_cons.mp hit).resolve_left fun eq ↦ miss (eq ▸ seen)
    obtain ⟨u,hu,left,right⟩ := ih tail (fun y h ↦ leaks y (List.mem_cons_of_mem _ h)) done later
    exact ⟨u,List.mem_cons_of_mem _ hu,left,right⟩

theorem chain_interval (log : RealLog g qs)
    (steady : xs.Pairwise (· ⊆ ·)) (chain : xs.IsChain (Gap k qs x))
    (leaks : ∀ w ∈ xs, Query.compromise x w ∈ qs) :
    Interval qs x (held q k qs x xs.toFinset) := by
  cases xs with
  | nil => rw [List.toFinset_nil,held_empty]; exact .empty
  | cons s xs =>
    intro a ha b hb d left right up
    obtain ⟨pos,_,_,v,hv,_,few⟩ := mem_held.mp ha
    obtain ⟨_,bound,ub,w,hw,seen,_⟩ := mem_held.mp hb
    have pos' := pos.trans_le left
    have present : d ∈ w := by
      by_contra missing
      exact right.not_gt (log.later (leaks w (List.mem_toFinset.mp hw)) pos' up missing b seen ub)
    apply mem_held.mpr
    refine ⟨pos',right.trans bound,up,?_⟩
    by_cases early : d ∈ s
    · have sub : s ⊆ v := by
        rcases List.mem_cons.mp (List.mem_toFinset.mp hv) with rfl|hit
        · exact Finset.Subset.refl _
        · exact (List.pairwise_cons.mp steady).1 _ hit
      exact ⟨v,hv,sub early,(Scan.issuedAfter_antitone left).trans_lt few⟩
    obtain ⟨u,hu,found,recent⟩ := recent_of_chain chain log.time leaks pos' up early
      (List.mem_toFinset.mp hw) present
    exact ⟨u,List.mem_toFinset.mpr hu,found,recent⟩

end Bands
end Traffic
end Proofs.BeeKEM.Security.Live.Phase
