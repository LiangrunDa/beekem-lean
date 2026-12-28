module

public import Proofs.BeeKEM.Security.SelectLevelsFoldWallet

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Adaptive

open Public (boundary)

variable {s : GroupAt m P} {g : Public.Group (User m) P} {qs : List (Query (User m))}
    {z : Roster.Event (User m)} {u : User m} {d k a : Nat}

open Scan

variable {I : Public.Inputs (User m) P} {p : P.PK}

def LocalKey (F : Mask m q) (I : Public.Inputs (User m) P) (s : GroupAt m P)
    (u : User m) (p : P.PK) : Prop :=
  (F.initial u = false ∧ p = I.initial u) ∨ ∃ d tree, 0 < d ∧ d < boundary s ∧
    F.row (Repeated.slot q d) = false ∧ p = (I.patch u d tree).personal

theorem Story.archived (log : Story qs (some g)) (auth : Wave.Authentic I g)
    (safe : F.OutsideWallet qs k) (leak : Query.compromise u (g.inbox u) ∈ qs)
    (le : g.rank ≤ q+2) (mem : p ∈ g.net.archive (g.inbox u) u (.last k)) :
    LocalKey F I (some g) u p := by
  obtain ⟨_ | d,kept,key⟩ := List.mem_filterMap.mp mem
  · rw [Network.personal] at key
    split at key
    · rename_i owner
      exact Or.inl ⟨log.initial safe leak kept (Nat.zero_le _),
        (Option.some.inj key).symm.trans (auth.initial.trans (congrArg I.initial owner.symm))⟩
    contradiction
  have hi := (issued_succ_iff.mp (issued_of_kept kept)).1
  have seen := g.sub u hi
  have early : d < g.rank := lt_nextId seen
  obtain ⟨pos,src⟩ := auth.history d seen
  rw [Network.personal] at key
  cases msg : g.net.msg d with
  | add a pk =>
    rw [msg,Wave.Published] at src
    simp only [msg,Message.fresh,Option.bind_some] at key
    split at key
    · rename_i owner
      have add := (log _ rfl d seen u).1.mpr (by rw [msg]; exact owner.symm)
      have old : d ≤ lastAdd qs (g.inbox u) u :=
        Finset.le_sup (f := id) (mem_added.mpr ⟨hi,add⟩)
      exact Or.inl ⟨log.initial safe leak kept (Nat.succ_le_succ old),
        (Option.some.inj key).symm.trans (src.trans (congrArg I.initial owner))⟩
    contradiction
  | remove => simp [msg,Message.fresh] at key
  | update a b ds =>
    rw [msg,Wave.Published] at src
    simp only [msg,Message.fresh,Option.bind_some,src] at key
    split at key
    · rename_i owner
      obtain rfl : a = u := owner
      have free := log.row safe leak kept pos (Nat.le_of_lt_succ (early.trans_le le))
        (by rw [msg]; rfl)
      exact Or.inr ⟨d,_,pos,early,free,(Option.some.inj key).symm⟩
    contradiction

theorem pending_key (I : Public.Inputs (User m) P) (safe : F.OutsideWallet qs k)
    (leak : Query.compromise u (view s u) ∈ qs)
    (empty : issuedAfter qs (view s u) u (lastAdd qs (view s u) u) = 0)
    (mem : p ∈ [I.initial u].take k) : LocalKey F I s u p := by
  refine Or.inl ⟨Bool.eq_false_iff.mpr ?_,List.mem_singleton.mp (List.mem_of_mem_take mem)⟩
  intro yes
  rw [after_adds] at empty
  have zero := Nat.eq_zero_of_le_zero (((safe _ _ leak).1 yes).trans_eq empty)
  simp [zero] at mem

theorem Story.retained (log : Story qs s) (auth : Wave.Verified I s)
    (safe : F.OutsideWallet qs k) (leak : Query.compromise u (view s u) ∈ qs)
    (le : boundary s ≤ q+2) (mem : p ∈ I.retained s k u) :
    LocalKey F I s u p := by
  cases s with
  | none =>
    apply pending_key I safe leak _ mem
    simp [issuedAfter,personalEvents,added,view]
  | some g =>
    rw [Public.Inputs.retained] at mem
    split at mem
    · rename_i empty
      apply pending_key I safe leak _ mem
      simp only [view,Option.elim_some]
      rw [← log.issued_after,empty]
      simp
    exact log.archived (auth g rfl) safe leak le mem

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
