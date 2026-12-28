module

public import Proofs.BeeKEM.Security.PhaseRenewPublic
public import Proofs.BeeKEM.Security.PhaseRepeatedRowsHit

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Renew

open Wide Wide.Select Wide.Select.Common.Pack
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}
    {use : Common.Access m}

open Cycles Growing Live.Wave

variable {xs : List (User m)} {rs : List Nat}

def Linked (a : User m) (qs : List (Query (User m))) : Prop :=
  ∀ pre post x s, qs = pre ++ .compromise x s :: post →
    x = a ∧ ∃ j tail, post = .update a (j+1) :: tail

theorem Linked.cons {r : Query (User m)} (h : Linked a qs)
    (clean : ∀ x s, r ≠ .compromise x s) : Linked a (r :: qs) := by
  intro pre post x s eq
  cases pre with
  | nil => exact (clean _ _ (List.cons.inj eq).1).elim
  | cons _ pre => exact h pre _ _ _ (List.cons.inj eq).2

theorem Linked.prepend (h : Linked a qs) {pre : List (Query (User m))}
    (clean : ∀ x s, Query.compromise x s ∉ pre) : Linked a (pre ++ qs) := by
  induction pre with
  | nil => exact h
  | cons r pre ih =>
    apply Linked.cons (ih fun x s mem ↦ clean x s (List.mem_cons_of_mem _ mem))
    exact fun x s eq ↦ clean x s (List.mem_cons.mpr (.inl eq.symm))

theorem Linked.pair (h : Linked a qs) (s : View) (j : Nat) :
    Linked a (.compromise a s :: .update a (j+1) :: qs) := by
  intro pre post x t eq
  cases pre with
  | nil =>
    obtain ⟨ha,tail⟩ := List.cons.inj eq
    exact ⟨(Query.compromise.inj ha).1.symm,_,_,tail.symm⟩
  | cons _ pre =>
    exact (h.cons (r := .update a (j+1)) (by simp)) pre _ _ _ (List.cons.inj eq).2

theorem Linked.timeline (s : View) (rs : List Nat) (pos : 0 < d) :
    Linked a (Cycles.timeline a d s rs) := by
  induction rs generalizing d s with
  | nil =>
    intro pre post x t eq
    simp [Cycles.timeline] at eq
  | cons r rs ih =>
    rw [Cycles.timeline,blockLog,List.append_assoc,List.append_assoc]
    apply Linked.prepend
    · simp only [receipt,List.cons_append,List.nil_append]
      obtain ⟨j,eq⟩ := Nat.exists_eq_succ_of_ne_zero (show d+r ≠ 0 by omega)
      rw [eq]
      exact Linked.pair (Linked.cons (ih _ (by omega)) (by simp)) _ _
    intro x t mem
    obtain ⟨_,_,eq⟩ := turns_only _ _ _ mem
    contradiction

theorem Linked.history (good : (a :: b :: xs).Nodup) :
    Linked a (Cycles.history a b xs s rs) :=
  (Linked.timeline _ _ (Nat.succ_pos _)).prepend (fun _ _ ↦ no_leak good)

theorem monitor_iff : Rows.monitor false qs = true ↔
    ∃ pre x s, qs = pre ++ [.compromise x s] := by
  constructor
  · induction qs using List.reverseRecOn with
    | nil => intro eq; contradiction
    | append_singleton pre r _ =>
      simp only [Rows.monitor,List.foldl_append,List.foldl_cons,List.foldl_nil]
      cases r <;> try intros; contradiction
      exact fun _ ↦ ⟨_,_,_,rfl⟩
  · rintro ⟨pre,x,s,rfl⟩
    simp only [Rows.monitor,List.foldl_append,List.foldl_cons,List.foldl_nil,Rows.flag]

theorem Linked.recent {pre post : List (Query (User m))} (h : Linked a (pre ++ post)) :
    Recent a 1 pre ↔ Rows.monitor false pre = true := by
  rw [monitor_iff]
  constructor
  · rintro ⟨start,wait,s,rfl,zero⟩
    rw [List.append_assoc,List.cons_append] at h
    obtain ⟨_,j,tail,eq⟩ := h start _ _ _ rfl
    cases wait with
    | nil => exact ⟨_,_,_,rfl⟩
    | cons r wait =>
      have first : r = .update a (j+1) := (List.cons.inj eq).1
      simp [first,turn] at zero
  · rintro ⟨start,x,s,rfl⟩
    rw [List.append_assoc,List.cons_append,List.nil_append] at h
    obtain ⟨rfl,_⟩ := h start _ _ _ rfl
    exact ⟨_,[],_,rfl,Nat.zero_lt_one⟩

end Renew
end Proofs.BeeKEM.Security.Live.Phase
