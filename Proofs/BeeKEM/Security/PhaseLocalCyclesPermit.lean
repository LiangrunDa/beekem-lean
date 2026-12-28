module

public import Proofs.BeeKEM.Security.PhaseLocalCyclesLinks

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace LocalCycles

open Growing Live.Wave Wide Wide.Select Wide.Select.Common.Pack

variable {m n k r e j o c d : Nat} {P : Suite}
    {a b x y u : User m} {xs work : List (User m)}
    {t w : Row (User m)} {rows : List (Row (User m))}
    {g : DAG} {s : View} {qs pre post : List (Query (User m))}

open Timing Renew Renew.BranchRule

def policy (m c : Nat) : Renew.Policy m := ⟨c,fun _ ↦ some 1⟩

theorem assigned (links : Linked c [] (pre ++ .compromise y s :: post))
    (late : c < e) (ok : Eligible (policy m c) pre x e) : Checkpoint pre e := by
  rcases ok with early | limitless | ⟨d,before,after,lim,rfl,left,rest,v,rfl,len⟩
  · exact (late.not_ge early).elim
  · contradiction
  have size : d = 1 := (Option.some.inj lim).symm
  subst d
  have pair := links left (.compromise x v) (rest ++ .update x e :: (after ++ .compromise y s :: post))
    (by simp)
  obtain ⟨_,f,j,tail,positive,eq⟩ := pair
  cases rest with
  | nil =>
    obtain ⟨same,more⟩ := List.cons.inj eq
    have id := (Query.update.inj same).2
    subst f
    cases after with
    | nil => simp at more
    | cons z after =>
      obtain ⟨rfl,_⟩ := List.cons.inj more
      exact ⟨⟨x,j,by simp⟩,positive,x,by simp⟩
  | cons z zs =>
    obtain ⟨rfl,_⟩ := List.cons.inj eq
    cases f with
    | zero => contradiction
    | succ f => simp [turn] at len

theorem snapshot (links : Linked c [] (pre ++ .compromise x s :: post)) (got : c ∈ s)
    (enrolled : ∀ e u, Query.add u x e ∈ pre → e ≤ c) :
    SnapshotOK (policy m c) pre x s := by
  let found := s ∩ Scan.points pre
  have point : Checkpoint pre c := (links pre (.compromise x s) post rfl).1
  have base : c ∈ found := Finset.mem_inter.mpr ⟨got,Scan.mem_points.mpr point⟩
  have nonempty : found.Nonempty := ⟨_,base⟩
  have mem := Finset.mem_inter.mp (found.max'_mem nonempty)
  have high := Finset.le_max' found c base
  refine ⟨_,Scan.mem_points.mp mem.2,mem.1,fun e _ u add ↦ (enrolled e u add).trans high,?_⟩
  intro e seen _ eligible
  rcases le_or_gt e c with early | late
  · exact early.trans high
  exact Finset.le_max' found _ (Finset.mem_inter.mpr
    ⟨seen,Scan.mem_points.mpr (assigned links late eligible)⟩)

theorem challenge (links : Linked c [] (pre ++ .challenge x j e :: post))
    (serial : Serial 1 (pre ++ .challenge x j e :: post)) :
    Permit (policy m c) g pre (.challenge x j e) := by
  obtain ⟨before,eq,ok⟩ := links pre (.challenge x j e) post rfl
  change pre = _ at eq
  subst pre
  intro pos
  refine ⟨⟨.update x e,by simp,rfl⟩,?_⟩
  intro y up
  have same : x = y :=
    (Query.update.inj (serial.unique (a := .update x e) (by simp) (List.mem_append_left _ up) pos rfl)).1
  subst y
  rcases ok with rfl | ⟨left,s,rfl⟩
  · exact .inl le_rfl
  exact .inr (.inr ⟨1,_,[],rfl,rfl,left,[],s,rfl,by simp⟩)

theorem submit (single : Isolated g (pre ++ .update x e :: post) c)
    (serial : Serial 1 (pre ++ .update x e :: post)) :
    Submit (policy m c) g pre x e := by
  intro _ _ y ne _ j seen rot _
  apply Or.inl
  by_contra above
  have late : c < j := Nat.lt_of_not_ge above
  have known := single x e (late.trans (g.ranked seen)) (by simp) j seen late
  exact ne (Query.update.inj (serial.unique (List.mem_append_left _ rot) known
    (Nat.zero_lt_of_lt late) rfl)).1

theorem Ordered.permitted (track : Ordered a b xs r g rows) :
    LocalRule (policy m (base xs)) g (history a b xs r rows) := by
  intro pre z post eq
  have links := linked track.good track.valid
  have serial := track.serial
  have single := track.single
  rw [eq] at links serial single
  cases z with
  | update x e => exact submit single serial
  | challenge x j e => exact challenge links serial
  | compromise x s =>
    apply snapshot links
    · have mem : Query.compromise x s ∈ history a b xs r rows := by rw [eq]; simp
      obtain ⟨t,ht,_,rfl⟩ := leaks track.good mem
      exact Finset.mem_union_left _ (track.valid _ ht).common
    intro i u add
    apply Nat.le_of_lt
    apply invited track.good (x := u) (y := x) (r := r) (rows := rows)
    rw [eq]
    exact List.mem_append_left _ add
  | _ => trivial

end LocalCycles
end Proofs.BeeKEM.Security.Live.Phase
