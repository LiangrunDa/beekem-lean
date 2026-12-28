module

public import Proofs.BeeKEM.Security.PhaseTrafficClockNameBatchOrdinal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.ClockRows.Names

open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Serial throughRow)
open Learning.BatchFit.Prune
open Learning.HeldOut (Trace)
open Cost (Tick ViewBound)
open ScanRows.Intervals.Breaks (Truth)

namespace Batch

namespace Order

open Polar.Stagger (author)
open Pack (endsAt)

variable {m q k r d e : Nat} {s i j a b u v : Wide.Slot q} {x y z : User m}
    {t w : Trace m} {qs ys : List (Query (User m))}

variable {F : Feature m q 2}

def entry : Query (User m) → Option (User m)
  | .add _ y (_+1) => some y
  | _ => none

def rank (x : User m) : List (Query (User m)) → Nat
  | [] => 1
  | a :: xs =>
    match entry a with
    | none => rank x xs
    | some y => if x = y then 1 else rank x xs + 1

theorem rank_pos (xs : List (Query (User m))) (x : User m) : 0 < rank x xs := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons a xs ih =>
    rw [rank]
    split
    · exact ih
    split <;> omega

theorem rank_le (xs : List (Query (User m))) (x : User m) : rank x xs ≤ xs.length+1 := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    rw [rank,List.length_cons]
    split
    · omega
    split <;> omega

theorem same (log : List.Forall₂ Weakens qs ys) : rank x qs = rank x ys := by
  induction log with
  | nil => rfl
  | cons head _ ih =>
    cases head with
    | same r => rw [rank,rank,ih]
    | hide => exact ih

theorem rank_empty (none : ∀ u y e, Query.add u y (e+1) ∉ qs) : rank x qs = 1 := by
  induction qs with
  | nil => rfl
  | cons a xs ih =>
    have no : entry a = Option.none := by
      cases a <;> try rfl
      rename_i u y e
      cases e with
      | zero => rfl
      | succ e => exact (none u y e List.mem_cons_self).elim
    rw [rank,no]
    exact ih (fun u y e hu ↦ none u y e (List.mem_cons_of_mem _ hu))

theorem of_earlier (log : Serial d qs)
    (early : ∀ u y e, Query.add u y (e+1) ∈ qs → e ≤ i.val) :
    rank x (throughRow i qs) = rank x qs := by
  induction qs generalizing d with
  | nil => rfl
  | cons a xs ih =>
    suffices equal : rank x (if endsAt i a then [] else throughRow i xs) = rank x xs by
      rw [throughRow,rank,rank,equal]
    split
    · rename_i stop
      exact (rank_empty (fun u y e hu ↦ by
        have le := early u y e (List.mem_cons_of_mem _ hu)
        have lt := log.lt_tail hu (Nat.succ_pos _)
        rw [(Pack.endsAt_iff i a).mp stop] at lt
        exact (Nat.not_lt_of_ge (Nat.succ_le_succ le)) lt)).symm
    have tail : ∃ d, Serial d xs := log.elim (fun h ↦ ⟨_,h.2⟩) (fun h ↦ ⟨_,h.2⟩)
    exact ih tail.choose_spec (fun u y e hu ↦ early u y e (List.mem_cons_of_mem _ hu))

def bit (m q : Nat) : Feature m q 2 where
  get _ xs := match author xs.getLast? with
    | none => 0
    | some x => if rank x xs ∣ tick x xs then 1 else 0

def rates (qs : List (Query (User m))) : User m → Nat := fun x ↦ rank x qs

theorem stable : Stable (bit m q) := by
  intro i xs ys log
  simp only [bit,Polar.Stagger.last log]
  cases author ys.getLast? with
  | none => rfl
  | some x => simp only [same log,tick_eq log]

def Enrolled (qs : List (Query (User m))) : Prop :=
  ∀ a y e x j, Query.add a y (e+1) ∈ qs → Query.update x (j+1) ∈ qs → e < j

theorem periodic (log : Serial 1 t.log) (early : Enrolled t.log) :
    Periodic (bit m q) t (rates t.log) := by
  intro i x up
  have sub := of_earlier (x := x) (i := i) log fun u y e hu ↦
    (early u y e x i.val hu up).le
  simp only [bit,label,(log.last_update x).mpr up,author,sub,ordinal,rates]
  split <;> simp_all only [zero_ne_one]

def Rounds (q : Nat) (t : Trace m) : Prop :=
  Enrolled t.log ∧ Batches (rates t.log) q t

theorem Rounds.delivered (h : Rounds q t) (good : Truth t) : Delivered (bit m q) t :=
  (periodic good.ground.serial h.1).delivered good (rank_pos t.log) h.2

end Order

end Batch

end Proofs.BeeKEM.Security.Live.Phase.Traffic.ClockRows.Names
