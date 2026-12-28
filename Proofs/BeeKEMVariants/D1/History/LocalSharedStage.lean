module

public import Proofs.BeeKEMVariants.D1.History.LocalSharedSend

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1LocalShared

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady

variable {U : Type} [DecidableEq U] {o a b x y z : U} {g h f : History U} {s t : Ledger.State U}
    {i j k n m r w : ℕ} {K H F L : View} {R : Finset U} {e : Event U} {u : Fin w ↪ ℕ}

variable {addr : Fin w → U × ℕ} {p : Population U w r} {K' : Fin r → View}
    {X Y : Input r w} {order : List (Fin r)} {num : Fin r → ℕ}

variable (d : Schedule p) (X : Input r w)

def prep :=
  d.initial ++ d.loading X (fun _ ↦ ∅) ++ announcements p (List.finRange r)

def formed := execute p (prep d X)

def number (i : Fin r) := 2+4*w+6*r+i.val

theorem prepared :
    SentAll (d.loaded X (fun _ ↦ ∅)) p d.old d.common d.num X (List.finRange r) := by
  obtain ⟨quiet,picked⟩ := d.loading_ok X (fun _ ↦ ∅)
  exact send_all ((Ledger.run_progress _ _).owner d.owner) (quiet.small d.prepared.main.small)
    (List.nodup_finRange r) (fun i _ ↦ picked i) (fun i _ ↦
      congrArg (· + 1) (quiet.count d.owner (p.a i)))

theorem formed_eq :
    formed d X = Ledger.run (d.loaded X (fun _ ↦ ∅)) (announcements p (List.finRange r)) := by
  rw [formed,prep,execute,Ledger.run_append,Ledger.run_append]
  rfl

theorem prepared_ok : Accepted (Ledger.init p.root) (prep d X) := by
  have pre := d.allowed.append (d.loading_ok X (fun _ ↦ ∅)).1.accepted
  apply pre.append
  rw [Ledger.run_append]
  exact (prepared d X).accepted

theorem prepared_later : Ledger.Progress (execute p d.initial) (formed d X) := by
  rw [formed_eq]
  exact (Ledger.run_progress _ _).trans (Ledger.run_progress _ _)

theorem prepared_rank : (formed d X).hist.rank = 2+4*w+7*r := by
  rw [formed_eq,(prepared d X).rank,Schedule.loaded,(d.loading_ok X (fun _ ↦ ∅)).1.rank,
    d.count,List.length_finRange]
  omega

theorem prepared_small : Small (formed d X).hist := by
  rw [formed_eq]
  exact (prepared d X).small

theorem prepared_row (i : Fin r) :
    let before := Ledger.run (d.loaded X (fun _ ↦ ∅))
      (announcements p ((List.finRange r).take i.val))
    Ledger.plan before (.update (p.a i)) = .publish (.update (p.a i)) ∧
    Posted (formed d X) p d.old d.common d.num X i (number (w := w) i) := by
  rw [formed_eq]
  have row := (prepared d X).atRow _ i _ (Schedule.split i)
  rw [List.length_take,List.length_finRange,min_eq_left i.isLt.le] at row
  have rank : (d.loaded X (fun _ ↦ ∅)).hist.rank = 2+4*w+6*r :=
    (d.loading_ok X (fun _ ↦ ∅)).1.rank.trans d.count
  rw [rank] at row
  exact row

theorem old_box (j : Fin r) : (formed d X).hist.inbox (p.b j) = d.common j := by
  rw [formed_eq,(prepared d X).untouched _ (fun _ _ ↦ Ne.symm (p.sep.disjoint _ _)),
    ((d.loading_ok X (fun _ ↦ ∅)).2 j).pair.right]
  simp

theorem not_included (i j : Fin r) (Z : Finset (Fin w)) :
    number (w := w) i ∉ d.common j ∪ Z.map d.old := by
  have waiting := d.waiting j
  have seen := (waiting.couple.roster.select waiting.stock Z).sub
  intro h
  have lt := (execute p d.initial).hist.before (seen h)
  rw [d.count] at lt
  unfold number at lt
  omega

end BeeKEMVariants.Dynamic.D1LocalShared
