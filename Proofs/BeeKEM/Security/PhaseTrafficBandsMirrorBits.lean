module

public import Proofs.BeeKEM.Security.PhaseTrafficBandsSecure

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

namespace Mirror

open Neighborhood (Sub)
open Common (ValidMask)
open Learning (Replayed)

variable {X Y Z : Mask m q} {c : Book m q r} {l : Fin r}

def retained (q k : Nat) (qs : List (Query (User m))) : Mask m q where
  initial x := decide (∃ v ∈ snapshots qs x,
    Scan.later qs v x (Scan.lastAdd qs v x) < k)
  row i := decide (∃ x : User m, (x,i.val+1) ∈ Scan.updates qs ∧
    ∃ v ∈ snapshots qs x, i.val+1 ∈ v ∧ Scan.issuedAfter qs v x (i.val+1) < k)

theorem retained_initial : (retained q k qs).initial x = true ↔
    ∃ v, Query.compromise x v ∈ qs ∧ Scan.later qs v x (Scan.lastAdd qs v x) < k := by
  simp only [retained,decide_eq_true_eq,mem_snapshots]

theorem retained_row : (retained q k qs).row i = true ↔
    ∃ x, Query.update x (i.val+1) ∈ qs ∧
      ∃ v, Query.compromise x v ∈ qs ∧ i.val+1 ∈ v ∧ Scan.issuedAfter qs v x (i.val+1) < k := by
  simp only [retained,decide_eq_true_eq,mem_snapshots,Scan.mem_updates]

def Active (X : Mask m q) (qs : List (Query (User m))) : Prop :=
  ∀ i, X.row i = true → IsUpdate qs (i.val+1)

theorem active_retained : Active (retained q k qs) qs := by
  intro i hit
  obtain ⟨u,up,_⟩ := retained_row.mp hit
  exact ⟨u,up⟩

theorem active_least {use : Common.Access m} : Active (Common.least q use t) t.log := by
  intro i hit
  obtain ⟨j,target,path⟩ := Common.least_row.mp hit
  cases path with
  | refl => exact target.2
  | tail _ step =>
    obtain ⟨_,u,_,_,_,up,_⟩ := step
    exact ⟨u,up⟩

def flip (X : Mask m q) : Mask m q :=
  ⟨fun x ↦ !X.initial x, fun i ↦ !X.row i⟩

theorem flip_flip (X : Mask m q) : flip (flip X) = X := by
  simp [flip]

theorem sub_flip : Sub X (flip Y) ↔ Sub Y (flip X) := by
  simp only [Neighborhood.Sub,flip,Bool.not_eq_true']
  apply and_congr
  · apply forall_congr'
    intro x
    cases X.initial x <;> cases Y.initial x <;> simp
  · apply forall_congr'
    intro i
    cases X.row i <;> cases Y.row i <;> simp

theorem sub_trans (h : Sub X Y) (g : Sub Y Z) : Sub X Z :=
  ⟨fun x hit ↦ g.1 x (h.1 x hit),fun i hit ↦ g.2 i (h.2 i hit)⟩

theorem wallet_iff : X.OutsideWallet qs k ↔ Sub X (flip (retained q k qs)) := by
  simp only [Neighborhood.Sub,flip,Bool.not_eq_true',Bool.eq_false_iff,Ne,retained_initial,retained_row]
  constructor
  · intro ok
    constructor
    · rintro u mark ⟨v,leak,small⟩
      exact small.not_ge ((ok u v leak).1 mark)
    · rintro i mark ⟨u,up,v,leak,seen,small⟩
      exact small.not_ge ((ok u v leak).2 i mark seen up)
  · intro ok u v leak
    exact ⟨fun mark ↦ le_of_not_gt (fun small ↦ ok.1 u mark ⟨v,leak,small⟩),
      fun i mark seen up ↦ le_of_not_gt (fun small ↦ ok.2 i mark ⟨u,up,v,leak,seen,small⟩)⟩

theorem clear_iff {use : Common.Access m} :
    Common.clear q use k t = true ↔ Sub (Common.least q use t) (flip (retained q k t.log)) := by
  rw [Common.clear,Scan.outsideWallet_iff,wallet_iff]

def matchesBook (t : Transcript (User m)) (c : Book m q r) (X Y : Mask m q) : Prop :=
  Sub X (flip (plain t c)) ∧ Sub Y (plain t c)

theorem page_initial :
    (flip (plain t c)).initial x = true ↔ ∃ l, (c l).1.1 = x ∧ (c l).1.2 ≠ 0 := by
  simp [flip,Bool.eq_false_iff,plain_initial]

theorem page_row (actual : Serial 1 t.log) :
    (flip (plain t c)).row i = true ↔ ∃ l, Query.update (c l).1.1 (i.val+1) ∈ t.log ∧
      (c l).2.1.val ≤ i.val+1 ∧ i.val+1 ≤ (c l).2.2.val := by
  simp only [flip,Bool.not_eq_true',Bool.eq_false_iff,Ne,plain_row c actual]
  push Not
  simp only [and_true]

end Mirror

end Bands
end Traffic
end Proofs.BeeKEM.Security.Live.Phase
