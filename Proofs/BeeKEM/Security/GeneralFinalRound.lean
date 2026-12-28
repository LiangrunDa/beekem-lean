module

public import Proofs.BeeKEM.Security.GeneralWideOutside

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Archive

open SingleChallenge IdealSecret

variable {U Ω : Type} {P : Suite} {n k r c i j ctr : Nat} {s : View}
  {x a : U} {qs : List (Query U)} {g : DAG}

def LastRotation (g : DAG) (qs : List (Query U)) (c : Nat) (x : U) (i : Nat) : Prop :=
  i ∈ g.atEvent c ∧ ∀ j ∈ g.atEvent c, Query.update x j ∈ qs → j ≤ i

def FinalRound (g : DAG) (qs : List (Query U)) (r c : Nat) : Prop :=
  ∀ x i, Query.update x i ∈ qs → r < i → i ≤ c → LastRotation g qs c x i

def OutsideOrLast (g : DAG) (qs : List (Query U)) (k r c : Nat) : Prop :=
  ∀ x s, Query.compromise x s ∈ qs → c ∉ s →
    ∀ i ∈ s, Query.update x i ∈ qs → r < i → i ≤ c →
      LastRotation g qs c x i ∨ k ≤ ((Security.rotations qs s x).filter (i < ·)).card

theorem LastRotation.self (g : DAG) (qs : List (Query U)) (c : Nat) (x : U) :
    LastRotation g qs c x c :=
  ⟨Finset.mem_insert_self .., fun _ hj _ ↦ (Finset.mem_insert.mp hj).elim Eq.le
    (fun past ↦ (g.ranked past).le)⟩

theorem FinalRound.single (g : DAG) (qs : List (Query U)) (c : Nat) :
    FinalRound g qs (c-1) c := by
  intro x i _ late le
  obtain rfl : i = c := by omega
  exact LastRotation.self _ _ _ _

theorem FinalRound.of_once
    (seen : ∀ x i, Query.update x i ∈ qs → r < i → i ≤ c → i ∈ g.atEvent c)
    (once : ∀ x i j, Query.update x i ∈ qs → Query.update x j ∈ qs →
      r < i → i < j → j ≤ c → False) : FinalRound g qs r c := by
  intro x i rot late le
  refine ⟨seen x i rot late le, ?_⟩
  intro j hj up
  have bound := (LastRotation.self g qs c x).2 j hj up
  exact le_of_not_gt fun lt ↦ once x i j rot up late lt bound

theorem FinalRound.weaken (h : FinalRound g qs r c) (le : r ≤ j) : FinalRound g qs j c :=
  fun x i rot late ↦ h x i rot (le.trans_lt late)

theorem FinalRound.outside_or_last (h : FinalRound g qs r c) : OutsideOrLast g qs k r c :=
  fun x _ _ _ i _ rot late le ↦ .inl (h x i rot late le)

theorem Outside.outside_or_last (h : Outside qs k r c) : OutsideOrLast g qs k r c :=
  fun x s hx missing i hi rot late le ↦ .inr (h x s hx missing i hi rot late le)

variable [DecidableEq U] (D : Data U Ω P n) (k : Nat) (ω : Coins Ω (Bits n))
  (w : Nat → Bool) (A : Game.Player U (Response U P n))

local notation "t" => Game.run (Source.game (Controller.source (Data.controller D))) A k w ω
local notation "y" => Controller.final (Data.controller D) A k w ω

theorem count_of_last (safe : BeePred (t).dag k (t).log)
    (challenge : Query.challenge a ctr c ∈ (t).log) (up : IsUpdate (t).log c)
    (hx : Query.compromise x s ∈ (t).log) (hi : i ∈ s)
    (rot : Query.update x i ∈ (t).log)
    (last : LastRotation (t).dag (t).log c x i) :
    k ≤ ((Security.rotations (t).log s x).filter (i < ·)).card := by
  obtain ⟨sub, closed⟩ := view_of_compromise D k ω w A hx
  have safe' : BeePred (y).net.dag k (t).log := by
    rw [D.controller.final_graph]
    exact safe
  have last' : LastRotation (y).net.dag (t).log c x i := by
    rw [D.controller.final_graph]
    exact last
  have pos := (D.numbered.present _ _ (sub hi)).1
  have le := (LastRotation.self (y).net.dag (t).log c x).2 i last'.1 rot
  obtain ⟨u, hu⟩ := up
  have hc := ((recorded D k ω w A).updates u c hu).resolve_left (pos.trans_le le).ne'
  let events := processed D k ω w A
  have inside : i ∈ Security.rotations events s x :=
    mem_rotations.mpr ⟨hi, operationLog.update.mpr ⟨rot, sub hi⟩⟩
  have smaller : Security.rotations events s x ⊆ Security.rotations (t).log s x := by
    intro j hj
    obtain ⟨mem, event⟩ := mem_rotations.mp hj
    exact mem_rotations.mpr ⟨mem, (operationLog.update.mp event).1⟩
  by_contra! small
  have size : ((Security.rotations events s x).filter (i < ·)).card < k :=
    lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset_filter _ smaller)) small
  obtain ⟨j, hj, lt, hsub⟩ :=
    (safe'.operations (y).closed).rotation_separation closed (ordered D k ω w A x)
      (operationLog.challenge.mpr ⟨challenge, hc.1⟩)
      (operationLog.compromise.mpr ⟨hx, sub⟩) ((mem_newest inside).mpr size) last'.1
  exact ((y).net.dag.ranked lt).not_ge (last'.2 j hsub (operationLog.update.mp hj).1)

theorem outside_or_last (safe : BeePred (t).dag k (t).log)
    (challenge : Query.challenge a ctr c ∈ (t).log) (up : IsUpdate (t).log c)
    (ok : OutsideOrLast (t).dag (t).log k r c) : Outside (t).log k r c := by
  intro x s hx missing i hi rot late le
  exact (ok x s hx missing i hi rot late le).elim
    (count_of_last D k ω w A safe challenge up hx hi rot) id

theorem outside_of_round (safe : BeePred (t).dag k (t).log)
    (challenge : Query.challenge a ctr c ∈ (t).log) (up : IsUpdate (t).log c)
    (ok : FinalRound (t).dag (t).log r c) : Outside (t).log k r c :=
  outside_or_last D k ω w A safe challenge up ok.outside_or_last

end Proofs.BeeKEM.Security.Live.Archive

namespace Proofs.BeeKEM.Security.Live.Wide

open IdealSecret SingleChallenge

variable {P : Suite} {n m q h ctr : Nat} {a : User m}
  (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
  (f : Transform (Draw P m q h) n) (k : Nat) (ω : Coins (Draw P m q h) (Bits n))
  (w : Nat → Bool) (A : Player P n m) (i : Slot q) (r : Nat)

local notation "D" => generate m q h hh K e
local notation "B" => Data.adapt D f k (Prod.fst ω) w A
local notation "run" => Game.run (Source.game (Data.derived D f)) A k w ω

theorem held_outside_or_last (queries : Game.QueryBound A (q+1))
    (safe : BeePred (run).dag k (run).log)
    (challenge : Query.challenge a ctr (i.val+1) ∈ (run).log)
    (up : IsUpdate (run).log (i.val+1))
    (ok : Archive.OutsideOrLast (run).dag (run).log k r (i.val+1)) :
    ∀ x z, (x,z) ∈ Archive.snapshots D k ω w B → ∀ p ∈ z.held.map Prod.fst,
      ∃ dst : Address m q h, ¬ Origin.InSegment r (i.val+1) dst ∧ table ω.1 dst = p := by
  apply held_outside hh K e f k ω w A i r queries safe challenge up
  rw [Data.adapt_run] at safe challenge up ok ⊢
  exact Archive.outside_or_last D k ω w B safe challenge up ok

theorem held_outside_round (queries : Game.QueryBound A (q+1))
    (safe : BeePred (run).dag k (run).log)
    (challenge : Query.challenge a ctr (i.val+1) ∈ (run).log)
    (up : IsUpdate (run).log (i.val+1))
    (ok : Archive.FinalRound (run).dag (run).log r (i.val+1)) :
    ∀ x z, (x,z) ∈ Archive.snapshots D k ω w B → ∀ p ∈ z.held.map Prod.fst,
      ∃ dst : Address m q h, ¬ Origin.InSegment r (i.val+1) dst ∧ table ω.1 dst = p :=
  held_outside_or_last hh K e f k ω w A i r queries safe challenge up ok.outside_or_last

theorem held_off_target (queries : Game.QueryBound A (q+1))
    (safe : BeePred (run).dag k (run).log)
    (challenge : Query.challenge a ctr (i.val+1) ∈ (run).log)
    (up : IsUpdate (run).log (i.val+1)) :
    ∀ x z, (x,z) ∈ Archive.snapshots D k ω w B → ∀ p ∈ z.held.map Prod.fst,
      ∃ dst : Address m q h, ¬ Origin.InSegment i.val (i.val+1) dst ∧ table ω.1 dst = p :=
  held_outside_round hh K e f k ω w A i i.val queries safe challenge up
    (Archive.FinalRound.single _ _ (i.val+1))

end Proofs.BeeKEM.Security.Live.Wide
