module

public import Proofs.BeeKEM.Security.LiveGrowingRecoverMask

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.Recovery

open IdealSecret SingleChallenge Wide

variable {P : Suite} {m n q h r k : Nat} {a b : User m} {xs : List (User m)}
    {i : Wide.Slot q} {g d : Public.Group (User m) P}
    {v : BeeKEM.Sample (User m) P} (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (x : Draw P m q h)

local notation "D" => generate m q h hh K e
local notation "z" => Growing.finish (Data.publicInputs D x) a b d r
local notation "hist" => log a b xs r (Public.Group.inbox z a) (Public.Group.inbox z b)

theorem registered (trace : Timeline D x r a b xs g d) (net : v.net = (z).net)
    (within : Origin.Allocated hh x v)
    (logged : ∀ op ∈ v.seen, ∀ a τ, v.ops op = .update a τ → Query.update a op ∈ hist)
    (which : i.val+1 = xs.length+4 ∨ i.val+1 = xs.length+5) :
    (choose a i).Registered hh x v := by
  intro op mem u τ up picked t j lt p hp
  have late : 2 ≤ i.val := by omega
  obtain ⟨lo, hi⟩ := (selected a i _ late).mp picked
  obtain ⟨pos, lim⟩ := within.bound op mem
  rw [Repeated.slot_val lim, Nat.sub_add_cancel pos] at lo hi
  have cases := update_range (logged op mem u τ up) lo (by omega)
  have height : t.depth < h := (within.row op mem u τ up).1
  rcases cases with ⟨eq, rfl⟩ | later
  · subst u
    obtain ⟨old, tree⟩ := trace.healing
    have shape : t = two a b old ((D).initial x b) := by
      unfold t
      rw [net, tree]
    rw [shape] at lt hp
    rw [two.peers _ _ _ _ _ j lt, List.mem_singleton] at hp
    have ne : b ≠ a := fun eq ↦ (List.nodup_cons.mp trace.prepared.distinct).1 (by simp [eq])
    split at hp
    · exact .inl ⟨b, decide_eq_true ne, hp⟩
    · exact .inr (.inl hp)
  · have lev : Levels (Source D x a) t := by
      unfold t
      rw [net]
      exact trace.shared later
    rcases lev.peers (materialize_fits _ _).perfect lt hp with
        dummy | ⟨l, le, init | source⟩
    · exact .inr (.inl dummy)
    · obtain ⟨u, ne, eq⟩ := init
      exact .inl ⟨u, decide_eq_true ne, eq⟩
    · have earlier : 3 < op := by omega
      have chosen := (selected a i (Repeated.slot q 3) late).mpr (by
        rw [Repeated.slot_val (earlier.le.trans lim)]
        omega)
      exact .inr (.inr ⟨3, l, by decide, earlier, chosen, le.trans_lt (lt.trans height), source⟩)

variable (f : Transform (Draw P m q h) n) (k r : Nat)
    (guess : Live.Wave.Round.Judge (User m) P n) (good : (a :: b :: xs).Nodup)
    (room : Nat.clog 2 (q+2) < h) (limit : cost xs.length r + 1 ≤ q)

include good room limit

theorem ready :
    Select.Ready (plan a q) hh K e f (player a b xs r guess) k x := by
  let B := player a b xs r guess
  have queries : Game.QueryBound B (q+1) :=
    (bound _ _ _ _ _).mono (Nat.succ_le_succ limit)
  refine Select.ready_single hh K e f B k x (choose a) (active a) queries room ?_
  intro i y score
  let w := fun _ : Nat ↦ false
  let tr := ((D).derived f).game.run B k w (x,y)
  let v := (D).derivedFinal f B k w (x,y)
  obtain ⟨g, d, history, run⟩ := timeline D x k r good
  let endGroup := Growing.finish ((D).publicInputs x) a b d r
  have record : tr.log = log a b xs r (endGroup.inbox a) (endGroup.inbox b) :=
    congrArg Transcript.log (run.derived y w D f x guess)
  obtain ⟨u, c, hit⟩ := score.2.1
  change Query.challenge u c (i.val+1) ∈ tr.log at hit
  rw [record] at hit
  have logged (op : Nat) (mem : op ∈ v.seen) (sender : User m) (τ : Tape P)
      (update : v.ops op = .update sender τ) :
      Query.update sender op ∈ log a b xs r (endGroup.inbox a) (endGroup.inbox b) := by
    rw [← record]
    exact sent D f B k w (x,y) mem update
  refine ⟨registered hh K e x history (final k D f (x,y) w _ guess run).1
    (Select.allocated_derived hh K e f k x y w B queries room) logged (challenge good hit), ?_⟩
  change (choose a i).Safe tr.dag tr.log k (i.val+1)
  rw [record]
  exact mask_safe good (received _ _ history.synced) hit

open Batch.Path MeasureTheory

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK]
    [MeasurableSpace P.Coins] (S : Sources P Unit)

theorem original_scope : Select.Original (plan a q) hh K e S (player a b xs r guess) k :=
  ae_of_all _ fun x ↦ ready hh K e x Data.unchanged k r guess good room limit

theorem scope (judges : (Wide.Slot q → P.PK) → Live.Wave.Round.Judge (User m) P n) :
    Select.Scope (plan a q) hh K e f S (fun tag ↦ player a b xs r (judges tag)) k :=
  ae_of_all _ fun x ↦ ready hh K e x f k r _ good room limit

end Proofs.BeeKEM.Security.Live.Growing.Recovery
