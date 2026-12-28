module

public import Proofs.BeeKEM.Security.GeneralWideCut

@[expose] public section

namespace Proofs.BeeKEM.Security.Live

open IdealSecret SingleChallenge

namespace Archive

variable {U Ω : Type} {P : Suite} {n c : Nat} {qs : List (Query U)}

def CutLog (qs : List (Query U)) (c : Nat) : Prop :=
  ∀ x s, Query.compromise x s ∈ qs → c ∈ s ∧
    ∀ a i j, i ∈ s → j ∈ s → Query.add a x i ∈ qs → Query.update x j ∈ qs → c < j → i < j

def EnrollOrder (qs : List (Query U)) : Prop :=
  ∀ a x i j, Query.add a x i ∈ qs → Query.update x j ∈ qs → 0 < j → i < j

def AllReceived (qs : List (Query U)) : Prop :=
  ∀ a ctr c, Query.challenge a ctr c ∈ qs → 0 < c →
    ∀ x s, Query.compromise x s ∈ qs → c ∈ s

theorem CutLog.of_order {a : U} {ctr : Nat}
    (received : AllReceived qs) (order : EnrollOrder qs)
    (challenge : Query.challenge a ctr c ∈ qs) (pos : 0 < c) : CutLog qs c :=
  fun x s hx ↦ ⟨received a ctr c challenge pos x s hx,
    fun u i j _ _ add rot late ↦ order u x i j add rot (pos.trans late)⟩

variable [DecidableEq U] (D : Data U Ω P n) (k : Nat) (ω : Coins Ω (Bits n))
  (w : Nat → Bool) (A : Game.Player U (Response U P n))

theorem cut_log_local (ok : CutLog (D.controller.source.game.run A k w ω).log c)
    {x : U} {z : Snapshot U P} (answer : (x, z) ∈ snapshots D k ω w A) :
    c ∈ z.seen ∧ EarlierAdds (D.controller.final A k w ω).net z.seen x c := by
  have logged := (snapshots_iff D k ω w A x z.seen).mpr ⟨z, answer, rfl⟩
  obtain ⟨received, order⟩ := ok x z.seen logged
  have sub := ((recorded D k ω w A).capture x z answer).subset
  refine ⟨received, ?_⟩
  intro i hi add j hj late rot
  have update := D.publishes.rotated A k ω w j (sub hj) x rot
  cases eq : (D.controller.final A k w ω).net.msg i with
  | add b value =>
    rw [eq, Message.Adds] at add
    obtain rfl := add
    obtain ⟨u, query⟩ := (D.publishes.recorded A k w ω).1 i (sub hi) _ _ eq
    exact order u i j hi hj query update late
  | _ => rw [eq] at add; contradiction

end Archive

namespace Wide

variable {P : Suite} {n m q h ctr : Nat} {a : User m}
  (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
  (f : Transform (Draw P m q h) n) (k : Nat) (ω : Coins (Draw P m q h) (Bits n))
  (w : Nat → Bool) (A : Player P n m) (i : Slot q)

local notation "D" => generate m q h hh K e
local notation "B" => Data.adapt D f k (Prod.fst ω) w A
local notation "run" => Game.run (Source.game (Data.derived D f)) A k w ω

theorem held_after_log (queries : Game.QueryBound A (q+1))
    (safe : BeePred (run).dag k (run).log)
    (challenge : Query.challenge a ctr (i.val+1) ∈ (run).log)
    (up : IsUpdate (run).log (i.val+1))
    (ok : Archive.CutLog (run).log (i.val+1)) :
    ∀ x z, (x,z) ∈ Archive.snapshots D k ω w B → ∀ p ∈ z.held.map Prod.fst,
      ∃ j : Slot q, i < j ∧ table ω.1 (focus j ⟨0, hh⟩) = p := by
  rw [Data.adapt_run] at ok
  apply held_after_received hh K e f k ω w A i queries safe challenge up
  · exact fun _ _ answer ↦ (Archive.cut_log_local D k ω w B ok answer).1
  · rw [Data.adapt_final]
    exact fun _ _ answer ↦ (Archive.cut_log_local D k ω w B ok answer).2

end Wide
end Proofs.BeeKEM.Security.Live
