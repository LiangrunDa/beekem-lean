module

public import Proofs.BeeKEM.Security.GeneralAddressPolicy

@[expose] public section

namespace Proofs.BeeKEM.Security.Live

open IdealSecret SingleChallenge

namespace Archive

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n i j c r ctr : Nat}
  {a x : U} {z : Snapshot U P}
  (D : Data U Ω P n) (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)
  (A : Game.Player U (Response U P n))

local notation "t" => Game.run (Source.game (Controller.source (Data.controller D))) A k w ω
local notation "y" => Controller.final (Data.controller D) A k w ω

theorem after_count (answer : (x,z) ∈ snapshots D k ω w A)
    (many : k ≤ ((Security.rotations (t).log z.seen x).filter (r < ·)).card) :
    AfterCut (y).net z.seen x k r := by
  have sub := ((recorded D k ω w A).capture x z answer).subset
  apply AfterCut.of_count _ many
  intro j hj u
  have actual := rotations D k ω w A j (sub hj) u
  exact ⟨fun event ↦ actual.mp (operationLog.update.mpr ⟨event, sub hj⟩),
    fun rot ↦ (operationLog.update.mp (actual.mpr rot)).1⟩

theorem initial_off (safe : BeePred (t).dag k (t).log)
    (challenge : Query.challenge a ctr c ∈ (t).log) (up : IsUpdate (t).log c)
    (answer : (x,z) ∈ snapshots D k ω w A)
    (gone : InitialGone (t).log k c x) : ¬ Retained (y).net z.seen x k none := by
  have logged := (snapshots_iff D k ω w A x z.seen).mpr ⟨z, answer, rfl⟩
  have sub := ((recorded D k ω w A).capture x z answer).subset
  obtain ⟨r, order, enough⟩ := gone z.seen logged
  have earlier : EarlierAdds (y).net z.seen x r := by
    intro i hi add j hj late rot
    have update := D.publishes.rotated A k ω w j (sub hj) x rot
    cases eq : (y).net.msg i with
    | add b value =>
      rw [eq, Message.Adds] at add
      obtain rfl := add
      obtain ⟨u, query⟩ := (D.publishes.recorded A k w ω).1 i (sub hi) _ _ eq
      exact order u i j hi hj query update late
    | _ => rw [eq] at add; contradiction
  have after : AfterCut (y).net z.seen x k r :=
    enough.elim (fun h ↦ cut_received D k ω w A safe challenge up answer h.2 h.1)
      (after_count D k ω w A answer)
  intro kept
  obtain ⟨_, _, _, _, eq⟩ := after.retained earlier kept
  contradiction

theorem rotation_off (safe : BeePred (t).dag k (t).log)
    (challenge : Query.challenge a ctr c ∈ (t).log) (up : IsUpdate (t).log c)
    (answer : (x,z) ∈ snapshots D k ω w A) (used : Used (y) x (some i))
    (gone : RotationGone (t).dag (t).log k c i) : ¬ Retained (y).net z.seen x k (some i) := by
  intro kept
  have logged := (snapshots_iff D k ω w A x z.seen).mpr ⟨z, answer, rfl⟩
  have rot := D.publishes.rotated A k ω w i used.1 x used.2
  have after : AfterCut (y).net z.seen x k i := by
    rcases gone x z.seen logged kept.seen rot with ⟨le, seen⟩ | last | many
    · exact cut_received D k ω w A safe challenge up answer seen le
    · exact after_count D k ω w A answer
        (count_of_last D k ω w A safe challenge up logged kept.seen rot last)
    · exact after_count D k ω w A answer many
  exact (Nat.lt_irrefl i) (after.rotation_kept kept)

end Archive

namespace Wide.Origin

variable {P : Suite} {n m q h ctr c : Nat} {a : User m}
  (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
  (f : Transform (Draw P m q h) n) (k : Nat) (ω : Coins (Draw P m q h) (Bits n))
  (w : Nat → Bool) (A : Player P n m)

local notation "D" => generate m q h hh K e
local notation "B" => Data.adapt D f k (Prod.fst ω) w A
local notation "run" => Game.run (Source.game (Data.derived D f)) A k w ω

theorem held_off_gone (queries : Game.QueryBound A (q+1))
    (safe : BeePred (run).dag k (run).log)
    (challenge : Query.challenge a ctr c ∈ (run).log)
    (up : IsUpdate (run).log c) :
    ∀ x z, (x,z) ∈ Archive.snapshots D k ω w B → ∀ p ∈ z.held.map Prod.fst,
      ∃ dst : Address m q h, ¬ Gone (run).dag (run).log k c dst ∧ table ω.1 dst = p := by
  rw [Data.adapt_run] at safe challenge up ⊢
  intro x z answer p hp
  obtain ⟨r, used, key, kept⟩ := Archive.held_source D k ω w B answer hp
  refine ⟨personal q hh x r, ?_, (key.trans (personal_value hh K e ω.1 x r)).symm⟩
  intro gone
  cases r with
  | none => exact Archive.initial_off D k ω w B safe challenge up answer gone kept
  | some i =>
    have num := (bounded D k ω w ((D).adapt_bound f k ω.1 w queries)).number used.1
    simp only [personal, focus, Gone, num, lt_self_iff_false, false_or] at gone
    exact Archive.rotation_off D k ω w B safe challenge up answer used gone kept

end Wide.Origin
end Proofs.BeeKEM.Security.Live
