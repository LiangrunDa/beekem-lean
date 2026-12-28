module

public import Proofs.BeeKEM.Security.GeneralRosterExact

@[expose] public section

namespace Proofs.BeeKEM.Security.Live

open IdealSecret SingleChallenge

namespace Archive

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n : Nat}
  (D : Data U Ω P n) (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)
  (A : Game.Player U (Response U P n)) {b : U} {z : Snapshot U P} {r : Option Nat}

theorem held_of_retained (answer : (b, z) ∈ snapshots D k ω w A)
    (kept : Retained (D.controller.final A k w ω).net z.seen b k r) :
    value D ω.1 b r ∈ z.held.map Prod.fst := by
  have capture := (recorded D k ω w A).capture b z answer
  rw [capture.held, heldAt]
  rcases kept with ⟨rfl, empty, pos⟩ | ⟨j, old, rfl⟩
  · rw [ite_eq_left empty]
    cases k with
    | zero => contradiction
    | succ k => simp [Data.pending, value]
  · have issued := issued_of_kept old
    have existsKey := (Finset.mem_filter.mp issued).2
    obtain ⟨p, key⟩ := Option.isSome_iff_exists.mp existsKey
    have notEmpty := Finset.ne_empty_iff_nonempty.mpr ⟨j, issued⟩
    have eq := (issued_value D k ω w A (issued_subset _ _ capture.subset issued) key).2
    rw [ite_eq_right notEmpty, Network.wallet, List.map_map]
    exact List.mem_map.mpr ⟨p, List.mem_filterMap.mpr ⟨j, old, key⟩, eq⟩

end Archive

namespace Wide.Select.Scan

variable {P : Suite} {m q h n k : Nat} {hh : 0 < h} {b : User m}
  {v : BeeKEM.Sample (User m) P} {s : View} {g : DAG} {qs : List (Query (User m))}
  {a : Address m q h}

def walletAddresses (q : Nat) (hh : 0 < h) (qs : List (Query (User m)))
    (k : Nat) (b : User m) (s : View) : List (Address m q h) :=
  (if later qs s b (lastAdd qs s b) < k then [init b] else []) ++
  ((List.finRange (q+1)).filter fun j ↦ decide (j.val+1 ∈ s ∧ (b,j.val+1) ∈ updates qs ∧
    issuedAfter qs s b (j.val+1) < k)).map fun j ↦ focus j ⟨0,hh⟩

theorem mem_walletAddresses :
    a ∈ walletAddresses q hh qs k b s ↔
      (later qs s b (lastAdd qs s b) < k ∧ a = init b) ∨
      ∃ j : Slot q, (j.val+1 ∈ s ∧ Query.update b (j.val+1) ∈ qs ∧
        issuedAfter qs s b (j.val+1) < k) ∧ focus j ⟨0, hh⟩ = a := by
  simp only [walletAddresses, List.mem_append, List.mem_map, List.mem_filter,
    List.mem_finRange, true_and, decide_eq_true_eq, mem_updates]
  split <;> simp_all

theorem walletAddresses_iff (log : Roster.Aligned v g qs) (bound : Origin.Bounded q v)
    (sub : s ⊆ v.seen) (closed : v.net.dag.Closed s) :
    a ∈ walletAddresses q hh qs k b s ↔
      ∃ r, Archive.Retained v.net s b k r ∧ Origin.personal q hh b r = a := by
  rw [mem_walletAddresses]
  constructor
  · rintro (⟨small, rfl⟩ | ⟨j, used, rfl⟩)
    · exact ⟨none, (log.initial sub closed).mpr small, rfl⟩
    · exact ⟨_, (log.rotation sub).mpr used, by simp only [Origin.personal, slot_number]⟩
  · rintro ⟨_ | i, kept, rfl⟩
    · exact .inl ⟨(log.initial sub closed).mp kept, rfl⟩
    · have used := (log.rotation sub).mp kept
      exact .inr ⟨Repeated.slot q i, by rwa [bound.number (sub used.1)], rfl⟩

def walletFor (hh : 0 < h) (tab : Table P m q h) (accept : P.PK → Bool)
    (qs : List (Query (User m))) (k : Nat) : Bool :=
  (leaks qs).all fun z ↦
    (walletAddresses q hh qs k z.1 z.2).all fun a ↦ accept (tab a)

theorem walletFor_iff {tab : Table P m q h} {accept : P.PK → Bool} :
    walletFor hh tab accept qs k = true ↔
      ∀ b s, Query.compromise b s ∈ qs →
        ∀ a ∈ walletAddresses q hh qs k b s, accept (tab a) = true := by
  simp only [walletFor, List.all_eq_true, Prod.forall, mem_leaks]

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
  (f : Transform (Draw P m q h) n) (k : Nat) (x : Draw P m q h) (y : Nat → Bits n)
  (w : Nat → Bool) (B : Player P n m)

local notation "D" => generate m q h hh K e
local notation "A" => Data.adapt D f k x w B
local notation "run" => Game.run (Source.game (Data.derived D f)) B k w (x,y)
local notation "snaps" => Archive.snapshots (D) k (x,y) w (A)

theorem walletFor_iff_listed (limit : Game.QueryBound B (q+1)) (accept : P.PK → Bool) :
    walletFor hh (table x) accept (run).log k = true ↔ Screen.Listed accept (snaps) := by
  rw [Data.adapt_run, walletFor_iff]
  have log := Roster.aligned (D) k (x,y) w (A)
  have bound := Origin.bounded (D) k (x,y) w ((D).adapt_bound f k x w limit)
  have actual := Archive.recorded (D) k (x,y) w (A)
  constructor
  · intro ok b z answer p hp
    have cap := actual.capture _ _ answer
    have leak := (Archive.snapshots_iff (D) k (x,y) w (A) b z.seen).mpr ⟨z, answer, rfl⟩
    obtain ⟨r, _, eq, kept⟩ := Archive.held_source (D) k (x,y) w (A) answer hp
    rw [eq, Origin.personal_value]
    exact ok _ _ leak _ ((walletAddresses_iff log bound cap.subset cap.closed).mpr
      ⟨r, kept, rfl⟩)
  · intro listed b s leak a ha
    obtain ⟨z, answer, rfl⟩ := (Archive.snapshots_iff (D) k (x,y) w (A) b s).mp leak
    have cap := actual.capture _ _ answer
    obtain ⟨r, kept, rfl⟩ := (walletAddresses_iff log bound cap.subset cap.closed).mp ha
    have used := Archive.held_of_retained (D) k (x,y) w (A) answer kept
    rw [Origin.personal_value] at used
    exact listed b z answer _ used

end Wide.Select.Scan
end Proofs.BeeKEM.Security.Live
