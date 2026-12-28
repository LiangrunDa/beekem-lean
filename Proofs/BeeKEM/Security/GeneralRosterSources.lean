module

public import Proofs.BeeKEM.Security.GeneralRosterRule

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

open IdealSecret SingleChallenge

variable {P : Suite} {m n q h L : Nat} {hh : 0 < h} {M : Mask m q} {g : DAG}
  {qs : List (Query (User m))} {v : BeeKEM.Sample (User m) P} {x : Draw P m q h}

theorem Mask.Rostered.sources (required : M.Rostered g qs)
    (ok : Origin.Allocated hh x v) (log : Archive.PublicLog v g qs)
    (aligned : Roster.Aligned v g qs) (adds : RecordsAdds v.net v.seen qs)
    (create : v.seen.Nonempty → Query.create v.net.creator 0 ∈ qs) : M.Sources x v := by
  have graph := log.graph
  subst g
  intro op mem a τ sent selected t j lt p hp
  have update : Query.update a op ∈ qs := by
    apply (log.records op mem a).mpr
    rw [(v.honest op mem).2, sent, Action.send]
    rfl
  have sub := v.closed op mem
  have marked (b : User m) (ne : b ≠ a) (e : Nat) (last : LastUpdate v.net (v.net.dag.past op) b e)
      (tag : Roster.source v.net.dag qs op b = some (some e)) :
      M.row (Repeated.slot q e) = true := by
    apply (required _ selected).2
    rw [RosterRow, ok.bound.number mem, ok.bound.number (sub last.1)]
    exact ⟨a, b, update, ne, last.1, (log.records e (sub last.1) b).mpr last.2.1,
      log.lastUpdate mem sent ne last, tag⟩
  obtain ⟨src, origin, tracked⟩ := aligned.peer mem hp
  obtain ⟨dst, place, value⟩ := ok.lookup (origin.issued v.closed mem sent lt)
  refine ⟨dst, ok.old_peer mem origin place, ?_, value⟩
  cases src with
  | person b idx =>
    obtain ⟨ne, leaf, cur⟩ := origin
    obtain rfl := Option.some.inj place
    rw [Roster.Tracked] at tracked
    cases slot : Archive.entry v.net idx with
    | none =>
      have cold : ¬ Archive.Refreshed v.net (v.net.dag.past op) b 0 := by
        intro warm
        obtain ⟨_, _, _, _, eq⟩ := warm.after cur
        rw [slot] at eq
        contradiction
      have known := (entered_or_refreshed ok.bound adds (create ⟨op, mem⟩) mem
        ⟨p, leaf⟩).resolve_right cold
      have initial : M.initial b = true := by
        apply (required _ selected).1
        rw [RosterInitial, RequiresInitial, ok.bound.number mem]
        exact ⟨⟨a, update, ne, known, fun warm ↦ cold (warm.refreshed log adds sub)⟩,
          tracked.trans (congrArg some slot)⟩
      exact initial
    | some e =>
      obtain rfl := Archive.entry_some slot
      obtain ⟨he, add | rot⟩ := issued_succ_iff.mp cur.issued
      · cases eq : v.net.msg e <;>
          simp [eq, Archive.entry, Network.isUpdate, Message.Adds] at slot add
      · exact marked b ne e ⟨he, rot, fun i hi up ↦ Nat.le_of_succ_le_succ (cur.latest i hi up)⟩
          (tracked.trans (congrArg some slot))
  | layer e d =>
    simp only [Origin.place] at place
    split at place
    · obtain rfl := Option.some.inj place
      obtain ⟨b, ne, last, tag⟩ := tracked
      exact marked b ne e last tag
    · contradiction
  | spare e d =>
    simp only [Origin.place] at place
    split at place
    · obtain rfl := Option.some.inj place
      rfl
    · contradiction

section Actual

variable (M : Mask m q) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
  (f : Transform (Draw P m q h) n) (k : Nat) (x : Draw P m q h) (y : Nat → Bits n)
  (w : Nat → Bool) (B : Player P n m)

local notation "D" => generate m q h hh K e
local notation "Y" => Data.derivedFinal D f B k w (x,y)
local notation "run" => Game.run (Source.game (Data.derived D f)) B k w (x,y)

theorem sources_of_roster (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (required : M.Rostered (run).dag (run).log) : M.Sources x (Y) := by
  refine required.sources (allocated_derived hh K e f k x y w B limit room)
    (Archive.public_log_derived (D) f k (x,y) w B) (Roster.aligned_derived (D) k (x,y) w B f)
    ?_ ((D).derived_creator k (x,y) w B f)
  rw [Data.adapt_run, Data.adapt_final]
  exact ((D).publishes.recorded _ k w _).1

end Actual

variable (F : Plan m q L) (hh : 0 < h) (K : Keys P)
  (e : P.SK ↪ Bits n) (f : Transform (Draw P m q h) n) (B : Player P n m)
  (k : Nat) (x : Draw P m q h)

local notation "D" => generate m q h hh K e
local notation "run" => Game.run (Source.game (Data.derived D f)) B k (fun _ ↦ false)

theorem ready_of_roster_log (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (cover : ∀ i r y, accept F.part k i r (Public.visible (run (x,y))) →
      (F.mask i r).Rostered (run (x,y)).dag (run (x,y)).log ∧
        (F.mask i r).Timed (run (x,y)).dag (run (x,y)).log k (i.val+1)) :
    Ready F hh K e f B k x := by
  apply ready_of_timed F hh K e f B k x limit room
  intro i r y score
  obtain ⟨required, ok⟩ := cover i r y score
  exact ⟨sources_of_roster _ hh K e f k x y _ B limit room required, ok⟩

end Proofs.BeeKEM.Security.Live.Wide.Select
