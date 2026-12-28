module

public import Proofs.BeeKEM.Security.GeneralRosterNecessary
public import Proofs.BeeKEM.Security.GeneralWalletReady

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

open IdealSecret SingleChallenge

variable {P : Suite} {m n q h op : Nat} {M : Mask m q} {hh : 0 < h}
  {x : Draw P m q h} {v : BeeKEM.Sample (User m) P} {g : DAG}
  {qs : List (Query (User m))} {i : Slot q} {u b : User m} {r : Option Nat}

theorem update_of_log (log : Roster.Aligned v g qs) (pos : 0 < op)
    (up : Query.update u op ∈ qs) :
    op ∈ v.seen ∧ ∃ τ, v.ops op = .update u τ := by
  obtain ⟨mem, eq⟩ := (log.records op pos _).mp (Roster.update_log.mpr up)
  refine ⟨mem, ?_⟩
  cases act : v.ops op <;> simp [act, Roster.erase] at eq ⊢
  exact eq

theorem Mask.Sources.personal (src : M.Sources x v) (ok : Origin.Allocated hh x v)
    (agree : M.Compatible (table x)) (log : Roster.Aligned v g qs)
    (up : Query.update u (i.val+1) ∈ qs) (selected : M.row i = true)
    (other : b ≠ u) (tag : Roster.source g qs (i.val+1) b = some r) :
    M.issuer b r = true := by
  obtain ⟨mem, τ, sent⟩ := update_of_log log (Nat.succ_pos _) up
  have live := not_not.mp (mt (log.source_none (x := b) mem).mpr (by simp [tag]))
  obtain ⟨p, leaf⟩ := live
  obtain ⟨idx, issued, key, eq⟩ := log.source_of_leaf mem leaf
  obtain rfl := Option.some.inj (tag.symm.trans eq)
  have active : M.row (Repeated.slot q (i.val+1)) = true := by rwa [slot_number]
  have hit := src.leaf ok agree mem sent active other leaf
  rw [ok.leaf _ _ _ (issued_subset _ _ (v.closed _ mem) issued) key] at hit
  have old : Wide.old (Repeated.slot q (i.val+1))
      (Origin.personal q hh b (Archive.entry v.net idx)) := by
    cases he : Archive.entry v.net idx with
    | none => trivial
    | some e =>
      rw [Archive.entry_some he] at issued
      have past := (issued_succ_iff.mp issued).1
      exact ok.bound.before (v.closed _ mem past) mem (v.net.dag.ranked past)
  have marked := agree _ active _ old hit
  cases hv : Archive.entry v.net idx <;> rw [hv] at marked <;> exact marked

theorem Mask.Sources.rostered (src : M.Sources x v) (ok : Origin.Allocated hh x v)
    (agree : M.Compatible (table x)) (log : Roster.Aligned v g qs) : M.Rostered g qs := by
  intro i selected
  constructor
  · rintro b ⟨⟨u, up, other, _⟩, tag⟩
    exact src.personal ok agree log up selected other tag
  · rintro j ⟨u, b, up, other, _, _, _, tag⟩
    simpa only [Mask.issuer, slot_number] using src.personal ok agree log up selected other tag

theorem sources_of_passed (valid : Gate.Passed (check M (table x)) v) : M.Sources x v := by
  intro op mem a τ sent selected t j lt p hp
  obtain ⟨dst, older, allow, eq⟩ := (eligible_iff M (Repeated.slot q op) (table x) p).mp
    ((Gate.passed_iff _ _).mp valid op mem a τ sent j lt p hp)
  exact ⟨dst, older, by simpa [Mask.allow, selected] using allow, eq⟩

theorem passed_iff_sources (ok : Origin.Allocated hh x v) :
    Gate.Passed (check M (table x)) v ↔ M.Sources x v :=
  ⟨sources_of_passed, fun src ↦ src.passed ok⟩

section Actual

variable (M : Mask m q) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
  (f : Transform (Draw P m q h) n) (k : Nat) (x : Draw P m q h) (y : Nat → Bits n)
  (w : Nat → Bool) (B : Player P n m)

local notation "D" => generate m q h hh K e
local notation "Y" => Data.derivedFinal D f B k w (x,y)
local notation "run" => Game.run (Source.game (Data.derived D f)) B k w (x,y)

theorem rostered_iff_sources (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (agree : M.Compatible (table x)) :
    M.Rostered (run).dag (run).log ↔ M.Sources x (Y) :=
  ⟨sources_of_roster M hh K e f k x y w B limit room, fun src ↦
    src.rostered (allocated_derived hh K e f k x y w B limit room) agree
      (Roster.aligned_derived (D) k (x,y) w B f)⟩

theorem rostered_iff_passed (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (agree : M.Compatible (table x)) :
    Scan.rostered M (run).dag (run).log = true ↔ Gate.Passed (check M (table x)) (Y) := by
  rw [Scan.rostered_iff, rostered_iff_sources M hh K e f k x y w B limit room agree,
    passed_iff_sources (allocated_derived hh K e f k x y w B limit room)]

end Actual
end Proofs.BeeKEM.Security.Live.Wide.Select
