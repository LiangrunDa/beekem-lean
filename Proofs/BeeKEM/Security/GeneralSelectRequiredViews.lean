module

public import Proofs.BeeKEM.Security.GeneralSelectLeast

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

open IdealSecret SingleChallenge

variable {P : Suite} {m n q h L op : Nat} {M : Mask m q} {g : DAG}
  {qs : List (Query (User m))} {v : BeeKEM.Sample (User m) P}
  {s : View} {b : User m}

private theorem reported (adds : RecordsAdds v.net v.seen qs)
    {j : Nat} (hj : j ∈ v.seen) (add : (v.net.msg j).Adds b) :
    ∃ u, Query.add u b j ∈ qs := by
  cases eq : v.net.msg j with
  | add x value =>
    rw [eq, Message.Adds] at add
    obtain rfl := add
    exact adds j hj _ _ eq
  | _ => rw [eq] at add; contradiction

theorem Renewed.refreshed (warm : Renewed qs s b) (log : Archive.PublicLog v g qs)
    (adds : RecordsAdds v.net v.seen qs) (sub : s ⊆ v.seen) :
    Archive.Refreshed v.net s b 0 := by
  obtain ⟨i, hi, pos, up, before⟩ := warm
  refine ⟨i, hi, pos, (log.records i (sub hi) b).mp up, ?_⟩
  intro j hj add
  obtain ⟨u, event⟩ := reported adds (sub hj) add
  exact before j hj u event

theorem entered_or_refreshed (bound : Origin.Bounded q v)
    (adds : RecordsAdds v.net v.seen qs) (create : Query.create v.net.creator 0 ∈ qs)
    (mem : op ∈ v.seen) (live : (v.net.materialize (v.net.dag.past op)).Member b) :
    Entered qs (v.net.dag.past op) b ∨ Archive.Refreshed v.net (v.net.dag.past op) b 0 := by
  by_cases known : Entered qs (v.net.dag.past op) b
  · exact .inl known
  right
  have sub := v.closed op mem
  have absent : ∀ i ∈ v.net.dag.past op, ¬ (v.net.msg i).Adds b :=
    fun i hi add ↦ known (.inr ⟨i, hi, reported adds (sub hi) add⟩)
  obtain ⟨p, key⟩ := live
  obtain ⟨idx, cur⟩ := CurrentIndex.of_leaf (v.net.dag.past_closed op)
    (fun i hi ↦ v.honest i (sub hi)) key
  cases idx with
  | zero =>
    have src := cur.key
    rw [Network.personal] at src
    split at src
    · rename_i eq
      subst b
      exact (known (.inl create)).elim
    · contradiction
  | succ j =>
    obtain ⟨hj, issued⟩ := issued_succ_iff.mp cur.issued
    exact ⟨j, hj, (bound j (sub hj)).1, issued.resolve_left (absent j hj),
      fun i hi add ↦ (absent i hi add).elim⟩

theorem Mask.Required.views (required : M.Required g qs) (bound : Origin.Bounded q v)
    (log : Archive.PublicLog v g qs) (adds : RecordsAdds v.net v.seen qs)
    (create : v.seen.Nonempty → Query.create v.net.creator 0 ∈ qs) : M.LatestViews v := by
  have graph := log.graph
  subst g
  intro op mem a τ sent mark s b ne live
  have update : Query.update a op ∈ qs := by
    apply (log.records op mem a).mpr
    rw [(v.honest op mem).2, sent, Action.send]
    rfl
  obtain ⟨init, rows⟩ := required _ mark
  have sub := v.closed op mem
  constructor
  · rcases entered_or_refreshed bound adds (create ⟨op, mem⟩) mem live with known | warm
    · by_cases renewed : Renewed qs s b
      · exact .inr (renewed.refreshed log adds sub)
      · left
        apply init
        rw [RequiresInitial, bound.number mem]
        exact ⟨a, update, ne, known, renewed⟩
    · exact .inr warm
  · intro e last
    apply rows
    rw [RequiresRow, bound.number mem, bound.number (sub last.1)]
    exact ⟨a, b, update, ne, last.1, (log.records e (sub last.1) b).mpr last.2.1,
      log.lastUpdate mem sent ne last⟩

section Actual

variable (M : Mask m q) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
  (f : Transform (Draw P m q h) n) (k : Nat) (x : Draw P m q h) (y : Nat → Bits n)
  (w : Nat → Bool) (B : Player P n m)

local notation "D" => generate m q h hh K e
local notation "Y" => Data.derivedFinal D f B k w (x,y)
local notation "run" => Game.run (Source.game (Data.derived D f)) B k w (x,y)

theorem latest_of_required (limit : Game.QueryBound B (q+1))
    (required : M.Required (run).dag (run).log) : M.LatestViews (Y) := by
  have log := Archive.public_log_derived (D) f k (x,y) w B
  refine required.views ?_ log ?_ ((D).derived_creator k (x,y) w B f)
  · rw [Data.adapt_final]
    exact Origin.bounded (D) k (x,y) w ((D).adapt_bound f k x w limit)
  · rw [Data.adapt_run, Data.adapt_final]
    exact ((D).publishes.recorded _ k w _).1

end Actual

variable (F : Plan m q L) (hh : 0 < h) (K : Keys P)
  (e : P.SK ↪ Bits n) (f : Transform (Draw P m q h) n) (B : Player P n m)
  (k : Nat) (x : Draw P m q h)

local notation "D" => generate m q h hh K e
local notation "run" => Game.run (Source.game (Data.derived D f)) B k (fun _ ↦ false)

theorem ready_of_required_log (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (cover : ∀ i r y, accept F.part k i r (Public.visible (run (x,y))) →
      (F.mask i r).Required (run (x,y)).dag (run (x,y)).log ∧
        (F.mask i r).Timed (run (x,y)).dag (run (x,y)).log k (i.val+1)) :
    Ready F hh K e f B k x := by
  apply ready_of_timed F hh K e f B k x limit room
  intro i r y score
  obtain ⟨required, ok⟩ := cover i r y score
  have views := latest_of_required _ hh K e f k x y _ B limit required
  exact ⟨views.sources (allocated_derived hh K e f k x y _ B limit room), ok⟩

end Proofs.BeeKEM.Security.Live.Wide.Select
