module

public import Proofs.BeeKEM.Security.GeneralSelectLatest
public import Proofs.BeeKEM.Security.GeneralSelectConcurrent

@[expose] public section

namespace Proofs.BeeKEM.Security.Live

open IdealSecret SingleChallenge

theorem Archive.PublicLog.lastUpdate {U : Type} [DecidableEq U] {P : Suite}
    {v : Sample U P} {g : DAG} {qs : List (Query U)} {op i : Nat} {b a : U} {τ : Tape P}
    (log : PublicLog v g qs) (mem : op ∈ v.seen) (sent : v.ops op = .update a τ)
    (ne : b ≠ a) (last : LastUpdate v.net (v.net.dag.past op) b i) :
    LastRotation g qs op b i := by
  rw [← log.graph]
  refine ⟨Finset.mem_insert_of_mem last.1, ?_⟩
  intro j hj up
  rcases Finset.mem_insert.mp hj with eq | old
  · subst j
    have own := (log.records op mem b).mp up
    rw [(v.honest op mem).2, sent, Action.send, Message.Rotates] at own
    exact (ne own).elim
  · exact last.2.2 j old ((log.records _ (v.closed op mem old) b).mp up)

namespace Wide.Select

variable {P : Suite} {m n q h L : Nat} {M : Mask m q} {g : DAG}
  {qs : List (Query (User m))} {v : BeeKEM.Sample (User m) P}

def Mask.LatestPast (M : Mask m q) (g : DAG) (qs : List (Query (User m))) : Prop :=
  ∀ op, 0 < op → op ≤ q+1 → ∀ a, Query.update a op ∈ qs → M.row (Repeated.slot q op) = true →
    ∀ b, b ≠ a →
      (M.initial b = true ∨ ∃ e ∈ g.past op,
        0 < e ∧ Query.update b e ∈ qs ∧ ∀ j ∈ g.past op, ∀ u, Query.add u b j ∈ qs → j < e) ∧
      (∀ e ∈ g.past op, Query.update b e ∈ qs → Archive.LastRotation g qs op b e →
        M.row (Repeated.slot q e) = true)

theorem Mask.Past.latest (past : M.Past g qs) : M.LatestPast g qs := by
  intro op pos bound a up selected b ne
  obtain ⟨init, all⟩ := past op pos bound a up selected
  exact ⟨init b ne, fun i hi event _ ↦ all i hi ⟨b, event⟩⟩

theorem Mask.LatestPast.views (past : M.LatestPast g qs) (bound : Origin.Bounded q v)
    (log : Archive.PublicLog v g qs) (adds : RecordsAdds v.net v.seen qs) :
    M.LatestViews v := by
  have graph := log.graph
  subst g
  intro op mem a τ sent selected s b ne _
  have update : Query.update a op ∈ qs := by
    apply (log.records op mem a).mpr
    rw [(v.honest op mem).2, sent, Action.send]
    rfl
  obtain ⟨init, rows⟩ := past op (bound op mem).1 (bound op mem).2 a update selected b ne
  have sub := v.closed op mem
  constructor
  · rcases init with marked | ⟨i, hi, pos, up, before⟩
    · exact .inl marked
    · refine .inr ⟨i, hi, pos, (log.records i (sub hi) b).mp up, ?_⟩
      intro j hj add
      cases eq : v.net.msg j with
      | add x value =>
        rw [eq, Message.Adds] at add
        obtain rfl := add
        obtain ⟨author, event⟩ := adds j (sub hj) _ _ eq
        exact before j hj author event
      | _ => rw [eq] at add; contradiction
  · intro e last
    exact rows e last.1 ((log.records e (sub last.1) b).mpr last.2.1)
      (log.lastUpdate mem sent ne last)

variable (M : Mask m q) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
  (f : Transform (Draw P m q h) n) (k : Nat) (x : Draw P m q h) (y : Nat → Bits n)
  (w : Nat → Bool) (B : Player P n m)

local notation "D" => generate m q h hh K e
local notation "Y" => Data.derivedFinal D f B k w (x,y)
local notation "run" => Game.run (Source.game (Data.derived D f)) B k w (x,y)

theorem latest_of_log (limit : Game.QueryBound B (q+1))
    (past : M.LatestPast (run).dag (run).log) : M.LatestViews (Y) := by
  have log := Archive.public_log_derived (D) f k (x,y) w B
  refine past.views ?_ log ?_
  · rw [Data.adapt_final]
    exact Origin.bounded (D) k (x,y) w ((D).adapt_bound f k x w limit)
  · rw [Data.adapt_run, Data.adapt_final]
    exact ((D).publishes.recorded _ k w _).1

end Wide.Select

namespace Wide.Select

variable {P : Suite} {m n q h L : Nat} (F : Plan m q L) (hh : 0 < h) (K : Keys P)
  (e : P.SK ↪ Bits n) (f : Transform (Draw P m q h) n) (B : Player P n m)
  (k : Nat) (x : Draw P m q h)

local notation "D" => generate m q h hh K e
local notation "run" => Game.run (Source.game (Data.derived D f)) B k (fun _ ↦ false)

theorem ready_of_latest_log (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (cover : ∀ i r y, accept F.part k i r (Public.visible (run (x,y))) →
      (F.mask i r).LatestPast (run (x,y)).dag (run (x,y)).log ∧
        (F.mask i r).Timed (run (x,y)).dag (run (x,y)).log k (i.val+1)) :
    Ready F hh K e f B k x := by
  apply ready_of_timed F hh K e f B k x limit room
  intro i r y score
  obtain ⟨past, ok⟩ := cover i r y score
  have views := latest_of_log _ hh K e f k x y _ B limit past
  exact ⟨views.sources (allocated_derived hh K e f k x y _ B limit room), ok⟩

end Wide.Select
end Proofs.BeeKEM.Security.Live
