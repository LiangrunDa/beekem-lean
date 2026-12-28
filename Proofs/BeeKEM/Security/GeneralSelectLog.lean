module

public import Proofs.BeeKEM.Security.GeneralSelectClosed

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

open IdealSecret SingleChallenge

variable {P : Suite} {m n q h k L c : Nat} {M : Mask m q} {g : DAG}
  {qs : List (Query (User m))} {v : BeeKEM.Sample (User m) P}

def Mask.Past (M : Mask m q) (g : DAG) (qs : List (Query (User m))) : Prop :=
  ∀ op, 0 < op → op ≤ q+1 → ∀ a, Query.update a op ∈ qs → M.row (Repeated.slot q op) = true →
    (∀ b, b ≠ a → M.initial b = true ∨ ∃ i ∈ g.past op,
      0 < i ∧ Query.update b i ∈ qs ∧ ∀ j ∈ g.past op, ∀ u, Query.add u b j ∈ qs → j < i) ∧
    (∀ e ∈ g.past op, IsUpdate qs e → M.row (Repeated.slot q e) = true)

theorem Mask.Past.of_prefix
    (initial : ∀ b, M.initial b = true)
    (rows : ∀ i j, M.row i = true → j < i → M.row j = true) :
    M.Past g qs := by
  intro op _ small a _ selected
  refine ⟨fun b _ ↦ .inl (initial b), ?_⟩
  intro e he _
  have lt := g.ranked he
  have le : Repeated.slot q e ≤ Repeated.slot q op := by
    rw [Fin.le_def, Repeated.slot_val (lt.le.trans small), Repeated.slot_val small]
    omega
  exact le.eq_or_lt.elim (fun eq ↦ eq.symm ▸ selected) (rows _ _ selected)

theorem Mask.Past.closed (past : M.Past g qs) (bound : Origin.Bounded q v)
    (log : Archive.PublicLog v g qs) (adds : RecordsAdds v.net v.seen qs) : M.Closed v := by
  rw [← log.graph] at past
  intro op mem a τ sent selected s
  have update : Query.update a op ∈ qs := by
    apply (log.records op mem a).mpr
    rw [(v.honest op mem).2, sent, Action.send]
    rfl
  obtain ⟨init, rows⟩ := past op (bound op mem).1 (bound op mem).2 a update selected
  have sub := v.closed op mem
  constructor
  · intro b ne _
    rcases init b ne with marked | ⟨i, hi, pos, up, before⟩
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
  · intro e he rot
    apply rows e he
    cases eq : v.net.msg e with
    | update u path ds =>
      exact ⟨u, (log.records e (sub he) u).mpr (by rw [eq]; rfl)⟩
    | _ => rw [Network.isUpdate, eq] at rot; contradiction

variable (M : Mask m q) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
  (f : Transform (Draw P m q h) n) (k : Nat) (x : Draw P m q h) (y : Nat → Bits n)
  (w : Nat → Bool) (B : Player P n m)

local notation "D" => generate m q h hh K e
local notation "Y" => Data.derivedFinal D f B k w (x,y)
local notation "run" => Game.run (Source.game (Data.derived D f)) B k w (x,y)

theorem closed_of_past (limit : Game.QueryBound B (q+1)) (past : M.Past (run).dag (run).log) :
    M.Closed (Y) := by
  have log := Archive.public_log_derived (D) f k (x,y) w B
  refine past.closed ?_ log ?_
  · rw [Data.adapt_final]
    exact Origin.bounded (D) k (x,y) w ((D).adapt_bound f k x w limit)
  · rw [Data.adapt_run, Data.adapt_final]
    exact ((D).publishes.recorded _ k w _).1

theorem passed_of_past (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (past : M.Past (run).dag (run).log) : Gate.Passed (check M (table x)) (Y) :=
  passed_of_closed M hh K e f k x y w B limit room
    (closed_of_past M hh K e f k x y w B limit past)

end Proofs.BeeKEM.Security.Live.Wide.Select

namespace Proofs.BeeKEM.Security.Live.Wide.Select

open IdealSecret SingleChallenge

variable {P : Suite} {m n q h L : Nat} (F : Plan m q L) (hh : 0 < h) (K : Keys P)
  (e : P.SK ↪ Bits n) (f : Transform (Draw P m q h) n) (B : Player P n m)
  (k : Nat) (x : Draw P m q h)

local notation "D" => generate m q h hh K e
local notation "run" => Game.run (Source.game (Data.derived D f)) B k (fun _ ↦ false)
local notation "final" => Data.derivedFinal D f B k (fun _ ↦ false)

theorem ready_of_views (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (cover : ∀ i r y, accept F.part k i r (Public.visible (run (x,y))) →
      (F.mask i r).Views (final (x,y)) ∧
        (F.mask i r).Safe (run (x,y)).dag (run (x,y)).log k (i.val+1)) :
    Ready F hh K e f B k x := by
  apply ready_of_sources F hh K e f B k x limit room
  intro i r y score
  obtain ⟨views, ok⟩ := cover i r y score
  exact ⟨views.sources (allocated_derived hh K e f k x y _ B limit room), ok⟩

theorem ready_of_log (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (cover : ∀ i r y, accept F.part k i r (Public.visible (run (x,y))) →
      (F.mask i r).Past (run (x,y)).dag (run (x,y)).log ∧
        (F.mask i r).Safe (run (x,y)).dag (run (x,y)).log k (i.val+1)) :
    Ready F hh K e f B k x := by
  apply ready_of_views F hh K e f B k x limit room
  intro i r y score
  obtain ⟨past, ok⟩ := cover i r y score
  exact ⟨(closed_of_past _ hh K e f k x y _ B limit past).views, ok⟩

end Proofs.BeeKEM.Security.Live.Wide.Select
