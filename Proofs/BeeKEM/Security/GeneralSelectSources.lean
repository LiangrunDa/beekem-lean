module

public import Proofs.BeeKEM.Security.GeneralSelectSafe
public import Proofs.BeeKEM.Security.SelectPlan

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

open IdealSecret SingleChallenge

variable {P : Suite} {m n q h L : Nat} {hh : 0 < h}
  {M : Mask m q} {x : Draw P m q h} {v : BeeKEM.Sample (User m) P}

def Mask.Sources (M : Mask m q) (x : Draw P m q h) (v : BeeKEM.Sample (User m) P) : Prop :=
  ∀ op ∈ v.seen, ∀ a τ, v.ops op = .update a τ → M.row (Repeated.slot q op) = true →
    let t := v.net.materialize (v.net.dag.past op)
    ∀ j < t.depth, ∀ p ∈ layerPeers t a τ j,
      ∃ dst : Address m q h, old (Repeated.slot q op) dst ∧ M.mark dst = true ∧ table x dst = p

def Mask.Registered (M : Mask m q) (hh : 0 < h) (x : Draw P m q h)
    (v : BeeKEM.Sample (User m) P) : Prop :=
  ∀ op ∈ v.seen, ∀ a τ, v.ops op = .update a τ → M.row (Repeated.slot q op) = true →
    let t := v.net.materialize (v.net.dag.past op)
    ∀ j < t.depth, ∀ p ∈ layerPeers t a τ j,
      (∃ b, M.initial b = true ∧ p = table x (init b)) ∨ p = τ.dummy (j+1) ∨
      ∃ e l, 0 < e ∧ e < op ∧ M.row (Repeated.slot q e) = true ∧ l < h ∧
        p = (tape hh x (Repeated.slot q e)).key l

theorem Mask.Registered.sources (reg : M.Registered hh x v) (ok : Origin.Allocated hh x v) :
    M.Sources x v := by
  intro op mem a τ sent marked t j lt p hp
  obtain ⟨height, eq⟩ := ok.row op mem a τ sent
  rcases reg op mem a τ sent marked j lt p hp with
      ⟨b, selected, rfl⟩ | rfl | ⟨e, l, pos, earlier, picked, small, rfl⟩
  · exact ⟨init b, trivial, selected, rfl⟩
  · have small := lt.trans height
    refine ⟨spare (Repeated.slot q op) ⟨j,small⟩, trivial, rfl, ?_⟩
    simp only [eq, tape, dummyAt, Nat.add_sub_cancel, dite_eq_left small]
  · refine ⟨focus (Repeated.slot q e) ⟨l,small⟩, ?_, picked, ?_⟩
    · have bound := (ok.bound op mem).2
      change Repeated.slot q e < Repeated.slot q op
      rw [Fin.lt_def, Repeated.slot_val (earlier.le.trans bound), Repeated.slot_val bound]
      omega
    · simp only [tape, dite_eq_left small]

theorem Mask.Sources.passed (src : M.Sources x v) (ok : Origin.Allocated hh x v) :
    Gate.Passed (check M (table x)) v := by
  rw [Gate.passed_iff]
  intro op mem a τ sent t j lt p hp
  apply (eligible_iff M (Repeated.slot q op) (table x) p).mpr
  by_cases selected : M.row (Repeated.slot q op) = true
  · obtain ⟨dst, older, marked, value⟩ := src op mem a τ sent selected j lt p hp
    exact ⟨dst, older, by simp [Mask.allow, marked], value⟩
  · have focus := Ancestor.focus v.honest mem sent lt
    obtain ⟨dst, older, _, value⟩ := (ok.inputs mem sent lt focus).2 p hp
    exact ⟨dst, older, by simp [Mask.allow, selected], value⟩

variable (M : Mask m q) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
  (f : Transform (Draw P m q h) n) (k : Nat) (x : Draw P m q h) (y : Nat → Bits n)
  (w : Nat → Bool) (B : Player P n m)

local notation "D" => generate m q h hh K e
local notation "Y" => Data.derivedFinal D f B k w (x,y)

theorem allocated_derived (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h) :
    Origin.Allocated hh x (Y) := by
  rw [Data.adapt_final]
  exact Origin.allocated hh K e k (x,y) w ((D).adapt_bound f k x w limit) room

theorem passed_of_sources (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (src : M.Sources x (Y)) : Gate.Passed (check M (table x)) (Y) :=
  src.passed (allocated_derived hh K e f k x y w B limit room)

theorem passed_of_registered (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (reg : M.Registered hh x (Y)) : Gate.Passed (check M (table x)) (Y) := by
  have ok := allocated_derived hh K e f k x y w B limit room
  exact (reg.sources ok).passed ok

end Proofs.BeeKEM.Security.Live.Wide.Select
