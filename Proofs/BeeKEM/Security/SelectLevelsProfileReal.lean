module

public import Proofs.BeeKEM.Security.SelectLevelsProfileTrace
public import Proofs.BeeKEM.Security.SelectLevelsRows

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open IdealSecret SingleChallenge

variable {m q h n k d l : Nat} {i j : Slot q} {c : Address m q h} {M N : Profile m q}

open HeaderLog

namespace Evidence

variable {P : Suite} {L : Type} [DecidableEq L]
  {t : Transcript (User m)} {x : Draw P m q h} {v : BeeKEM.Sample (User m) P}
  {hh : 0 < h} {z : Tags L m q h} {read : L → P.PK} {op : Nat} {u : User m} {τ : Tape P}
  {same : Equality m q h}

theorem Valid.sources (ok : (view k t z).Valid M)
    (sim : HeaderLog.Matches hh x v t.dag t.log z read) : M.Sources x v := by
  intro op mem a τ sent tree l lt active p hp
  have layer := input_layer (k := k) sim mem sent lt
  obtain ⟨dst,known,old,marked⟩ :=
    (ok.2 (Repeated.slot q op)).2 l _ layer active _ (List.mem_map_of_mem hp)
  exact ⟨dst,old,marked,(Finset.mem_filter.mp known).2⟩

theorem valid_of_sources (ok : M.Sources x v) (free : M.leaves.OutsideWallet t.log k)
    (sim : HeaderLog.Matches hh x v t.dag t.log z read) : (view k t z).Valid M := by
  obtain ⟨leaf,row⟩ := (wallet (z := z)).mp free
  refine ⟨leaf,fun i ↦ ⟨row i,?_⟩⟩
  intro l ps found active s hs
  have sent : issued t i = true := by
    by_contra off
    simp only [view,ite_eq_right off,List.getElem?_nil] at found
    contradiction
  obtain ⟨u,up⟩ := issued_iff.mp sent
  obtain ⟨mem,τ,ev⟩ := update_of_log sim.log (Nat.succ_pos _) up
  have dep := depth_eq (k := k) sim mem ev
  rw [slot_number] at dep
  have lt := (List.getElem?_eq_some_iff.mp found).choose
  rw [dep] at lt
  have layer := input_layer (k := k) sim mem ev lt
  rw [slot_number] at layer
  obtain rfl := Option.some.inj (found.symm.trans layer)
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
  have foundDst := ok _ mem _ _ ev l lt
  rw [slot_number] at foundDst
  obtain ⟨dst,old,marked,value⟩ := foundDst active p hp
  exact ⟨dst,Finset.mem_filter.mpr ⟨Finset.mem_univ _,value⟩,old,marked⟩

theorem valid_iff (sim : HeaderLog.Matches hh x v t.dag t.log z read) :
    (view k t z).Valid M ↔ M.Sources x v ∧ M.leaves.OutsideWallet t.log k :=
  ⟨fun ok ↦ ⟨ok.sources sim,ok.wallet_of_view⟩,
    fun ⟨src,free⟩ ↦ valid_of_sources src free sim⟩

theorem gate_iff (sim : HeaderLog.Matches hh x v t.dag t.log z read) :
    (view k t z).Valid M ↔ Gate.Passed (check M (table x)) v ∧ M.leaves.OutsideWallet t.log k := by
  rw [valid_iff sim,passed_iff sim.allocated]

def full (E : Evidence m q h) (i : Slot q) : Bool :=
  E.feasible i (E.inputs i).length

theorem full_iff (sim : HeaderLog.Matches hh x v t.dag t.log z read)
    (mem : op ∈ v.seen) (sent : v.ops op = .update u τ) :
    (view k t z).full (Repeated.slot q op) = true ↔
      ∃ M : Profile m q, M.Sources x v ∧ M.leaves.OutsideWallet t.log k ∧
        (v.net.materialize (v.net.dag.past op)).depth < M.keep (Repeated.slot q op) := by
  rw [full,depth_eq sim mem sent,feasible_iff (sim.allocated.row _ mem _ _ sent).1]
  simp only [valid_iff sim,and_assoc]

def observe (k : Nat) (t : Transcript (User m)) (same : Equality m q h) : Evidence m q h :=
  view k t (HeaderLog.label same)

def select (k : Nat) (t : Transcript (User m)) (same : Equality m q h) : Profile m q :=
  (observe k t same).optimal

section Actual

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (f : Transform (Draw P m q h) n)
  (k : Nat) (x : Draw P m q h) (y : Nat → Bits n) (w : Nat → Bool) (B : Player P n m)

local notation "D" => generate m q h hh K e
local notation "Y" => Data.derivedFinal D f B k w (x,y)
local notation "run" => Game.run (Source.game (Data.derived D f)) B k w (x,y)

theorem actual_valid (queries : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (eq : Faithful same (table x)) :
    (observe k (run) same).Valid M ↔ M.Sources x (Y) ∧ M.leaves.OutsideWallet (run).log k := by
  obtain ⟨_,inj,values⟩ := eq.read
  exact valid_iff (HeaderLog.actual hh K e f k x y w B queries room inj values)

theorem actual_select (queries : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (eq : Faithful same (table x)) :
    let chosen := select k (run) same
    chosen.Sources x (Y) ∧ chosen.leaves.OutsideWallet (run).log k :=
  (actual_valid hh K e f k x y w B queries room eq).mp (optimal_valid _)

theorem actual_full_iff (queries : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (eq : Faithful same (table x)) (mem : op ∈ (Y).seen) (sent : (Y).ops op = .update u τ) :
    (observe k (run) same).full (Repeated.slot q op) = true ↔
      ∃ M : Profile m q, M.Sources x (Y) ∧ M.leaves.OutsideWallet (run).log k ∧
        ((Y).net.materialize ((Y).net.dag.past op)).depth < M.keep (Repeated.slot q op) := by
  obtain ⟨_,inj,values⟩ := eq.read
  exact full_iff (HeaderLog.actual hh K e f k x y w B queries room inj values) mem sent

end Actual

end Evidence

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
