module

public import Proofs.BeeKEM.Security.WideScore
public import Proofs.BeeKEM.Security.WideCorrectPeers
public import Proofs.BeeKEM.Security.LiveWave
public import Proofs.BeeKEM.Security.LiveOpen

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide

open IdealSecret SingleChallenge
variable {U R Ω : Type} {P : Suite} {n m q h k : Nat}

def NoCompromise : Strategy U R → Prop
  | .stop _ => True
  | .ask r next => (∀ u, r ≠ .compromise u) ∧ ∀ z, NoCompromise (next z)

def NeverCompromise (A : Game.Player U R) : Prop := ∀ hello, NoCompromise (A hello)

namespace Range

variable [DecidableEq U] {I : Public.Inputs U P} {D : Data U Ω P n} {x : Ω}
  {s : Public.State U P} {g : Public.Group U P}
  {a : Strategy U (Controller.Reply n (Reply U P))}
  {roots : Public.Root U P → Prop}

theorem never (ok : NoCompromise a) : I.FollowsRoots k (fun _ ↦ True) s a := by
  induction a generalizing s with
  | stop => trivial
  | ask r next ih =>
    refine ⟨?_, fun y ↦ ih y (ok.2 y)⟩
    cases r with
    | compromise x => exact (ok.1 x rfl).elim
    | update => cases s.1 <;> simp [Public.Admits]
    | _ => cases s.1 <;> trivial

theorem restrict (none : I.FollowsRoots k (fun _ ↦ True) s a)
    (many : I.FollowsOpen k roots (fun _ _ ↦ True) s a) : I.FollowsRoots k roots s a := by
  induction a generalizing s with
  | stop => trivial
  | ask r next ih =>
    refine ⟨?_, fun y ↦ ih y (none.2 y) (many.2 y)⟩
    cases r with
    | compromise => exact False.elim none.1
    | _ => exact many.1

theorem depth (history : Wave.Authentic I g) (u : U) :
    (g.tree u).depth ≤ Nat.clog 2 (g.rank-1+2) := by
  have sub : g.inbox u ⊆ Finset.Ioo 0 g.rank := by
    intro i hi
    have mem := g.sub u hi
    exact Finset.mem_Ioo.mpr ⟨(history.history i mem).1, lt_nextId mem⟩
  have le := Finset.card_le_card sub
  rw [Nat.card_Ioo, Nat.sub_zero] at le
  have size : addCountOn g.net (g.inbox u) ≤ g.rank - 1 :=
    (Finset.card_filter_le _ _).trans le
  exact (depth_materialize _ _).trans (Nat.clog_mono_right _ (Nat.add_le_add_right size 2))

def Located (D : Data U Ω P n) (x : Ω) (p : Public.Root U P) : Prop :=
  p.tree.Perfect ∧ p.tree.depth ≤ Nat.clog 2 (p.op-1+2) ∧ ProvedPeerSources D x p

theorem open_roots (verified : Wave.Verified (D.publicInputs x) s.1) :
    (D.publicInputs x).FollowsOpen k (Located D x) (fun _ _ ↦ True) s a := by
  induction a generalizing s with
  | stop => trivial
  | ask r next ih =>
    refine ⟨?_, fun y ↦ ih y (verified.step k r)⟩
    cases r with
    | compromise => exact fun _ _ ↦ trivial
    | update u =>
      cases eq : s.1 with
      | none => trivial
      | some g =>
        have history := verified g eq
        exact fun _ ↦ ⟨(materialize_fits _ _).perfect, depth history u, history.sources u⟩
    | _ => cases s.1 <;> trivial

end Range

theorem open_range (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) {A : Player P n m}
    (x : Draw P m q h) (k : Nat) (queries : Game.QueryBound A (q+1))
    (room : Nat.clog 2 (q+2) < h) :
    ((generate m q h hh K e).publicInputs x).OpenMulti k A (fun p ↦
      p.tree.Perfect ∧ p.tree.depth < h ∧ p.op ≤ q+1 ∧
      ∀ l < p.tree.depth, ∀ a ∈ layerPeers p.tree p.author (tape hh x (Repeated.slot q p.op)) l,
        a ∈ List.ofFn (prior (Repeated.slot q p.op) (table x))) (fun _ _ ↦ True) := by
  let D := generate m q h hh K e
  have all : (D.publicInputs x).OpenMulti k A (Range.Located D x) (fun _ _ ↦ True) :=
    Range.open_roots (s := (none, ∅)) (fun _ eq ↦ nomatch eq)
  apply (all.bounded queries).roots_mono
  rintro p ⟨⟨pf, depth, source⟩, bound⟩
  have height := depth.trans_lt ((Nat.clog_mono_right 2
    (show p.op-1+2 ≤ q+2 by omega)).trans_lt room)
  exact ⟨pf, height, bound, fun _ lt _ mem ↦ Correct.peer_mem hh source height.le bound lt mem⟩

theorem multi_range_of_multi (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) {A : Player P n m}
    (x : Draw P m q h) (k : Nat) (queries : Game.QueryBound A (q+1))
    (room : Nat.clog 2 (q+2) < h)
    (many : ((generate m q h hh K e).publicInputs x).Multi k A (fun _ ↦ True)) :
    ((generate m q h hh K e).publicInputs x).Multi k A (fun p ↦
      p.tree.Perfect ∧ p.tree.depth < h ∧ p.op ≤ q+1 ∧
      ∀ l < p.tree.depth, ∀ a ∈ layerPeers p.tree p.author (tape hh x (Repeated.slot q p.op)) l,
        a ∈ List.ofFn (prior (Repeated.slot q p.op) (table x))) :=
  Range.restrict many (open_range hh K e x k queries room)

theorem multi_range (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) {A : Player P n m}
    (x : Draw P m q h) (k : Nat) (queries : Game.QueryBound A (q+1))
    (room : Nat.clog 2 (q+2) < h) (never : NeverCompromise A) :
    ((generate m q h hh K e).publicInputs x).Multi k A (fun p ↦
      p.tree.Perfect ∧ p.tree.depth < h ∧ p.op ≤ q+1 ∧
      ∀ l < p.tree.depth, ∀ a ∈ layerPeers p.tree p.author (tape hh x (Repeated.slot q p.op)) l,
        a ∈ List.ofFn (prior (Repeated.slot q p.op) (table x))) :=
  multi_range_of_multi hh K e x k queries room (Range.never (never _))

end Proofs.BeeKEM.Security.Live.Wide
