module

public import Proofs.BeeKEM.Security.WideCorrectPlan
public import Proofs.BeeKEM.Security.GeneralLiveLevels
public import Proofs.BeeKEM.Security.LiveWaveSource

@[expose] public section

namespace Proofs.BeeKEM.Security.Live

open IdealSecret SingleChallenge

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n m q h : Nat}

theorem Data.final_peer_sources (D : Data U Ω P n)
    (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)
    (A : Game.Player U (Controller.Reply n (Reply U P))) {c : Nat}
    {u : U} {τ : Tape P} (hi : c ∈ (D.controller.final A k w ω).seen)
    (up : (D.controller.final A k w ω).ops c = .update u τ) :
    let N := (D.controller.final A k w ω).net
    ProvedPeerSources D ω.1 ⟨u, c, N.materialize (N.dag.past c)⟩ := by
  intro N j lt p peer
  obtain rfl := D.final_tape k ω w A hi up
  rcases D.final_peer k ω w A hi up lt peer with spare | init |
      ⟨i, _, pos, before, x, _, d, le, _, key⟩
  · exact .inr (.inl spare)
  · exact .inl init
  · exact .inr (.inr ⟨x, i, d, pos, before, le, key⟩)

namespace Wide.Correct

variable {K : Keys P} {e : P.SK ↪ Bits n} {x : Draw P m q h}
    {p : Public.Root (User m) P}

theorem slot_before {i j : Nat} (pos : 0 < i) (lt : i < j) (le : j ≤ q+1) :
    Repeated.slot q i < Repeated.slot q j := by
  rw [Fin.lt_def, Repeated.slot_val (lt.le.trans le), Repeated.slot_val le]
  omega

theorem peer_mem (hh : 0 < h) (src : ProvedPeerSources (generate m q h hh K e) x p)
    (height : p.tree.depth ≤ h) (bound : p.op ≤ q+1)
    {j : Nat} (lt : j < p.tree.depth) {a : P.PK}
    (mem : a ∈ layerPeers p.tree p.author (tape hh x (Repeated.slot q p.op)) j) :
    a ∈ List.ofFn (prior (Repeated.slot q p.op) (table x)) := by
  let i := Repeated.slot q p.op
  have small := lt.trans_le height
  rcases src j lt _ mem with ⟨u, rfl⟩ | rfl | ⟨_, op, d, pos, before, le, rfl⟩
  · exact prior_mem (tab := table x) (s := init u) (i := i) trivial
  · change (tape hh x i).dummy (j+1) ∈ _
    simp only [tape, dummyAt, Nat.add_sub_cancel, dite_eq_left small]
    exact prior_mem (tab := table x) (s := spare i ⟨j, small⟩) (i := i) trivial
  · have used := le.trans_lt small
    change (tape hh x (Repeated.slot q op)).key d ∈ _
    simp only [tape, dite_eq_left used]
    exact prior_mem (tab := table x) (s := focus (Repeated.slot q op) ⟨d, used⟩)
      (i := i) (slot_before pos before bound)

theorem good_root (hh : 0 < h) (valid : Valid K x) (good : Good x)
    (src : ProvedPeerSources (generate m q h hh K e) x p) (perfect : p.tree.Perfect)
    (height : p.tree.depth ≤ h) (bound : p.op ≤ q+1) :
    (p.tree.plan K p.author (tape hh x (Repeated.slot q p.op))).Ok :=
  good_plan hh valid good _ perfect height (fun _ lt _ mem ↦ peer_mem hh src height bound lt mem)

end Wide.Correct
end Proofs.BeeKEM.Security.Live
