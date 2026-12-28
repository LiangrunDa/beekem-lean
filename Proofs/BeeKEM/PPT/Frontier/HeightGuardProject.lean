module

public import Proofs.BeeKEM.PPT.Frontier.MachineFinal

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.HeightGuard

open IdealSecret
open Live Live.Wide Live.Wide.Select Levels

variable {P : Suite} {n m q h : Nat} (K : Keys P) (e : P.SK ↪ Bits n)

def Covered (hh : 0 < h) (x : Draw P m q h) : Prop :=
  ∀ p : Public.Root (User m) P, ProvedPeerSources (generate m q h hh K e) x p →
    p.tree.depth ≤ Nat.clog 2 (q+2) → p.op ≤ q+1 →
    ∀ l < p.tree.depth,
    ∀ a ∈ layerPeers p.tree p.author (tape hh x (Repeated.slot q p.op)) l,
      (Correct.trial K (tape hh x (Repeated.slot q p.op)) l a).ok

theorem of_good (hh : 0 < h) (x : Draw P m q h) (room : Nat.clog 2 (q+2) ≤ h)
    (valid : Wide.Valid K x) (good : Correct.Good x) : Covered K e hh x := by
  intro p src depth bound l lt a mem
  have height := depth.trans room
  exact Correct.trial_ok hh valid good _ ⟨l,lt.trans_le height⟩
    (Correct.peer_mem hh src height bound lt mem)

variable (hh : 0 < h) (x : Draw P m q (h+1))

private theorem project_sources {p : Public.Root (User m) P}
    (src : ProvedPeerSources (generate m q (h+1) (Nat.succ_pos h) K e) x p)
    (depth : p.tree.depth ≤ h) :
    ProvedPeerSources (generate m q h hh K e) (Height.project x) p := by
  intro l lt a mem
  have low := lt.trans_le depth
  simp only [generate,Height.peers hh x _ _ _ low] at mem
  rcases src l lt a mem with ⟨u,eq⟩ | eq | ⟨u,j,d,pos,before,le,eq⟩
  · exact .inl ⟨u,eq⟩
  · exact .inr (.inl (eq.trans (Height.dummy hh x _ low).symm))
  · exact .inr (.inr ⟨u,j,d,pos,before,le,eq.trans (Height.key hh x _ (le.trans low.le)).symm⟩)

theorem lift (room : Nat.clog 2 (q+2) ≤ h) (good : Covered K e hh (Height.project x)) :
    Covered K e (Nat.succ_pos h) x := by
  intro p src depth bound l lt a mem
  have height := depth.trans room
  have low := lt.trans_le height
  have old := project_sources K e hh x src height
  rw [← Height.peers hh x _ _ _ low] at mem
  have prior := Correct.peer_mem hh old height bound lt mem
  have ok := good p old depth bound l lt a mem
  rw [Correct.trial,Height.key hh x _ low.le,Height.key hh x _ low,
    Height.coins hh x _ low prior] at ok
  exact ok

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.HeightGuard
