module

public import Proofs.BeeKEM.Security.SelectLevelsRankedMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Lineage

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Origin Finset

variable {v : BeeKEM.Sample (User m) P} {p : P.PK} {c j d : Nat}
    {u : User m} {τ : Tape P}

def Issued (v : BeeKEM.Sample (User m) P) (d : Nat) (p : P.PK) : Prop :=
  ∃ s, IssuedAt v.net v.ops v.seen p s ∧ s.height v.net = d

theorem issued_key (mem : c ∈ v.seen) (sent : v.ops c = .update u τ)
    (le : d ≤ (v.net.materialize (v.net.dag.past c)).depth) : Issued v d (τ.key d) :=
  ⟨_,issued_pathSlot v.honest mem sent le,pathSlot_height u le⟩

theorem issued_dummy (mem : c ∈ v.seen) (sent : v.ops c = .update u τ)
    (lt : j < (v.net.materialize (v.net.dag.past c)).depth) :
    Issued v 0 (τ.dummy (j+1)) :=
  ⟨.spare c (j+1),⟨mem,u,τ,sent,Nat.succ_pos _,lt,rfl⟩,rfl⟩

theorem issued_log (v : BeeKEM.Sample (User m) P) : LevelLog v.net v.seen (Issued v) := by
  apply LevelLog.of_honest v.honest
  · refine ⟨.person v.net.creator 0,?_,rfl⟩
    simp [IssuedAt,Network.issued,Network.personal]
  · intro i mem a b p add
    have msg := (v.honest i mem).2
    rw [add,Action.send] at msg
    refine ⟨.person b (i+1),?_,rfl⟩
    exact ⟨issued_succ_iff.mpr ⟨mem,.inl (by rw [msg]; rfl)⟩,
      by simp [Network.personal,msg,Message.fresh]⟩
  exact fun _ mem _ _ sent _ le ↦ issued_key mem sent le

theorem issued_sibling (mem : c ∈ v.seen) (u : User m) (j : Nat) :
    Security.Levels (Issued v) (siblingAt (v.net.materialize (v.net.dag.past c)) u j) :=
  ((issued_log v).materialize (v.closed c mem)).sibling u j

theorem issued_peer (mem : c ∈ v.seen) (sent : v.ops c = .update u τ)
    (lt : j < (v.net.materialize (v.net.dag.past c)).depth)
    (peer : p ∈ layerPeers (v.net.materialize (v.net.dag.past c)) u τ j) :
    ∃ d ≤ j, Issued v d p := by
  obtain ⟨s,src,le⟩ := peer_input v.closed v.honest mem lt peer
  exact ⟨_,le,s,src.issued v.closed mem sent lt,rfl⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Lineage
