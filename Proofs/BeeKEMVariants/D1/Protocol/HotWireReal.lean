module

public import Proofs.BeeKEMVariants.D1.Protocol.HotWireFrames
public import Proofs.BeeKEMVariants.D1.Protocol.HotWireWrites

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.HotWire

open BeeKEMVariants Security Head.LocalName
open IdealSecret PPT ScalarTransfer.KeyLaw UniformEntry
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage D1Wire

variable {Q M z : ℕ} {q b : Fin Q} {a x : Fin M} {e : Event (Fin M)} {i n : ℕ}
    {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P} {A : Type}
    (p : Frontier.Inputs S W m t r)
    (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    {X : Embedding.Draws S z (Q*(M+1))} {k : Code Word}

def Verdict (W : Wire P) (q b : Fin Q) (e : Event (Fin M)) (x : Fin M) (i : ℕ)
    (k : Code Word) (group auth : Word) (out : Work Word)
    (xs : List (Meta.Item M)) (db : Cache (Fin M)) : Prop :=
  match stage tr q b e x xs db with
  | .wait => False
  | .ordinary =>
      Home.Ordinary tr q x i ∧
      Stamp.Online (S := S) tr W b q e x k group auth out ∧
      committed tr q x = if gate tr q x i then 1 else 0
  | .reject =>
      ¬Home.Ordinary tr q x i ∧
      ¬(credit tr q x i && requested tr q x i) = true ∧
      Refused tr q ∧ committed tr q x = 0
  | .merge =>
      Catchup tr q b e x i xs ∧
      committed tr q x = if trial tr q b e x i xs then (records tr q b e x xs).length else 0

theorem verdict {j : ℕ} {u : Request (Fin M)} {xs : List (Meta.Item M)}
    {db : Cache (Fin M)} {group auth : Word} {out : Work Word}
    (cmd : tr.cmd q = .inr (.deliver a j x)) (idx : (tr.idx q).state.index a j = some i)
    (src : Home.Origin tr q.val i b u e) (eq : (a,j) = (e.author,Home.address tr b e))
    (sup : Supply tr q.val b e xs db)
    (frame : Meta.Publication (S := S) tr W b e k group auth out) :
    Verdict (S := S) tr W q b e x i k group auth out xs db := by
  rw [Verdict,stage_eq tr src sup.path sup.ready]
  by_cases full : (tr.idx q).state.hist.dag.past i ⊆ (tr.idx q).state.hist.inbox x
  · rw [ite_eq_left full]
    refine ⟨full,?_,ordinary_committed tr cmd idx full⟩
    have pub : tr.Posted b e := Index.event_iff.mpr src.actual
    have h := D1Paid.issued_flags tr pub src.before q.isLt.le sup.path x
    dsimp only at h
    rw [ite_eq_left ((check_iff _ _).mpr sup.ready)] at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact Stamp.online tr pub src.before cmd sup.path h
      ((Stamp.predecessor tr src sup.path h).mpr full) frame
  rw [ite_eq_right full]
  by_cases yes : (credit tr q x i && requested tr q x i) = true
  · rw [ite_eq_left yes]
    have go := catchup tr src sup cmd idx full yes
    exact ⟨go,merged_committed tr go⟩
  rw [ite_eq_right yes]
  have stop := reject tr cmd idx full yes
  exact ⟨full,yes,stop,none_added tr stop x⟩

end Proofs.BeeKEM.Variants.C1.HotWire
