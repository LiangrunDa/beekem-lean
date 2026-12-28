module

public import Proofs.BeeKEMVariants.D1.Protocol.HomeRun
public import Proofs.BeeKEMVariants.D1.Wire.WireHead

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Stamp

open Security
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q b : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ}

variable {U : Type}

structure Fields (U : Type) where
  name : Head.LocalName.Name U
  op : D1Wire.Meta.Operation U
  structural : ℕ

def extract (h : D1Wire.Meta.Record U) : Option (Fields U) :=
  match h.kind with
  | .inl _ => none
  | .inr m => some ⟨h.header.name,m.op,m.structural⟩

def label : D1Wire.Meta.Operation U → Permit.Stamp
  | .grant _ j r a => (j,r,a)
  | _ => (0,0,0)

def Fields.packet (f : Fields U) : Permit.Packet U :=
  ⟨f.op.event f.name.1, f.structural, label f.op⟩

theorem drops (g : History (Fin M)) (s : View) (x : Fin M) :
    (Permit.count g.event s x).drops = (Threshold.removals g.event s x).card := by
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro i _
  exact Policy.removed_iff.trans Boundary.target_eq.symm

def fields (q : Fin Q) (a : Event (Fin M)) : Fields (Fin M) :=
  let h := (tr.idx q).state.hist
  ⟨(a.author,Home.address tr q a), D1Wire.Meta.operation h a,
    Threshold.size h.event (h.inbox a.author)⟩

theorem extract_record (pub : tr.Posted q e) (bits : ℕ) :
    extract (D1Wire.Meta.record tr q e bits) = some (fields tr q e) := by
  simp only [extract,D1Wire.Meta.record,D1Wire.Meta.mainData,D1Wire.Meta.author_count tr pub]
  rfl

theorem packet (q : Fin Q) (e : Event (Fin M)) :
    (fields tr q e).packet = Home.issued tr q e := by
  have ok := (Home.atRound tr q).fits e.author
  rw [Home.issued,ok.tally]
  change Permit.Packet.mk ((D1Wire.Meta.operation _ e).event e.author) _ _ = _
  rw [D1Wire.Meta.operation_event]
  cases e <;> simp only [fields, D1Wire.Meta.operation, label,Permit.issue, Permit.totals,
    Permit.stamp, drops]
  rfl

theorem requests (n : ℕ) (bound : n ≤ Q) :
    D1Wire.Meta.requests tr n = Home.requests tr n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    let b : Fin Q := ⟨m,bound⟩
    rw [D1Wire.Meta.requests,dite_eq_left (show m < Q from bound),ih b.isLt.le]
    rw [show m+1 = b.val+1 by rfl, Home.requests_step]
    cases tr.cmd b <;> rfl

theorem at_origin (src : Home.Origin tr q.val i b r e) (bits : ℕ) :
    extract (D1Wire.Meta.record tr b e bits) = some (fields tr b e) ∧
    (fields tr b e).packet = Permit.packet (tr.idx q).state.hist i := by
  have pub : tr.Posted b e := Index.event_iff.mpr src.actual
  exact ⟨extract_record tr pub _, (packet tr b e).trans (Home.at_packet tr src)⟩

theorem extra {h : D1Wire.Meta.Record U} (aux : h.kind = .inl ()) :
    extract h = none := by rw [extract,aux]

end Proofs.BeeKEM.Variants.C1.Stamp
