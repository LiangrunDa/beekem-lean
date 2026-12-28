module

public import Proofs.BeeKEMVariants.D1.Paths.AccessExpired
public import Proofs.BeeKEMVariants.D1.Wire.Codec

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1ReadWire
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open D1Access D1Traverse D1Wire
variable {α β γ A : Type} {Q M n i j k l : ℕ} {x : Fin M} {q : Fin Q}
  {e f : ℕ → Fin Q} {ids : View} {s : Site Q M α γ}
  {a : Variants.C1.Event (Fin M)} {c : Change} {tr : Stage.Trace Q M α β γ A}
  {order : Fin Q → List ℕ}

def layout (refs : List (Head.LocalName.Ref (Fin M))) : Meta.Edit (Fin M) →
    Option (NamedOp M)
  | .inr births => some (.first births)
  | .inl c =>
    match refs with
    | [.inl prior] => some (.revise prior c)
    | _ => none

def extract (h : Meta.Record (Fin M)) (xs : Patch α γ) : Option (Named M α γ) :=
  match h.kind with
  | .inl _ => none
  | .inr main =>
    (layout h.header.refs main.edit).map fun op ↦
      ⟨h.header.name,main.op.event h.header.name.1,xs,op⟩

def unpack (delivery : Codec.Delivery M) : Option (Named M Word Word) :=
  extract delivery.1 delivery.2.2

noncomputable section

theorem origin_name (ok : Origin tr n i q) :
    (Meta.causal tr q ((tr.base n).state.hist.event i)).name = labelAt tr n i := by
  have mem : i ∈ (tr.base (q.val+1)).state.hist.seen := by
    rw [show (tr.base (q.val+1)).state.hist = _ from Meta.history_eq tr ok.pub]
    exact Finset.mem_insert.mpr (.inl ok.rank.symm)
  have same := Head.LocalName.address_stable (tr.sound _ q.isLt).valid
    (tr.later (n := q.val+1) ok.earlier ok.le) mem
  dsimp only [Meta.causal,Head.LocalName.header,Meta.afterState,labelAt]
  rw [ok.rank,same]

theorem origin_ref (ok : Origin tr n i q)
    (old : (Address.args tr q ((tr.base n).state.hist.event i)).source = some j) :
    let a := (tr.base n).state.hist.event i
    (Meta.causal tr q a).refs = [.inl (labelAt tr n j)] ∧
      Meta.source tr q a = some ((tr.idx q).book j) := by
  intro a
  have good : (Address.args tr q a).good (tr.idx q).state.hist a
      (D1Reset.OnTrace.cached tr q) := D1Reset.reference_good ..
  change (Address.args tr q a).source = some j at old
  rw [D1Reset.Input.good,old] at good
  obtain ⟨seen,eq⟩ := good
  have one := (Meta.tracked tr q a.author).single.2 j eq
  rw [tr.old] at seen
  have same := Head.LocalName.address_stable (tr.sound _ q.isLt.le).valid
    (tr.later ok.earlier.le ok.le) seen
  constructor
  · rw [Meta.prior_links,one,labelAt,same,tr.old]
    rfl
  simp [Meta.source,sourceVersion,eq,(tr.idx q).state.hist.dag.cut_event]

end
end BeeKEMVariants.Dynamic.D1ReadWire
