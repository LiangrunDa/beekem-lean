module

public import Proofs.BeeKEMVariants.D1.Paths.AccessTransition

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Access
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

open D1Traverse
variable {α β γ A : Type} {Q M n i j k l : ℕ} {x : Fin M} {q : Fin Q}
  {e f : ℕ → Fin Q} {ids : View} {s : Site Q M α γ}
  {a : Variants.C1.Event (Fin M)} {c : Change} {tr : Stage.Trace Q M α β γ A}
  {order : Fin Q → List ℕ}

inductive NamedOp (M : ℕ) where
  | first (births : List (Label M))
  | revise (origin : Label M) (change : Change)

structure Named (M : ℕ) (α γ : Type) where
  label : Label M
  event : Variants.C1.Event (Fin M)
  patch : Patch α γ
  op : NamedOp M

def NamedOp.parse (loc : Label M → Fin Q) : NamedOp M → Operation Q
  | .first births => .first (births.map fun a ↦ (loc a).val)
  | .revise old c => .revise (loc old) c

def Named.parse (loc : Label M → Fin Q) (p : Named M α γ) : Packet Q M α γ :=
  ⟨loc p.label,p.event,p.patch,p.op.parse loc⟩

def Named.reads (p : Named M α γ) : ℕ :=
  match p.op with
  | .first births => 1 + births.length
  | .revise .. => 2

noncomputable section

def labelAt (tr : Trace Q M α β γ A) (n i : ℕ) :=
  Head.LocalName.address (tr.base n).state i

def namedOp (tr : Trace Q M α β γ A) (n : ℕ) (q : Fin Q)
    (a : Variants.C1.Event (Fin M)) : NamedOp M :=
  let p := Address.args tr q a
  match p.source with
  | none => .first (p.births.map (labelAt tr n))
  | some j => .revise (labelAt tr n j) (action (tr.idx q).state.hist ((tr.idx q).book j) a)

def named (tr : Trace Q M α β γ A) (n i : ℕ) (fallback : Fin Q) : Named M α γ :=
  let a := (tr.base n).state.hist.event i
  let q := (lookup tr.flags i).getD fallback
  ⟨labelAt tr n i,a,Recover.messages tr n i,namedOp tr n q a⟩

theorem parse_op (tr : Trace Q M α β γ A) (n : ℕ) (q : Fin Q)
    (a : Variants.C1.Event (Fin M)) (loc : Label M → Fin Q) :
    (namedOp tr n q a).parse loc = instruction tr (loc ∘ labelAt tr n) q a := by
  dsimp only [namedOp,instruction]
  cases (Address.args tr q a).source with
  | none => simp only [NamedOp.parse,List.map_map,Address.list,Function.comp_def]
  | some _ => rfl

theorem parse_named (le : n ≤ Q) (here : i ∈ (tr.base n).state.hist.inbox x)
    (fallback : Fin Q) (loc : Label M → Fin Q)
    (found : ∀ j ∈ (tr.base n).state.hist.inbox x, loc (labelAt tr n j) = e j) :
    (named tr n i fallback).parse loc = item tr e n i := by
  obtain ⟨b,ok⟩ := origin (tr := tr) le ((tr.base n).state.hist.sub x here)
  rw [ok.item,named,ok.born]
  dsimp only [Named.parse,Option.getD_some]
  rw [parse_op,found i here,ok.support (e := loc ∘ labelAt tr n) here found]

end
end BeeKEMVariants.Dynamic.D1Access
