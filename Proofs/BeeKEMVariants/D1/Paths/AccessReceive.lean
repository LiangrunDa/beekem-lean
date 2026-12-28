module

public import Proofs.BeeKEMVariants.D1.Paths.AccessNamed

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

def Directory.resolve (d : Directory Q M) (fallback : Fin Q) (name : Label M) :=
  (d.find name).getD fallback

def Device.receive (before : Device Q M α β γ) (x : Fin M) (id : Fin Q)
    (msg : Named M α γ) : Device Q M α β γ :=
  let dir := before.names.insert msg.label id
  let p := msg.parse (dir.resolve id)
  ⟨dir,before.records.applyOne x p,before.privateKeys⟩

structure Station (Q M : ℕ) (α β γ : Type) where
  size : ℕ
  device : Device Q M α β γ

def Station.receive (before : Station Q M α β γ) (x : Fin M)
    (msg : Named M α γ) : Option (Station Q M α β γ) :=
  if h : before.size < Q then
    some ⟨before.size+1,before.device.receive x ⟨before.size,h⟩ msg⟩
  else none

noncomputable section

theorem resolve_item (le : n ≤ Q) (here : i ∈ (tr.base n).state.hist.inbox x)
    {d : Directory Q M} (given : Indexed tr e n ((tr.base n).state.hist.inbox x) d)
    (fallback : Fin Q) (whereAt : Fin Q) :
    (named tr n i fallback).parse (d.resolve whereAt) = item tr e n i := by
  refine parse_named le here fallback _ ?_
  intro j mem
  rw [Directory.resolve,labelAt,given.found _ mem]
  rfl

theorem receive_eq (le : n ≤ Q) (here : i ∈ (tr.base n).state.hist.inbox x)
    (before : Device Q M α β γ)
    (given : Indexed tr e n ((tr.base n).state.hist.inbox x)
      (before.names.insert (labelAt tr n i) (e i)))
    (fallback : Fin Q) :
    before.receive x (e i) (named tr n i fallback) =
      ⟨before.names.insert (labelAt tr n i) (e i),
        before.records.applyOne x (item tr e n i),before.privateKeys⟩ := by
  have lab : (named tr n i fallback).label = labelAt tr n i := rfl
  rw [Device.receive,lab]
  dsimp only
  rw [resolve_item le here given fallback (e i)]

end
end BeeKEMVariants.Dynamic.D1Access
