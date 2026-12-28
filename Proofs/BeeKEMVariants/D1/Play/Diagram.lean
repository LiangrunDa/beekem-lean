module

public import Proofs.BeeKEMVariants.D1.Play.Round

@[expose] public section

noncomputable section

namespace BeeKEMVariants.Dynamic.Play
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Roster Stage Controller Replay
open Live.Wide.Select.Meter (Actor)

variable {Q M : ℕ} {P S W A : Type}
    {q : Fin Q} {s : Public Q M P W} {r : Request (Fin M)}

abbrev Diagram (Q M : ℕ) (W : Type) :=
  Preload.Tree (Point Q M) W (Transcript (Fin M))

def save (r : Request (Fin M)) (a : Report Q M P S W) :
    Diagram Q M W → Diagram Q M W
  | .leaf t => .leaf (t.record r a)
  | .ask i next => .ask i fun v ↦ save r a (next v)

theorem save_run (a : Report Q M P S W) (t : Diagram Q M W) (f : Point Q M → W) :
    (save r a t).run f = (t.run f).record r a := by
  induction t with
  | leaf => rfl
  | ask _ _ ih => simpa only [save, Preload.Tree.run] using ih _

def prompt (i : Option (Point Q M)) (next : Option W → Diagram Q M W) :=
  match i with
  | none => next none
  | some j => Preload.Tree.ask j fun v ↦ next (some v)

theorem prompt_run (i : Option (Point Q M)) (next : Option W → Diagram Q M W)
    (f : Point Q M → W) :
    (prompt i next).run f = (next (i.map f)).run f := by
  cases i <;> rfl

def denied (s : Public Q M P W) : Report Q M P S W :=
  ⟨s,.denied,0,∅,false⟩

def loc (s : Public Q M P W) (q : Fin Q) (r : Request (Fin M)) :=
  demand s q r (some false)

variable (e : Setup Q M P S W)

def diagram (s : Public Q M P W) :
    Strategy (Fin M) (Reply M P S W) → Diagram Q M W
  | .stop bit => .leaf ⟨s.idx.state.hist.dag,[],bit,false⟩
  | .ask req tail =>
    let follow := fun a : Report Q M P S W ↦ save req a (diagram a.state (tail a.reply))
    if h : s.idx.state.log.length < Q then
      let j : Fin Q := ⟨_,h⟩
      prompt (loc s j req) fun v ↦ follow (respond e s j req v)
    else follow (denied s)

theorem diagram_run (s : Public Q M P W) (q : Fin Q)
    (time : s.idx.state.log.length = q.val)
    (r : Request (Fin M)) (tail : Reply M P S W → Strategy (Fin M) (Reply M P S W))
    (f : Point Q M → W) :
    (diagram e s (.ask r tail)).run f =
      let a := respond e s q r ((loc s q r).map f)
      ((diagram e a.state (tail a.reply)).run f).record r a := by
  have le : s.idx.state.log.length < Q := time.trans_lt q.isLt
  have eq : (⟨_,le⟩ : Fin Q) = q := Fin.ext time
  rw [diagram]
  simp only [dite_eq_left le,eq,prompt_run,save_run]

end BeeKEMVariants.Dynamic.Play
