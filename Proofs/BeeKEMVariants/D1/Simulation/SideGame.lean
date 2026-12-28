module

public import Proofs.BeeKEMVariants.D1.Simulation.SideBase

@[expose] public section

namespace BeeKEMVariants.Dynamic.Side

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security IdealSecret ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Wide.Select.Meter (Actor)
open PPT PPT.Frontier PPT.Frontier.Fields
open scoped ENNReal

variable {P : ℕ → Suite} {bits m q r s : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {A : ℕ → Type}

variable {X Ω T : Type} (S : Setup P bits) (W : Wire P) (f : Feed) (z : ℕ)
    (seed : Word) (G : Game (Fin (m z+1)) Ω X (Raw P bits m z))
    (v : Actor (Fin (m z+1)) (Raw P bits m z × Word) T)

def attach (a : Answer X (Raw P bits m z)) (d : Word × Word) :
    Answer (X × Word) (Raw P bits m z × Word) :=
  ⟨(a.state,d.1),(a.reply,d.2),a.op,a.seen,a.autoWin⟩

def extend : Game (Fin (m z+1)) Ω (X × Word) (Raw P bits m z × Word) where
  init k ω :=
    let g := G.init k ω
    let d := f.start (z,seed)
    ((g.1,d.1),(g.2,d.2))
  graph h := G.graph h.1
  call k ω h req b :=
    let a := G.call k ω h.1 req b
    let d := f.tick (h.2,requestCode req,D1Port.replyCode S W z a.reply)
    attach z a d

theorem attach_record (a : Answer X (Raw P bits m z)) (d : Word × Word)
    (req : Request (Fin (m z+1))) (t : Transcript (Fin (m z+1))) :
    t.record req (attach z a d) = t.record req a := by
  cases req <;> rfl

theorem execute (k : ℕ) (ω : Ω) (w : ℕ → Bool) (i : ℕ) (x : X)
    (note : Word × Word) (h : T) (t : ℕ) :
    (extend S W f z seed G).execute k ω w i (x,note.1) (v.compile t h) =
      G.execute k ω w i x
        ((D1Port.asActor (client S W f z seed v)).compile t (note,h)) := by
  induction t generalizing i x note h with
  | zero => rfl
  | succ t ih =>
    rw [Actor.compile,Actor.compile]
    simp only [D1Port.asActor,client]
    cases (v.move h).value with
    | inl b => rfl
    | inr req =>
      let a := G.call k ω x req (if req.cost = 0 then none else some (w i))
      let d := f.tick (note.1,requestCode req,D1Port.replyCode S W z a.reply)
      rw [Game.execute,Game.execute]
      simp only [extend,attach_record,command]
      exact congrArg (fun t : Transcript (Fin (m z+1)) ↦ t.record req a)
        (ih (i+req.cost) a.state d (v.resume h (a.reply,d.2)).value)

theorem run (k : ℕ) (ω : Ω) (w : ℕ → Bool) (t : ℕ) (ready : (G.init k ω).2 = .ready) :
    (extend S W f z seed G).run (v.player t) k w ω =
      G.run (Play.player (client S W f z seed v) t) k w ω := by
  rw [Game.run,Game.run]
  simp only [extend,ready,Actor.player]
  exact execute S W f z seed G v k ω w 0 _ (f.start (z,seed)) _ _

end BeeKEMVariants.Dynamic.Side
