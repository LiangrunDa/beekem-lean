module

public import Proofs.BeeKEMVariants.D1.Simulation.SideGame
public import Proofs.BeeKEMVariants.D1.Simulation.SideCap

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

variable {X Ω : Type} (S : Setup P bits) (W : Wire P) (f : Feed) (z : ℕ)
    (seed : Word) (G : Game (Fin (m z+1)) Ω X (Raw P bits m z))
    (k : ℕ) (ω : Ω) (w : ℕ → Bool)

def peak (i : ℕ) (x : X) (memo : Word) :
    Strategy (Fin (m z+1)) (Raw P bits m z × Word) → ℕ
  | .stop _ => 0
  | .ask r next =>
    let a := G.call k ω x r (if r.cost = 0 then none else some (w i))
    let d := f.tick (memo,requestCode r,D1Port.replyCode S W z a.reply)
    max (extent d) (peak (i+r.cost) a.state d.1 (next (a.reply,d.2)))

def usage (a : Game.Player (Fin (m z+1)) (Raw P bits m z × Word)) :=
  let b := G.init k ω
  let d := f.start (z,seed)
  max (extent d) (peak S W f z G k ω w 0 b.1 d.1 (a (b.2,d.2)))

theorem cap_execute (c d i : ℕ) (x : X) (memo : Word)
    (a : Strategy (Fin (m z+1)) (Raw P bits m z × Word))
    (h : peak S W f z G k ω w i x memo a ≤ place c d z) :
    (extend S W (cap c d f) z seed G).execute k ω w i (x,pair (encUnary z) memo) a =
      (extend S W f z seed G).execute k ω w i (x,memo) a := by
  induction a generalizing i x memo with
  | stop b => rfl
  | ask r next ih =>
    rw [peak] at h
    obtain ⟨small,rest⟩ := max_le_iff.mp h
    rw [Game.execute,Game.execute]
    simp only [extend,attach_record,cap,Inspect.qTag,left_pair,right_pair,TreeStack.size_unary,
      store_eq c d small]
    exact congrArg (fun t : Transcript (Fin (m z+1)) ↦
      t.record r (G.call k ω x r (if r.cost = 0 then none else some (w i))))
      (ih _ (i+r.cost) _ _ rest)

theorem cap_run (c d : ℕ) (a : Game.Player (Fin (m z+1)) (Raw P bits m z × Word))
    (h : usage S W f z seed G k ω w a ≤ place c d z) :
    (extend S W (cap c d f) z seed G).run a k w ω =
      (extend S W f z seed G).run a k w ω := by
  obtain ⟨small,rest⟩ := max_le_iff.mp h
  have init_eq : (extend S W (cap c d f) z seed G).init k ω =
      (((G.init k ω).1,pair (encUnary z) (f.start (z,seed)).1),
        (G.init k ω).2,(f.start (z,seed)).2) := by
    simp only [extend,cap,store_eq c d small]
  rw [Game.run,Game.run,init_eq]
  exact cap_execute S W f z seed G k ω w c d 0 _ _ _ rest

end BeeKEMVariants.Dynamic.Side
