module

public import Proofs.BeeKEM.Security.SelectLevelsVetoSecure

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Veto

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Y W : Type} {d j k u v : Nat}

variable (C : Actor U Y σ) (p : Check U Y σ)
    {Ω : Type} (G : Game U Ω W Y) (k : Nat) (ω : Ω) (w : Nat → Bool)

def refused : Nat → Nat → W → σ → Bool
  | 0, _, _, _ => false
  | d+1, j, st, s =>
    match (C.move s).value with
    | .inl _ => false
    | .inr r =>
      let a := G.call k ω st r (resulting r (w j))
      !(p s r a.reply).value || refused d (j+r.cost) a.state (C.resume s a.reply).value

def declined (q : Nat) :=
  refused C p G k ω w q 0 (G.init k ω).1 (C.boot (G.init k ω).2).value

theorem actual (j d : Nat) (s : σ) (st : W) :
    let t := G.execute k ω w j st (C.compile d s)
    G.execute k ω w j st ((machine C p false).compile d (true,s)) =
      {t with guess := t.guess && refused C p G k ω w d j st s} := by
  induction d generalizing j s st with
  | zero =>
    simp only [Actor.compile,running _ _ false _ true rfl,refused]
    cases (C.move s).value <;> simp [verdict,Actor.final,Game.execute]
  | succ d ih =>
    cases go : (C.move s).value with
    | inl b =>
      simp [Actor.compile,running _ _ false _ true rfl,go,verdict,Game.execute,refused]
    | inr r =>
      dsimp only
      rw [ask _ _ false _ _ go,Actor.compile,go,refused,go]
      dsimp only [Game.execute,resulting]
      cases (p s r (G.call k ω st r (if r.cost = 0 then none else some (w j))).reply).value with
      | false => simp [step,unchanged,Transcript.record]
      | true => simp [step,ih,Transcript.record]

theorem accept :
    Game.Accept k true (G.run ((machine C p false).player q) k w ω) ↔
      Game.Accept k true (G.run (C.player q) k w ω) ∧ declined C p G k ω w q = true := by
  have eq := actual C p G k ω w 0 q (C.boot (G.init k ω).2).value (G.init k ω).1
  change G.run ((machine C p false).player q) k w ω =
    {G.run (C.player q) k w ω with guess := ((G.run (C.player q) k w ω).guess &&
      declined C p G k ω w q)} at eq
  simp only [eq,Game.Accept,Bool.and_eq_true,and_assoc]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Veto
