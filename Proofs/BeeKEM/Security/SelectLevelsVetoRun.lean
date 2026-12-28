module

public import Proofs.BeeKEM.Security.SelectLevelsVetoMachine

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

def Split (full pass fail : Transcript U) :=
  (pass = full ∧ fail.guess = false) ∨ (fail = full ∧ pass.guess = false)

theorem Split.record {full pass fail : Transcript U} (ok : Split full pass fail)
    (r : Request U) (a : Answer W Y) :
    Split (full.record r a) (pass.record r a) (fail.record r a) := by
  rcases ok with ⟨rfl,h⟩|⟨rfl,h⟩
  · exact .inl ⟨rfl,h⟩
  · exact .inr ⟨rfl,h⟩

variable (C : Actor U Y σ) (p : Check U Y σ)
    {Ω : Type} (G : Game U Ω W Y) (k : Nat) (ω : Ω) (w : Nat → Bool)

theorem execute (j d : Nat) (s : σ) (st : W) :
    Split (G.execute k ω w j st (C.compile d s))
      (G.execute k ω w j st ((machine C p true).compile d (true,s)))
      (G.execute k ω w j st ((machine C p false).compile d (true,s))) := by
  induction d generalizing j s st with
  | zero =>
    refine .inl ⟨?_,?_⟩ <;>
      simp only [Actor.compile,running _ _ true _ true rfl,running _ _ false _ true rfl] <;>
      cases (C.move s).value <;> simp [Actor.final,verdict,Game.execute]
  | succ d ih =>
    cases go : (C.move s).value with
    | inl b =>
      refine .inl ⟨?_,?_⟩ <;>
        simp [Actor.compile,running _ _ true _ true rfl,running _ _ false _ true rfl,go,
          verdict,Game.execute]
    | inr r =>
      rw [ask _ _ true _ _ go,ask _ _ false _ _ go,Actor.compile,go]
      dsimp only [Game.execute]
      apply Split.record
      let a := G.call k ω st r (resulting r (w j))
      cases ok : (p s r a.reply).value with
      | false =>
        dsimp only [a,resulting] at ok
        rw [ok]
        simp only [step,Bool.not_false,Bool.true_and,Bool.false_and,ite_true,Bool.false_eq_true,
          ite_false,ended,unchanged]
        exact .inr ⟨rfl,rfl⟩
      | true =>
        dsimp only [a,resulting] at ok
        rw [ok]
        exact ih _ _ _

theorem run :
    Split (G.run (C.player q) k w ω)
      (G.run ((machine C p true).player q) k w ω)
      (G.run ((machine C p false).player q) k w ω) :=
  execute C p G k ω w 0 q (C.boot (G.init k ω).2).value (G.init k ω).1

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Veto
