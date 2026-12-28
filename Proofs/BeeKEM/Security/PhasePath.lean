module

public import Proofs.BeeKEM.Security.PhaseStep

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {U Ω : Type} {P : Suite} {n k lo hi : Nat}

variable [DecidableEq U] (I : Public.Inputs U P) (out : Public.Root U P → Bits n)
  (t : Nat → Bits n) (w : Nat → Bool) (k : Nat)

def trace (j : Nat) (s : Public.State U P) : Play U P n → Transcript U
  | .stop b => ⟨Public.graph s,[],b,false⟩
  | .ask r next =>
    let a := I.plain k s r
    (trace (j+r.cost) a.state (next (Public.responseAt out t w j r a))).record r a

theorem script (j : Nat) (s : Public.State U P)
    (save : Transcript U → Transcript U) (a : Play U P n) :
    ((I.script k s j save a).fill out).eval (Controller.schedule w t) =
      save (trace I out t w k j s a) := by
  induction a generalizing s j save with
  | stop => rfl
  | ask r next ih =>
    rw [Public.Inputs.script, trace]
    dsimp only
    rw [Public.reading_eval]
    exact ih _ _ _ _

theorem trace_eq (D : Data U Ω P n) (f : Transform Ω n) (A : Player U P n)
    (x : Ω) (t : Nat → Bits n) (w : Nat → Bool) (k : Nat) :
    trace (D.publicInputs x) (fun p ↦ f x p.op (D.rootOutput x p)) t w k 0
      (none,∅) (A (.inl (.ready (D.initial x)))) =
    Public.visible ((D.derived f).game.run A k w (x,t)) := by
  rw [D.derived_tree]
  exact (script _ _ t w k 0 (none,∅) id (A (.inl (.ready (D.initial x))))).symm

theorem advance_full (p : Fin lo → Bits n) (b : Bool) (r : Request U)
    (s : Public.State U P) (j c : Nat) (ord : lo ≤ hi) (pos : j < hi → c = j-lo) :
    let a := I.plain k s r
    let y := Public.responseAt out t (fun _ ↦ b) c (send lo hi j r) a
    advance s.1 r y = a.state.1 ∧ record s.1 r y = r.record a := by
  dsimp only
  rw [← advance_respond p j, ← record_respond p j, responds out p t b r _ j c ord pos]
  exact ⟨advance_eq _ _ _ _ _ _ _ _ _,record_group _ _ _ _ _ _ _ _ _⟩

end Proofs.BeeKEM.Security.Live.Phase
