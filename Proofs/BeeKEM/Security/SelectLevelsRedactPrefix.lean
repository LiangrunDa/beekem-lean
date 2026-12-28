module

public import Proofs.BeeKEM.Security.SelectLevelsRedactAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Redact

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

open Veil (row)

variable (fill : P.SK) (D : Data U Ω P n) (f : Transform Ω n) (k : Nat) (ω : Coins Ω (Bits n))
    (w : Nat → Bool) (d i : Nat)

theorem early (st : Backend U Ω P) (j t : Nat) (lt : t < d) (r : Request U) :
    let a := (D.derived f).game.call k ω st r (resulting r (w j))
    deliver fill (row U k d i) t r a.reply = a.reply :=
  reply fill D f k ω st r (w j) fun _ ↦ by simp [row,lt]

theorem prefix_frames (j t : Nat) (st : Backend U Ω P) (a : Strategy U (Response U P n)) :
    (frames (D.derived f).game k ω w j st (adapt fill (row U k d i) t a)).take (d+1-t) =
      (frames (D.derived f).game k ω w j st a).take (d+1-t) := by
  induction a generalizing j t st with
  | stop => rfl
  | ask r next ih =>
    by_cases lt : t < d
    · rw [adapt,frames,frames,show d+1-t = (d+1-(t+1))+1 by omega]
      dsimp only [List.take_succ_cons]
      rw [early fill D f k ω w d i st j t lt r,ih]
    by_cases eq : t = d
    · rw [eq,show d+1-d = 1 by omega,adapt,frames,frames]
      rfl
    rw [show d+1-t = 0 by omega,List.take_zero,List.take_zero]

theorem prefix_journal (A : Veil.Player U P n) :
    (journal (D.derived f).game k ω w (player fill (row U k d i) A)).take (d+1) =
      (journal (D.derived f).game k ω w A).take (d+1) :=
  prefix_frames fill D f k ω w d i 0 0 _ _

def Present (i : Nat) (r : Request U) (y : Response U P n) :=
  ∃ x s, r = .compromise x ∧ y = .inl (.snapshot s) ∧
    ∃ h : i < s.held.length, s.held[i].2 ≠ fill

omit [DecidableEq U] in
theorem absent {r : Request U} {y : Response U P n} (no : ¬ Present fill i r y) :
    deliver fill (row U k d (i+1)) d r y = deliver fill (row U k d i) d r y := by
  cases r with
  | compromise x =>
    rcases y with y|y
    · cases y with
      | snapshot s =>
        simp only [deliver,row,lt_self_iff_false,↓reduceIte]
        by_cases lt : i < s.held.length
        · have same : s.held[i].2 = fill :=
            Classical.byContradiction fun ne ↦ no ⟨x,s,rfl,rfl,lt,ne⟩
          obtain ⟨u,v,_,left,right⟩ := single fill i s.held lt
          rw [left,right,show (s.held[i].1,fill) = s.held[i] from
            Prod.ext rfl same.symm]
        · have le := le_of_not_gt lt
          rw [finished _ _ _ le,finished _ _ _ (Nat.le.step le)]
      | _ => rfl
    · rfl
  | _ => rfl

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Redact
