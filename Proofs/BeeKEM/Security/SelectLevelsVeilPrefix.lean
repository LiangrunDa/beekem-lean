module

public import Proofs.BeeKEM.Security.SelectLevelsVeilRow

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Veil

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

variable (D : Data U Ω P n) (f : Transform Ω n) (k : Nat) (ω : Coins Ω (Bits n))
    (w : Nat → Bool) (d i : Nat)

theorem early (st : Backend U Ω P) (j t : Nat) (lt : t < d) (r : Request U) :
    let a := (D.derived f).game.call k ω st r (resulting r (w j))
    trim (row U k d i) t r a.reply = a.reply :=
  reply D f k ω st r (w j) fun _ ↦ by simp [row,lt]

theorem prefix_frames (j t : Nat) (st : Backend U Ω P) (a : Strategy U (Response U P n)) :
    (frames (D.derived f).game k ω w j st (cap (row U k d i) t a)).take (d+1-t) =
      (frames (D.derived f).game k ω w j st a).take (d+1-t) := by
  induction a generalizing j t st with
  | stop => rfl
  | ask r next ih =>
    by_cases lt : t < d
    · rw [cap,frames,frames,show d+1-t = (d+1-(t+1))+1 by omega]
      dsimp only [List.take_succ_cons]
      rw [early D f k ω w d i st j t lt r,ih]
    by_cases eq : t = d
    · rw [eq,show d+1-d = 1 by omega,cap,frames,frames]
      rfl
    rw [show d+1-t = 0 by omega,List.take_zero,List.take_zero]

theorem prefix_journal (A : Player U P n) :
    (journal (D.derived f).game k ω w (limit (row U k d i) A)).take (d+1) =
      (journal (D.derived f).game k ω w A).take (d+1) :=
  prefix_frames D f k ω w d i 0 0 _ _

def Present (i : Nat) (r : Request U) (y : Response U P n) :=
  ∃ x s, r = .compromise x ∧ y = .inl (.snapshot s) ∧ i < s.held.length

omit [DecidableEq U] in
theorem extend {r : Request U} {y : Response U P n} (yes : Present i r y) :
    ∃ s z, trim (row U k d i) d r y = .inl (.snapshot s) ∧
      trim (row U k d (i+1)) d r y =
        .inl (.snapshot {s with held := s.held ++ [z]}) := by
  obtain ⟨x,s,rfl,rfl,lt⟩ := yes
  refine ⟨{s with held := s.held.take i},s.held[i],?_⟩
  simp only [trim,row,lt_self_iff_false,↓reduceIte,List.take_succ_eq_append_getElem lt,and_self]

omit [DecidableEq U] in
theorem absent {r : Request U} {y : Response U P n} (no : ¬ Present i r y) :
    trim (row U k d (i+1)) d r y = trim (row U k d i) d r y := by
  cases r with
  | compromise x =>
    rcases y with y|y
    · cases y with
      | snapshot s =>
        have le : s.held.length ≤ i := le_of_not_gt fun lt ↦ no ⟨x,s,rfl,rfl,lt⟩
        simp [trim,row,List.take_of_length_le le,List.take_of_length_le (Nat.le.step le)]
      | _ => rfl
    · rfl
  | _ => rfl

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Veil
