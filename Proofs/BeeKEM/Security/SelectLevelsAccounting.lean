module

public import Proofs.BeeKEM.Security.SelectLevelsTwice

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Accounting

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {U Ω : Type} [DecidableEq U] (D : Data U Ω P n)
    (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)

def issued (s : Live.State U Ω P) : Nat := s.group.elim 0 Live.Group.rank

def readOnly : Query U → Bool
  | .challenge .. | .compromise .. | .reveal .. | .deliver .. => true
  | _ => false

theorem issued_le (s : Live.State U Ω P) : issued s ≤ s.rank := by
  rcases s with ⟨x,_|g⟩
  · exact Nat.zero_le _
  · exact le_rfl

theorem present (s : Live.State U Ω P) (i : Nat) (seen : i ∈ (D.sample s).seen) :
    i < issued s := by
  rcases s with ⟨x,_|g⟩
  · exact (Finset.notMem_empty _ seen).elim
  exact g.before seen

theorem transition (s : Live.State U Ω P) (r : Request U) :
    issued (D.transition k s r).answer.state ≤ issued s + 1 := by
  rcases s with ⟨x,_|g⟩
  · cases r with
    | create _ others => cases others <;> first | exact Nat.le_succ _ | exact le_rfl
    | _ => exact Nat.le_succ _
  exact (issued_le _).trans (D.transition k ⟨x,some g⟩ r).growth

theorem delivery (s : Live.State U Ω P) (u : U) (c : Nat) (x : U) :
    issued (D.transition k s (.deliver u c x)).answer.state = issued s := by
  rcases s with ⟨y,_|g⟩
  · rfl
  rw [Data.transition,Data.deliver]
  split
  · rfl
  split <;> rfl

local notation "G" => D.controller.source.game

theorem step (st : Controller.State U (Live.State U Ω P) × Nat) (r : Request U)
    (bit : Option Bool) :
    let a := (G).call k ω st r bit
    issued a.state.1.1 + (if readOnly (r.record a) then 1 else 0) ≤ issued st.1.1 + 1 := by
  dsimp only
  cases r with
  | challenge | reveal | compromise => rcases bit with _|(_|_) <;> exact le_rfl
  | deliver u c x =>
    have same := congrArg (· + 1) (delivery D k st.1.1 u c x)
    rcases bit with _|(_|_) <;> exact same.le
  | _ => rcases bit with _|(_|_) <;> exact transition D k st.1.1 _

theorem count (j : Nat) (st : Controller.State U (Live.State U Ω P) × Nat)
    {a : Strategy U (Controller.Reply n (Reply U P))} (bound : a.Within q) :
    issued ((G).finish k ω w j st a).1.1 + ((G).execute k ω w j st a).log.countP readOnly
      ≤ issued st.1.1 + q := by
  induction a generalizing j st q with
  | stop => exact Nat.le_add_right _ _
  | ask r next ih =>
    cases q with
    | zero => contradiction
    | succ q =>
      let bit := if r.cost = 0 then none else some (w j)
      let ans := (G).call k ω st r bit
      have one := step D k ω st r bit
      have tail := ih ans.reply (j + r.cost) ans.state (bound ans.reply)
      change issued ((G).finish k ω w (j+r.cost) ans.state (next ans.reply)).1.1 +
        (r.record ans :: ((G).execute k ω w (j+r.cost) ans.state (next ans.reply)).log).countP
          readOnly ≤ _
      rw [List.countP_cons]
      dsimp only [ans] at tail ⊢
      dsimp only at one
      omega

theorem total (A : Game.Player U (Controller.Reply n (Reply U P)))
    (bound : Game.QueryBound A q) {i : Nat} (seen : i ∈ (D.controller.final A k w ω).seen) :
    i + 1 + ((G).run A k w ω).log.countP readOnly ≤ q := by
  let start := (G).init k ω
  have high := count D k ω w 0 start.1 (bound start.2)
  have zero : issued start.1.1.1 = 0 := rfl
  rw [zero,zero_add] at high
  exact (Nat.add_le_add_right (present D _ i seen) _).trans high

theorem derived (A : Game.Player U (Controller.Reply n (Reply U P)))
    (f : Transform Ω n) (bound : Game.QueryBound A q) {i : Nat}
    (seen : i ∈ (D.derivedFinal f A k w ω).seen) :
    i + 1 + ((D.derived f).game.run A k w ω).log.countP readOnly ≤ q := by
  rw [Data.adapt_final] at seen
  rw [Data.adapt_run]
  exact total D k ω w _ (D.adapt_bound f k ω.1 w bound) seen

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Accounting
