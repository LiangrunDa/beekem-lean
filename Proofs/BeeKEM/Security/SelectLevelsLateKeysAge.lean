module

public import Proofs.BeeKEM.Security.SelectLevelsFirstKeyAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LateKeys

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

def issue : Query U → Option Nat
  | .update _ e | .add _ _ e => some e
  | _ => none

variable (D : Data U Ω P n) (f : Transform Ω n) (k : Nat)
  (ω : Coins Ω (Bits n)) (w : Nat → Bool)

theorem recent (st : Backend U Ω P) (r : Request U) (b : Bool) {e : Nat} (pos : 0 < e) :
    let a := (D.derived f).game.call k ω st r (resulting r b)
    issue (r.record a) = some e → st.1.1.rank ≤ e := by
  dsimp only [resulting]
  rw [(D.derived_step f k ω st r b).2.1]
  cases r with
  | add u x =>
    intro eq
    obtain rfl := Option.some.inj eq
    rcases st with ⟨⟨⟨seed, _ | g⟩, seen⟩, idx⟩
    · exact (Nat.not_lt_zero 0 pos).elim
    · let ans := (D.transition k ⟨seed,some g⟩ (.add u x)).answer
      change 0 < ans.op at pos
      change g.rank ≤ ans.op
      unfold ans at pos ⊢
      erw [Data.transition,Data.issue] at pos ⊢
      split at pos
      · rename_i yes
        rw [dite_eq_left yes]
      · exact (Nat.not_lt_zero 0 pos).elim
  | update u =>
    intro eq
    obtain rfl := Option.some.inj eq
    rcases st with ⟨⟨⟨seed, _ | g⟩, seen⟩, idx⟩
    · exact (Nat.not_lt_zero 0 pos).elim
    · let ans := (D.transition k ⟨seed,some g⟩ (.update u)).answer
      change 0 < ans.op at pos
      change g.rank ≤ ans.op
      unfold ans at pos ⊢
      erw [Data.transition,Data.issue] at pos ⊢
      split at pos
      · rename_i yes
        rw [dite_eq_left yes]
      · exact (Nat.not_lt_zero 0 pos).elim
  | _ => exact fun h ↦ nomatch h

theorem future (st : Backend U Ω P) (j : Nat) (a : Strategy U (Response U P n))
    {e : Nat} (pos : 0 < e) (l : Query U) (eq : issue l = some e)
    (mem : l ∈ ((D.derived f).game.execute k ω w j st a).log) : st.1.1.rank ≤ e := by
  induction a generalizing j st with
  | stop => contradiction
  | ask r next ih =>
    let y := (D.derived f).game.call k ω st r (resulting r (w j))
    rcases List.mem_cons.mp mem with rfl | tail
    · exact recent D f k ω st r (w j) pos eq
    have move : D.Progress st.1.1 y.state.1.1 := by
      dsimp only [y,resulting]
      rw [(D.derived_step f k ω st r (w j)).1]
      exact D.call_progress k ω st r _
    exact move.grows.trans (ih y.reply y.state (j+r.cost) tail)

def Stable (s : View) (back : List (Query U)) :=
  ∀ e ∈ s, ∀ l ∈ back, issue l ≠ some e

theorem stable (st : Backend U Ω P) (j : Nat) (a : Strategy U (Response U P n)) (x : U) :
    Stable (st.1.1.inbox x) ((D.derived f).game.execute k ω w j st a).log := by
  intro e he l hl eq
  have age := D.present st.1.1 _ ((Archive.inbox D st.1.1 x).1 he)
  exact age.2.not_ge (future D f k ω w st j a age.1 l eq hl)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LateKeys
