module

public import Proofs.BeeKEM.Security.SelectLevelsFirstKeyRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.FirstKey

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

def stream (l : List (Frame U Ω P n)) := l.flatMap fun v ↦ offered v.request v.answer.reply

theorem cut {X : Type} [DecidableEq X] (b : Nat) (l : List X)
    (le : b ≤ l.toFinset.card) (xs : List X) :
    (l ++ xs).eraseDups.take b = l.eraseDups.take b := by
  rw [List.eraseDups_append,List.take_append_of_le_length]
  rwa [card_order]

variable (fill : P.SK) (D : Data U Ω P n) (f : Transform Ω n) (k : Nat)
  (ω : Coins Ω (Bits n)) (w : Nat → Bool)

theorem prefix_eq (j : Nat) (st : Backend U Ω P) (b c : Nat) (le : c ≤ b+1)
    (history : List P.PK) (a : Strategy U (Response U P n)) :
    let G := (D.derived f).game
    (history ++ stream (frames G k ω w j st (adapt fill k b history a))).eraseDups.take c =
      (history ++ stream (frames G k ω w j st a)).eraseDups.take c := by
  induction a generalizing st j history with
  | stop => rfl
  | ask r next ih =>
    let y := (D.derived f).game.call k ω st r (resulting r (w j))
    let ks := history ++ offered r y.reply
    simp only [adapt,frames,stream,List.flatMap_cons,← List.append_assoc]
    by_cases room : ks.toFinset.card ≤ b
    · rw [names_eq D f k ω st r (w j),reply fill D f k ω st r (w j) history b room]
      exact ih y.reply (j+r.cost) y.state ks
    have late : c ≤ ks.toFinset.card := by omega
    rw [cut c ks late,cut c ks late]

def trace (A : Veil.Player U P n) := stream (journal (D.derived f).game k ω w A)

theorem agree (A : Veil.Player U P n) (b c : Nat) (le : c ≤ b+1) :
    (trace D f k ω w (player fill k b A)).eraseDups.take c =
      (trace D f k ω w A).eraseDups.take c :=
  prefix_eq fill D f k ω w 0 _ b c le [] _

theorem selected (A : Veil.Player U P n) (b : Nat) :
    known b (trace D f k ω w (player fill k b A)) = known b (trace D f k ω w A) :=
  congrArg List.toFinset (agree fill D f k ω w A b b (Nat.le_succ _))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.FirstKey
