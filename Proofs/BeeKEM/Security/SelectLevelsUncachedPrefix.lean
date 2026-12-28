module

public import Proofs.BeeKEM.Security.SelectLevelsUncachedRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Uncached

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

variable (fill : P.SK) (c : Nat) (D : Data U Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool)

theorem prefix_eq (j : Nat) (st : Backend U Ω P) (b d : Nat) (le : d ≤ b+1)
    (l history : List P.PK) (a : Strategy U (Response U P n)) :
    let G := (D.derived f).game
    (history ++ stream c l (frames G k ω w j st (adapt fill c k b l history a))).eraseDups.take d =
      (history ++ stream c l (frames G k ω w j st a)).eraseDups.take d := by
  induction a generalizing st j l history with
  | stop => rfl
  | ask r next ih =>
    let y := (D.derived f).game.call k ω st r (resulting r (w j))
    let ks := history ++ missing l (FirstKey.offered r y.reply)
    simp only [adapt,frames,stream,← List.append_assoc]
    by_cases room : ks.toFinset.card ≤ b
    · rw [FirstKey.names_eq D f k ω st r (w j),reply fill D f k ω st r (w j) l history b room]
      exact ih y.reply (j+r.cost) y.state (Collect.advance c l r y.reply) ks
    have late : d ≤ ks.toFinset.card := by omega
    rw [FirstKey.cut d ks late,FirstKey.cut d ks late]

theorem agree (A : Veil.Player U P n) (b d : Nat) (le : d ≤ b+1) :
    (trace c D f k ω w (player fill c k b A)).eraseDups.take d =
      (trace c D f k ω w A).eraseDups.take d :=
  prefix_eq fill c D f k ω w 0 _ b d le [] [] _

theorem selected (A : Veil.Player U P n) (b : Nat) :
    FirstKey.known b (trace c D f k ω w (player fill c k b A)) =
      FirstKey.known b (trace c D f k ω w A) :=
  congrArg List.toFinset (agree fill c D f k ω w A b b (Nat.le_succ _))

theorem next_key (A : Veil.Player U P n) (b : Nat) :
    (trace c D f k ω w (player fill c k b A)).eraseDups[b]? =
      (trace c D f k ω w A).eraseDups[b]? := by
  have e := congrArg (fun l : List P.PK ↦ l[b]?)
    (agree fill c D f k ω w A b (b+1) le_rfl)
  simpa only [List.getElem?_take,Nat.lt_succ_self,ite_true] using e

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Uncached
