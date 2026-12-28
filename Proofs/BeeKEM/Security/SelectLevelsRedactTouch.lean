module

public import Proofs.BeeKEM.Security.SelectLevelsRedactPrefix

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

def Seen (d i : Nat) (l : List (Frame U Ω P n)) :=
  ∃ v, l[d]? = some v ∧ Present fill i v.request v.answer.reply

omit [DecidableEq U] in
theorem after {t : Nat} (lt : d < t) (a : Strategy U (Response U P n)) :
    adapt fill (row U k d (i+1)) t a = adapt fill (row U k d i) t a := by
  apply adapt_eq
  intro z ge _
  have far := lt.trans_le ge
  simp [row,far.not_gt,far.ne']

theorem same_of_absent (j t : Nat) (st : Backend U Ω P) (a : Strategy U (Response U P n))
    (le : t ≤ d)
    (no : ¬ Seen fill (d-t) i (frames (D.derived f).game k ω w j st a)) :
    (D.derived f).game.execute k ω w j st (adapt fill (row U k d (i+1)) t a) =
      (D.derived f).game.execute k ω w j st (adapt fill (row U k d i) t a) := by
  induction a generalizing j st t with
  | stop => rfl
  | ask r next ih =>
    rw [adapt,adapt,Game.execute,Game.execute]
    dsimp only
    rw [frames] at no
    let ans := (D.derived f).game.call k ω st r (resulting r (w j))
    rcases le.eq_or_lt with rfl | lt
    · have missing : ¬ Present fill i r ans.reply := by
        intro yes
        exact no ⟨⟨st,r,w j,ans⟩,by rw [Nat.sub_self]; rfl,yes⟩
      rw [after fill _ _ _ (Nat.lt_succ_self _)]
      have eq := absent fill k t i missing
      dsimp only [ans,resulting] at eq
      rw [eq]
    · have skip : ¬ Seen fill (d-(t+1)) i (frames (D.derived f).game k ω w (j+r.cost)
          ans.state (next ans.reply)) := by
        rintro ⟨v,atv,yes⟩
        exact no ⟨v,by rw [show d-t = d-(t+1)+1 by omega,List.getElem?_cons_succ]; exact atv,yes⟩
      have left := early fill D f k ω w d (i+1) st j t lt r
      have right := early fill D f k ω w d i st j t lt r
      have eq := ih ans.reply (j+r.cost) (t+1) ans.state lt skip
      dsimp only [ans,resulting] at left right eq
      rw [left,right,eq]

theorem pivotal (A : Veil.Player U P n)
    (changed : (D.derived f).game.run (player fill (row U k d (i+1)) A) k w ω ≠
      (D.derived f).game.run (player fill (row U k d i) A) k w ω) :
    Seen fill d i (journal (D.derived f).game k ω w A) :=
  Classical.byContradiction fun no ↦ changed (same_of_absent fill D f k ω w d i 0 0 _ _ (Nat.zero_le _) no)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Redact
