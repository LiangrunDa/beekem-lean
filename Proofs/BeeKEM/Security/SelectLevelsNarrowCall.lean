module

public import Proofs.BeeKEM.Security.SelectLevelsNarrowLength

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Narrow

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

open ReplayCoupling (Agree)

def top (U : Type) (b : Nat) : Veil.Plan U := fun _ _ ↦ ⟨b,1⟩

variable (D : Data U Ω P n) (f : Transform Ω n)
  (ω : Coins Ω (Bits n)) {b : Nat}

theorem call (le : b ≤ k) (st : Backend U Ω P) (r : Request U) (c : Bool) (d : Nat) :
    let G := (D.derived f).game
    let left := G.call b ω st r (resulting r c)
    let right := G.call k ω st r (resulting r c)
    left.state = right.state ∧ r.record left = r.record right ∧
      left.reply = Veil.trim (top U b) d r right.reply := by
  cases r with
  | compromise x =>
    refine ⟨rfl,rfl,?_⟩
    change Sum.inl (Reply.snapshot (D.snapshot st.1.1 b x)) =
      Veil.trim (top U b) d (.compromise x) (.inl (.snapshot (D.snapshot st.1.1 k x)))
    rw [snapshot D _ _ le]
    rfl
  | deliver u j x =>
    rcases st with ⟨⟨⟨seed,_|g⟩,seen⟩,t⟩
    · exact ⟨rfl,rfl,rfl⟩
    dsimp only [resulting,Source.game,Source.offer,Source.prepare,Data.derived,Controller.ordinary,
      Data.controller,Data.transition]
    unfold Data.deliver
    split
    · exact ⟨rfl,rfl,rfl⟩
    split <;> exact ⟨rfl,rfl,rfl⟩
  | create _ xs => rcases st with ⟨⟨⟨_,_|_⟩,_⟩,_⟩ <;> cases xs <;> exact ⟨rfl,rfl,rfl⟩
  | add | remove | update => rcases st with ⟨⟨⟨_,_|_⟩,_⟩,_⟩ <;> exact ⟨rfl,rfl,rfl⟩
  | _ => exact ⟨rfl,rfl,rfl⟩

variable (w : Nat → Bool)

theorem execute (le : b ≤ k) (j d : Nat) (st : Backend U Ω P)
    (a : Strategy U (Response U P n)) :
    let G := (D.derived f).game
    Agree (G.execute b ω w j st a) (G.execute k ω w j st (Veil.cap (top U b) d a)) := by
  induction a generalizing j d st with
  | stop => exact ⟨rfl,rfl,rfl⟩
  | ask r next ih =>
    obtain ⟨state,record,reply⟩ := call D f ω le st r (w j) d
    dsimp only [resulting] at state record reply
    dsimp only [Game.execute,Veil.cap]
    refine Agree.record ?_ record
    rw [state,reply]
    exact ih _ _ _ _

theorem run (le : b ≤ k) (A : Veil.Player U P n) :
    let G := (D.derived f).game
    Agree (G.run A b w ω) (G.run (Veil.limit (top U b) A) k w ω) :=
  execute D f ω w le 0 0 ((D.derived f).game.init k ω).1 (A ((D.derived f).game.init k ω).2)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Narrow
