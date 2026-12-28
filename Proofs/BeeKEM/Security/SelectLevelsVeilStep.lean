module

public import Proofs.BeeKEM.Security.SelectLevelsVeilCache

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Veil

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

abbrev Plan (U : Type) := Nat → U → Tick Nat

def quiet (U : Type) : Plan U := fun _ _ ↦ ⟨0,1⟩

def send (p : Plan U) (d : Nat) : Request U → Request U
  | .compromise x => if (p d x).value = 0 then .create x [x] else .compromise x
  | r => r

def trim (p : Plan U) (d : Nat) : Request U → Response U P n → Response U P n
  | .compromise x, .inl (.snapshot s) =>
    .inl (.snapshot {s with held := s.held.take (p d x).value})
  | _, y => y

def answer (p : Plan U) (d : Nat) (g : Cache U P) :
    Request U → Response U P n → Response U P n
  | .compromise x, y =>
    if (p d x).value = 0 then .inl (.snapshot (blank g x))
    else trim p d (.compromise x) y
  | _, y => y

variable (D : Data U Ω P n) (f : Transform Ω n) (k : Nat) (ω : Coins Ω (Bits n))
    (st : Backend U Ω P) (r : Request U) (b : Bool) (p : Plan U) (d : Nat)

omit [DecidableEq U] in
theorem cost : (send p d r).cost = r.cost := by
  cases r with
  | compromise => rw [send]; split <;> rfl
  | _ => rfl

theorem same :
    let G := (D.derived f).game
    let a := G.call k ω st r (resulting r b)
    let t := send p d r
    let y := G.call k ω st t (resulting t b)
    y.state = a.state ∧ y.autoWin = a.autoWin ∧
      answer p d st.1.1.project r y.reply = trim p d r a.reply ∧
      (t.record y = r.record a ∨
        ∃ x s, t.record y = .create x 0 ∧ r.record a = .compromise x s) := by
  cases r with
  | compromise x =>
    dsimp only [send,answer]
    split
    · rename_i zero
      refine ⟨?_,?_,?_,.inr ⟨x,st.1.1.inbox x,?_,rfl⟩⟩
      · rcases st with ⟨⟨⟨_,_|_⟩,_⟩,_⟩ <;> rfl
      · rcases st with ⟨⟨⟨_,_|_⟩,_⟩,_⟩ <;> rfl
      · change Sum.inl (Reply.snapshot (blank st.1.1.project x)) =
          trim p d (.compromise x) (.inl (.snapshot (D.snapshot st.1.1 k x)))
        rw [blank_eq D st.1.1 k x,trim,zero,List.take_zero]
      · rcases st with ⟨⟨⟨_,_|_⟩,_⟩,_⟩ <;> rfl
    · exact ⟨rfl,rfl,rfl,.inl rfl⟩
  | _ => exact ⟨rfl,rfl,rfl,.inl rfl⟩

theorem keep (src : D.Sourced st.1.1) :
    let a := (D.derived f).game.call k ω st r (resulting r b)
    let t := send p d r
    let y := (D.derived f).game.call k ω st t (resulting t b)
    record st.1.1.project t y.reply = a.state.1.1.project := by
  dsimp only
  rw [call D f k ω st (send p d r) b src,(same D f k ω st r b p d).1]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Veil
