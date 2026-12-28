module

public import Proofs.BeeKEM.Security.LiveAgreementStep
public import Proofs.BeeKEM.Security.RawIdentity

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

open IdealSecret SingleChallenge

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n k i : Nat}
    {x : U} {g : Group U P} {y : Sample U P}

variable (D : Data U Ω P n) (f : Transform Ω n)
    (G : Machine U Ω P n) (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)

def Follows (y : Sample U P) (j : Nat) (st : Backend U Ω P) : Strategy U (Response U P n) → Prop
  | .stop _ => AtState D k st.1.1 y
  | .ask r next =>
    let ans := G.call k ω st r (resulting r (w j))
    Step D f k ω st (w j) r y ans ∧
      Follows y (j+r.cost) ans.state (next ans.reply)

theorem path (ok : Checks y) (j : Nat) (st : Backend U Ω P) (a : Strategy U (Response U P n))
    (last : Extends (D.sample ((D.derived f).game.finish k ω w j st a).1.1) y) :
    Extends (D.sample st.1.1) y ∧ Follows D f (D.derived f).game k ω w y j st a := by
  induction a generalizing j st with
  | stop => exact ⟨last,state D k _ last ok⟩
  | ask r next ih =>
    let ans := (D.derived f).game.call k ω st r (resulting r (w j))
    have tail := ih ans.reply (j+r.cost) ans.state last
    have first := step D f k ω st (w j) r ok tail.1
    exact ⟨first.start.retained,first,tail.2⟩

variable (A : Game.Player U (Response U P n))

structure Sound : Prop where
  initial : G.init k ω = (((⟨ω.1,none⟩,∅),0),.inl (.ready (D.initial ω.1)))
  final : (D.sample (G.finalState A k w ω).1.1).Correct
  clean : (G.run A k w ω).autoWin = false
  all : let init := G.init k ω
        let y := D.sample (G.finalState A k w ω).1.1
        Follows D f G k ω w y 0 init.1 (A init.2)

theorem derived (ok : ∀ e ∈ (D.derivedFinal f A k w ω).calls, e.ok) :
    Sound D f (D.derived f).game k ω w A := by
  have valid := D.derived_correct f k ω w A ok
  exact ⟨rfl,valid.1,valid.2,
    (path D f k ω w (Checks.of_calls ok) 0 ((D.derived f).game.init k ω).1
      (A ((D.derived f).game.init k ω).2) (Extends.refl _)).2⟩

theorem original (ok : ∀ e ∈ (D.controller.final A k w ω).calls, e.ok) :
    Sound D Data.unchanged D.controller.source.game k ω w A := by
  rw [← D.original]
  apply derived
  rw [Data.derivedFinal,D.original]
  exact ok

theorem locate (bad : ¬ Sound D f (D.derived f).game k ω w A) :
    let y := D.derivedFinal f A k w ω
    ∃ j < y.calls.length, y.ErrorAt j := by
  intro z
  by_contra absent
  apply bad
  apply derived
  intro e he
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp he
  by_contra no
  exact absent ⟨j,hj,e,(List.getElem?_eq_getElem hj).trans (congrArg some eq),no⟩

end Proofs.BeeKEM.Security.Live.Agreement
