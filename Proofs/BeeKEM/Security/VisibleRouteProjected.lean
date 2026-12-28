module

public import Proofs.BeeKEM.Security.VisibleRouteNarrow

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Narrow

open Agreement IdealSecret SingleChallenge

variable {U : Type}

def maskLog (p : Veil.Plan U) (d : Nat) (l : List (Query U)) : List (Query U) :=
  match l with
  | [] => []
  | r :: l =>
    (match r with
      | .compromise x _ => if (p d x).value = 0 then .create x 0 else r
      | _ => r) :: maskLog p (d+1) l

variable {Ω : Type} [DecidableEq U] {P : Suite} {n v : Nat}
    (D : Data U Ω P n) (f : Transform Ω n) (ω : Coins Ω (Bits n))

private theorem record (p : Veil.Plan U) (d : Nat) (st : Backend U Ω P)
    (r : Request U) (b : Bool) (l : List (Query U)) :
    let G := (D.derived f).game
    let a := G.call v ω st r (resulting r b)
    let t := Veil.send p d r
    let y := G.call v ω st t (resulting t b)
    maskLog p d (r.record a :: l) = t.record y :: maskLog p (d+1) l := by
  cases r with
  | compromise x =>
    dsimp only [Veil.send,maskLog,Request.record]
    split
    · rcases st with ⟨⟨⟨_,_|_⟩,_⟩,_⟩ <;> rfl
    rfl
  | _ => rfl

variable (w : Nat → Bool) (p : Veil.Plan U)

private theorem execute (j d : Nat) (st : Backend U Ω P) (a : Strategy U (Response U P n))
    (src : D.Sourced st.1.1) :
    ((D.derived f).game.execute v ω w j st (Veil.route p d st.1.1.project a)).log =
      maskLog p d ((D.derived f).game.execute v ω w j st (Veil.cap p d a)).log := by
  induction a generalizing j d st with
  | stop => rfl
  | ask r next ih =>
    let G := (D.derived f).game
    let a := G.call v ω st r (resulting r (w j))
    let t := Veil.send p d r
    let y := G.call v ω st t (resulting t (w j))
    obtain ⟨state,_,eq,_⟩ := Veil.same D f v ω st r (w j) p d
    have sourced : D.Sourced a.state.1.1 := by
      dsimp only [a,G,resulting]
      rw [(D.derived_step f v ω st r (w j)).1]
      exact (D.call_progress v ω st r _).sourced src
    rw [Veil.route,Veil.cap,Game.execute,Game.execute]
    change t.record y :: (G.execute v ω w (j+t.cost) y.state
        (Veil.route p (d+1) (Veil.record st.1.1.project t y.reply)
          (next (Veil.answer p d st.1.1.project r y.reply)))).log =
      maskLog p d (r.record a :: (G.execute v ω w (j+r.cost) a.state
        (Veil.cap p (d+1) (next (Veil.trim p d r a.reply)))).log)
    rw [record (v := v) D f ω p d st r (w j)]
    apply congrArg (List.cons (t.record y))
    dsimp only [y,G,t]
    rw [state,eq,Veil.keep D f v ω st r (w j) p d src,Veil.cost]
    exact ih _ _ _ _ sourced

theorem mask_log (A : Veil.Player U P n) :
    ((D.derived f).game.run (Veil.run p A) v w ω).log =
      maskLog p 0 ((D.derived f).game.run (Veil.limit p A) v w ω).log :=
  execute D f ω w p 0 0 ((D.derived f).game.init v ω).1
    (A ((D.derived f).game.init v ω).2) (D.empty_sourced _)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Narrow
