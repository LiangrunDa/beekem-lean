module

public import Proofs.BeeKEM.Security.CostRepeatWalk
public import Proofs.BeeKEM.Security.RepeatedReduction

@[expose] public section

namespace Proofs.BeeKEM.Security.Cost.Repeat

open Live IdealSecret
open _root_.Proofs.BeeKEM.Security.Live.Repeated

variable {U : Type} {P : Suite} {n q : Nat}

theorem render_value [DecidableEq U] (s : Render U P n q) (k : Nat)
    (A : Game.Player U (Exposed.AnswerTo U P n)) (u : U) (z pad : Bits n) (lt : s.index < q) :
    (dispatch s.machine A k s.index u s.coins s.other z).value =
      match (if ((s.machine.tree A k).locate s.index s.other
          (Position.extend s.coins pad)).map Public.Root.author = some u
        then s.resume k A pad else none) with
      | none => false
      | some next => verdict k (next z) := by
  rw [dispatch_value _ _ _ _ _ _ _ _ pad lt, Path.Scope.render_value s k A pad z]
  split <;> rfl

variable (e : P.SK ↪ Bits n) (fill : P.SK) (A : Game.Player Bool (Pair.Response P n))
    (k : Nat) (i : Slot q) (u : Bool)

def viewer : Path.Viewer (Repeated.replay e u i fill A k).delivery where
  run x _ _ vs z :=
    let s := Repeated.render e u i x.1 vs x.2
    let out := dispatch s.machine A k i.val u x.2 s.other z
    ⟨out.value, out.steps + 3⟩
  correct x pk root vs z := by
    have eq := render_value (Repeated.render e u i x.1 vs x.2) k A u z (e fill) (Nat.lt_succ_self _)
    simp only [Batch.Path.Replay.delivery, Repeated.replay, Repeated.render] at eq ⊢
    rw [eq]
    split <;> rename_i h <;> erw [h]

def viewBound (q : Nat) := dispatchBound (q + 1) + 3

theorem viewer_bound (queries : Game.QueryBound A (q + 1)) :
    Path.Bounded (viewer e fill A k i u) (viewBound q) :=
  fun _ _ _ _ _ ↦ Nat.add_le_add_right (dispatch_steps _ queries _ _ _ _ _ _) 3

theorem width_le (j : Fin 2) : width i j ≤ q + 1 := by
  unfold width
  split
  · exact i.isLt
  · omega

theorem view_poly {q : Nat → Nat} (hq : PolyBound q) :
    PolyBound (fun z ↦ viewBound (q z)) :=
  (dispatch_poly (hq.add (PolyBound.const 1))).add (PolyBound.const 3)

end Proofs.BeeKEM.Security.Cost.Repeat
