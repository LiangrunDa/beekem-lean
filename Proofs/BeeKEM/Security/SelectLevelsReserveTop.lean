module

public import Proofs.BeeKEM.Security.SelectLevelsReserveEvent

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Reserve

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}
variable {α : Type} [Policy U α]

open Collect (learn Context)

variable (fill : P.SK) (d : α)

omit [DecidableEq U] in
theorem top_keys (t : P.PK → P.SK) (j : Nat) (r : Request U) (y : Response U P n) :
    FirstKey.answer t r (Redact.deliver fill (Narrow.top U 1) j r y) =
      FirstKey.answer t r y := by
  cases r with
  | compromise x =>
    rcases y with y|_
    · cases y with
      | snapshot z =>
        have h := congrArg (List.map (fun p ↦ (p,t p))) (Redact.keys fill 1 z.held)
        rw [List.map_map,List.map_map] at h
        exact congrArg (fun l ↦ Sum.inl (Reply.snapshot {z with held := l})) h
      | _ => rfl
    · rfl
  | _ => rfl

omit [DecidableEq U] in
theorem top_probe (j : Nat) (r : Request U) (y : Response U P n) :
    probe d r (Redact.deliver fill (Narrow.top U 1) j r y) = probe d r y := by
  cases r <;> rfl

variable {D : Data U Ω P n} {ω : Coins Ω (Bits n)} {v : Observe.State U}
    {st : Backend U Ω P} {x : U} {p : P.PK}

theorem delivered {s t : Live.State U Ω P} {qs : List (Query U)}
    {i j : Nat} {e : Entry U P} (post : Commit D s (.update x) t i j e)
    (old : Collect.Prior qs s.rank) (log : v.log = qs ++ [.update x i]) (pos : 0 < e.id)
    (u : Nat) :
    let y : Response U P n := .inl (.snapshot (D.snapshot t k x))
    Redact.deliver fill (Narrow.top U 1) u (.compromise x) y =
      Narrow.deliver fill 0 1 v (.compromise x) y := by
  obtain ⟨age,id,_⟩ := post.serial
  have mem : e.id ∈ t.inbox x := by
    rw [(Collect.immediate post).2]
    exact Finset.mem_insert_self _ _
  have enough : 1 ≤ LateKeys.rotations v.log (D.snapshot t k x).seen x 0 := by
    rw [log,id]
    rw [← age] at old
    exact old.count pos mem
  have yes := (min_le_left 1 (D.snapshot t k x).held.length).trans enough
  dsimp only [Redact.deliver,Narrow.deliver,Narrow.top,Narrow.width]
  rw [ite_eq_left yes]

theorem immediate_reply (ctx : Context D ω.1 st.1.1 v)
    (f : Transform Ω n) (r : Request U) (b : Bool) (u : Nat) :
    let a := (D.derived f).game.call k ω st r (resulting r b)
    let z := (Observe.step v r).value
    let y : Response U P n := .inl (.snapshot (D.snapshot a.state.1.1 k x))
    probe d r a.reply = some (x,p) →
      Redact.deliver fill (Narrow.top U 1) u (.compromise x) y =
        Narrow.deliver fill 0 1 z (.compromise x) y := by
  dsimp only
  intro ask
  obtain ⟨rfl,j,e,got,late,_⟩ := Collect.trigger (plain d ask)
  have post := commit_call (D := D) (st := st) (f := f) (ω := ω) (k := k) (.update x) b got
  have more := ctx.fits.step (ω := ω) (st := st) f k (.update x) b
  exact delivered fill post ctx.prior more.log late u

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Reserve
