module

public import Proofs.BeeKEM.Security.SelectLevelsCollectReply

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Collect

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

structure Context (D : Data U Ω P n) (seed : Ω) (s : Live.State U Ω P)
    (v : Observe.State U) : Prop where
  fits : Observe.Fits D seed s v v.log
  prior : Prior v.log s.rank

variable {D : Data U Ω P n} {ω : Coins Ω (Bits n)} {v : Observe.State U}
    {st : Backend U Ω P} {x : U} {p : P.PK} {r : Request U} {y : Response U P n} {c : Nat}

theorem Context.step (ctx : Context D ω.1 st.1.1 v)
    (f : Transform Ω n) (k : Nat) (r : Request U) (b : Bool) :
    let ans := (D.derived f).game.call k ω st r (resulting r b)
    Context D ω.1 ans.state.1.1 (Observe.step v r).value := by
  have fit := ctx.fits.step (st := st) (ω := ω) f k r b
  exact ⟨⟨fit.sourced,fit.original,fit.shadow,rfl⟩,ctx.prior.step (st := st) (ω := ω) ctx.fits f k r b⟩

theorem Context.extra (ctx : Context D ω.1 st.1.1 v) (f : Transform Ω n) (k : Nat) (x : U) :
    Context D ω.1 st.1.1 (Observe.step v (.compromise x)).value :=
  ctx.step (ω := ω) (st := st) f k (.compromise x) true

omit [DecidableEq U] in
theorem trigger (ask : probe c r y = some (x,p)) :
    r = .update x ∧ ∃ j e, y = .inl (.published j e) ∧ c < e.id ∧
      ∃ u, e.msg.fresh = some (u,p) := by
  cases r with
  | update a =>
    rcases y with z|_
    · cases z with
      | published j e =>
        simp only [probe] at ask
        split at ask
        · rename_i lt
          obtain ⟨⟨u,t⟩,eq,h⟩ := Option.map_eq_some_iff.mp ask
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
          exact ⟨rfl,j,e,rfl,lt,u,eq⟩
        · contradiction
      | _ => contradiction
    · contradiction
  | _ => contradiction

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Collect
