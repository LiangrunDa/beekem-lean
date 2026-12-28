module

public import Proofs.BeeKEM.Security.SelectLevelsReceiptSame

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Receipt

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

open Instant (Exact Strict PrivateTips)
open Collect (Bag)

open Instant (pending)

variable (p : Instant.Rule U) (D : Data U Ω P n) (f : Transform Ω n)
    (ω : Coins Ω (Bits n)) (st : Backend U Ω P) (r : Request U) (b : Bool)

theorem provided (src : D.Sourced st.1.1) (x : U) :
    let a := (D.derived f).game.call 1 ω st r (resulting r b)
    pending p r a.reply = some x →
      payment p (D.keys st.1.1.seed).sk r a.reply = (D.snapshot a.state.1.1 1 x).held := by
  dsimp only
  intro due
  obtain ⟨⟨y,pk⟩,got,rfl⟩ := Option.map_eq_some_iff.mp due
  obtain ⟨rfl,j,e,ans,_,u,key⟩ := Collect.trigger (Reserve.plain p got)
  have post := commit_call (D := D) (f := f) (ω := ω) (st := st) (k := 1) (.update y) b ans
  obtain ⟨_,fresh,_⟩ := Collect.fresh post
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (key.symm.trans fresh))
  have move := Collect.progress D f 1 ω st (.update u) b
  have eq := Collect.head post (move.sourced src) Nat.zero_lt_one key
  rw [move.seed] at eq
  conv =>
    rhs
    rw [← List.take_of_length_le (D.snapshot_bound _ 1 _),List.take_one,eq]
  rw [payment,got]
  rfl

omit [DecidableEq U] in
theorem withheld {r : Request U} {y : Response U P n} (sk : P.PK → P.SK)
    (none : pending p r y = Option.none) : payment p sk r y = [] := by
  unfold pending at none
  rw [payment,Option.map_eq_none_iff.mp none]
  rfl

theorem passed (src : D.Sourced st.1.1) (x : U) :
    let a := (D.derived f).game.call 1 ω st r (resulting r b)
    pending p r a.reply = some x →
      payment p (D.keys st.1.1.seed).sk r a.reply =
        Collect.learn [] (.inl (.snapshot (D.snapshot a.state.1.1 1 x)) : Response U P n) := by
  dsimp only
  intro due
  rw [provided p D f ω st r b src x due]
  simp only [Collect.learn,List.append_nil,← List.take_one,List.take_of_length_le (D.snapshot_bound _ 1 _)]

theorem idle (x : U) :
    let s := clean (.compromise x)
    ((D.derived f).game.call 1 ω st s (resulting s b)).state = st :=
  (Veil.same D f 1 ω st (.compromise x) b (Veil.quiet U) 0).1

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Receipt
