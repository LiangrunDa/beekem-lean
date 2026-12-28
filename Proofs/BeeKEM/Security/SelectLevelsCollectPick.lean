module

public import Proofs.BeeKEM.Security.SelectLevelsCollectContext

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

variable {D : Data U Ω P n} {ω : Coins Ω (Bits n)} {v : Observe.State U}
    {s t : Live.State U Ω P} {x : U} {p : P.PK} {r : Request U}
    {qs : List (Query U)} {c j' i : Nat} {e : Entry U P}

theorem kept (fill : P.SK) (z : Snapshot U P)
    (enough : 1 ≤ LateKeys.rotations v.log z.seen x c) :
    (Redact.cover fill (Narrow.width c 1 v x z) z.held).head? = z.held.head? := by
  have yes : min 1 z.held.length ≤ LateKeys.rotations v.log z.seen x c :=
    (min_le_left _ _).trans enough
  rw [Narrow.width,ite_eq_left yes]
  simpa only [List.head?_take,one_ne_zero,ite_false] using
    congrArg List.head? (Narrow.kept fill 1 z.held)

theorem picked (post : Commit D s (.update x) t i j' e) (src : D.Sourced t)
    (old : Prior qs s.rank) (log : v.log = qs ++ [.update x i]) (pos : 0 < k)
    (late : c < e.id) (key : e.msg.fresh = some (x,p)) (fill : P.SK) (l : List P.PK) :
    let y : Response U P n := .inl (.snapshot (D.snapshot t k x))
    let sk := (D.keys t.seed).sk
    learn (book sk l) (Narrow.deliver fill c 1 v (.compromise x) y) = book sk (p :: l) := by
  obtain ⟨age,id,_⟩ := post.serial
  have mem : e.id ∈ t.inbox x := by
    rw [(immediate post).2]
    exact Finset.mem_insert_self _ _
  have enough : 1 ≤ LateKeys.rotations v.log (D.snapshot t k x).seen x c := by
    rw [log,id]
    rw [← age] at old
    exact old.count late mem
  dsimp only [Narrow.deliver,learn]
  rw [kept fill _ enough,head post src pos key]
  rfl

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Collect
