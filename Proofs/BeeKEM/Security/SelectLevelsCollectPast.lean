module

public import Proofs.BeeKEM.Security.SelectLevelsCollectMore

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

variable {D : Data U Ω P n} {r : Request U} {x : U} {s t : Live.State U Ω P}
  {e : Entry U P} {i l : Nat}

theorem immediate (post : Commit D s (.update x) t i l e) :
    e.id ∈ (D.sample t).seen ∧ t.inbox x = (D.sample t).net.dag.atEvent e.id := by
  obtain ⟨g,a,legal,_,_,_,eq,rfl,rfl,rfl,rfl⟩ := post
  cases a with
  | update y τ =>
    obtain rfl := Request.update.inj eq
    refine ⟨Finset.mem_insert_self _ _,?_⟩
    change g.advance (.update x τ) x = (g.network (.update x τ)).dag.atEvent g.rank
    simp only [DAG.atEvent,g.past_new,Group.advance,Action.author,ite_true]
  | _ => contradiction

variable (D : Data U Ω P n) (f : Transform Ω n) (k : Nat)
  (ω : Coins Ω (Bits n)) (w : Nat → Bool)

theorem progress (st : Backend U Ω P) (r : Request U) (b : Bool) :
    let ans := (D.derived f).game.call k ω st r (resulting r b)
    D.Progress st.1.1 ans.state.1.1 := by
  dsimp only [resulting]
  rw [(D.derived_step f k ω st r b).1]
  exact D.call_progress k ω st r _

theorem preserved (st : Backend U Ω P) (j : Nat) (a : Strategy U (Response U P n))
    (mem : i ∈ (D.sample st.1.1).seen) :
    ((D.derived f).game.execute k ω w j st a).dag.atEvent i =
      (D.sample st.1.1).net.dag.atEvent i := by
  induction a generalizing st j with
  | stop => rfl
  | ask r next ih =>
    let ans := (D.derived f).game.call k ω st r (resulting r (w j))
    have ext := (progress D f k ω st r (w j)).extendsSample
    have later := ih ans.reply ans.state (j+r.cost) (ext.retained _ mem).1
    exact later.trans (congrArg (insert i) (ext.past _ mem))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Collect
