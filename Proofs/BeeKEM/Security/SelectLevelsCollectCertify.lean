module

public import Proofs.BeeKEM.Security.SelectLevelsCollectPick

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
    {st : Backend U Ω P} {x : U} {p : P.PK} {c : Nat}

theorem certify (ctx : Context D ω.1 st.1.1 v) (pos : 0 < k)
    (f : Transform Ω n) (r : Request U) (b : Bool) (fill : P.SK) (l : List P.PK) :
    let ans := (D.derived f).game.call k ω st r (resulting r b)
    let s := ans.state.1.1
    let z := (Observe.step v r).value
    let y : Response U P n := .inl (.snapshot (D.snapshot s k x))
    let sk := (D.keys s.seed).sk
    probe c r ans.reply = some (x,p) →
      r.record ans = .update x ans.op ∧ c < ans.op ∧ ans.op ∈ (D.sample s).seen ∧
      s.inbox x = (D.sample s).net.dag.atEvent ans.op ∧
      learn (book sk l) (Narrow.deliver fill c 1 z (.compromise x) y) = book sk (p :: l) := by
  dsimp only
  intro ask
  obtain ⟨rfl,j,e,got,late,u,key⟩ := trigger ask
  have post := commit_call (D := D) (st := st) (f := f) (ω := ω) (k := k) (.update x) b got
  obtain ⟨t,h,_⟩ := fresh post
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans key))
  have id := post.serial.2.1
  have view := immediate post
  have more := ctx.fits.step (ω := ω) (st := st) f k (.update x) b
  refine ⟨rfl,id.symm ▸ late,?_,?_,picked post more.sourced ctx.prior more.log pos late h fill l⟩
  · rw [id]
    exact view.1
  · rw [id]
    exact view.2

theorem read (D : Data U Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (st : Backend U Ω P) (x : U) (b : Bool) :
    let ans := (D.derived f).game.call k ω st (.compromise x) (resulting (.compromise x) b)
    ans.state = st ∧ ans.reply = .inl (.snapshot (D.snapshot st.1.1 k x)) ∧
      ans.seen = st.1.1.inbox x :=
  ⟨rfl,rfl,rfl⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Collect
