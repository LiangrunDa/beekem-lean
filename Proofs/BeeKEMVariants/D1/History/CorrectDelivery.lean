module

public import Proofs.BeeKEMVariants.D1.History.CorrectWallet

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Correct

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Stage Birth Roster Recover

variable {Q M i j n z k : ℕ} {A α β γ : Type} {x u : Fin M} {q : Fin Q}
  {g h : Variants.C1.History (Fin M)} {s : View} {c : Stage.Index Q M}
  {a : Variants.C1.Event (Fin M)}
variable {P : ℕ → Suite} {bits : ℕ → ℕ} {W : Wire P} {S : Setup P bits}
  {m t r : ℕ → ℕ} (p : Frontier.Inputs S W m t r)
variable {w : Stage.Public Q M (P z).PK (Bits (bits z))}
    {d : Controller.Lane (Q*(M+1)) (P z).PK (P z).SK (Bits (bits z))}
    {b : Fin Q} {v : ℕ}

structure Result (p : Frontier.Inputs S W m t r) (z : ℕ)
    (d : Controller.Lane (Q*(M+1)) (P z).PK (P z).SK (Bits (bits z)))
    (w : Stage.Public Q M (P z).PK (Bits (bits z))) (i : ℕ)
    (mem : i ∈ w.idx.state.hist.seen) (x : Fin M) (j : ℕ) (b q : Fin Q) (v : ℕ) : Prop where
  key : (historical w.idx.state.hist i).key x = some j
  path : Route p z d w i j b q v
  secret : D1Correct.secret d w (historical w.idx.state.hist i) =
    some (d (session M q)).1.word
  full : recover p z d w i mem x .all =
    some (List.ofFn (d (session M q)).1.word,Nat.log 2 v + 1)
  window : ∀ k, recover p z d w i mem x (.last k) =
    if D1Recovery.age w.idx.state.hist i x < k then
      some (List.ofFn (d (session M q)).1.word,Nat.log 2 v + 1) else none
  retained :
    let g := w.idx.state.hist
    ∀ k a, Bound g.event (g.dag.atEvent i) x a →
      ((Variants.C1.issued g.event g.seen x).filter (a < ·)).card < k →
      recover p z d w i mem x (.last k) =
        some (List.ofFn (d (session M q)).1.word,Nat.log 2 v + 1)
  inbox : ∀ R, delivered p z d w i x R =
    if i ∈ w.idx.state.hist.inbox x then recover p z d w i mem x R else none
  actual : ∀ k, Recover.actual p z k d w i x =
    if i ∈ w.idx.state.hist.inbox x ∧ D1Recovery.age w.idx.state.hist i x < k then
      some (List.ofFn (d (session M q)).1.word,Nat.log 2 v + 1) else none

def Delivery (p : Frontier.Inputs S W m t r) (z : ℕ)
    (d : Controller.Lane (Q*(M+1)) (P z).PK (P z).SK (Bits (bits z)))
    (w : Stage.Public Q M (P z).PK (Bits (bits z))) (i : ℕ)
    (mem : i ∈ w.idx.state.hist.seen) (x : Fin M) : Prop :=
  ∃ j b q v, Result p z d w i mem x j b q v

theorem Route.result {p : Frontier.Inputs S W m t r} (ok : Route p z d w i j b q v)
    (mem : i ∈ w.idx.state.hist.seen) (row : (w.idx.state.hist.event i).row.isSome)
    (key : (historical w.idx.state.hist i).key x = some j) :
    Result p z d w i mem x j b q v := by
  have window (k : ℕ) : D1Correct.recover p z d w i mem x (.last k) =
      if D1Recovery.age w.idx.state.hist i x < k then
        some (List.ofFn (d (session M q)).1.word,Nat.log 2 v + 1) else none := by
    rw [ok.recover mem row key]
    simp only [last_keeps mem key]
  refine ⟨key,ok,secret_session row ok.target,?_,window,?_,delivered_eq p mem x,?_⟩
  · rw [ok.recover mem row key,ite_eq_left (full_keeps mem key)]
  · intro g k a bound recent
    have few : ((Variants.C1.issued g.event (g.inbox x) x).filter (a < ·)).card < k := by
      rw [Variants.C1.issued,mine_rows g.sub g.mine]
      exact recent
    rw [window,ite_eq_left (enough mem key bound few)]
  intro k
  rw [← delivered_last p,delivered_eq p mem,window]
  by_cases got : i ∈ w.idx.state.hist.inbox x <;> simp [got]

variable (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
  {X : Embedding.Draws S z (Q*(M+1))}

theorem updates (ordinary : tr.π = Embedding.primitive S z) (honest : tr.lane = lane S z X)
    (le : n ≤ Q) (mem : i ∈ (tr.base n).state.hist.seen)
    (row : ((tr.base n).state.hist.event i).row.isSome)
    (active : (historical (tr.base n).state.hist i).Member x) :
    Delivery p z tr.lane (tr.step n).value.app.data i mem x := by
  obtain ⟨j,key⟩ := active
  obtain ⟨b,q,v,path⟩ := route p tr ordinary honest le mem row key
  exact ⟨j,b,q,v,path.result mem row key⟩

theorem EventLaw.recipients {π : Controller.Primitive (P z).PK (P z).SK (Bits (bits z))}
    (law : EventLaw π d w i) (row : (w.idx.state.hist.event i).row = some u) :
    (historical w.idx.state.hist i).Member x ↔
      (materialize w.idx.state.hist (w.idx.state.hist.dag.past i)).Member x ∨ x = u := by
  have auth := law.author
  dsimp only at auth
  rw [Variants.C1.Event.author_of_row row] at auth
  by_cases same : x = u
  · simp [same,auth]
  have nojoin : w.idx.state.hist.event i ≠ .join x := by
    intro he
    rw [he] at row
    exact same (Option.some.inj row)
  have nodel : ¬ ∃ y, w.idx.state.hist.event i = .remove y x := by
    rintro ⟨y,he⟩
    rw [he] at row
    contradiction
  rw [law.membership x]
  simp [nojoin,nodel,same]

theorem actual_iff (le : n ≤ Q) (mem : i ∈ (tr.base n).state.hist.seen)
    (x : Fin M) (k : ℕ) :
    (actual p z k tr.lane (tr.step n).value.app.data i x).isSome = true ↔
      qualifies k (tr.base n).state.hist i x := by
  let w := (tr.step n).value.app.data
  let sk : ℕ → Word := fun j ↦
    ((lookup w.idx.sent j).map (fun b ↦ (tr.lane (member M b)).1.pair.2)).map
      (message S z) |>.getD []
  have keys : encodeHeld (message S z) (savedKeys k tr.lane w x) =
      D1Recovery.store w.idx.state.hist x k sk := by
    rw [D1Recovery.store_eq]
    simp only [savedKeys,encodeHeld,List.map_map,Function.comp_def,sk]
  change (actual p z k tr.lane w i x).isSome = _ ↔ _
  dsimp only [actual]
  rw [resume_eq]
  dsimp only
  rw [keys]
  exact D1Recovery.read_iff (.refl _) mem ((tr.sound n le).cat _ mem) (index_trace tr le mem)
    _ _ _ _ _ _

end BeeKEMVariants.Dynamic.D1Correct
end
