module

public import Proofs.BeeKEMVariants.D1.Paths.AccessMaintained

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Access
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
variable {Q M n i j v z k : ℕ} {b q l : Fin Q} {x : Fin M} {A : Type}
  {P : ℕ → Suite} {bits : ℕ → ℕ} {W : Wire P} {S : Setup P bits}
  {m t r : ℕ → ℕ} {e : ℕ → Fin Q}
open D1Traverse

def freshCost {α γ : Type} (out : Run) (M : ℕ) (xs : Patch α γ) :=
  namedCost out + xs.length + stores M xs + 2

theorem fresh_bound {α γ : Type} {xs : Patch α γ} {v : ℕ} {w : Version Q M}
    {multi : Prop} {out : Run} (ok : Charge xs w v multi out) :
    let d := Nat.log 2 v
    freshCost out M xs = 17+6*d+2*w.dirty.card ∧
      (¬multi → freshCost out M xs ≤ 17+8*Nat.clog 2 w.n ∧
        freshCost out M xs ≤ 19+8*d) ∧
      (multi → freshCost out M xs = 17+6*d+2*(w.n-1)) := by
  have extra : freshCost out M xs = out.first M xs + 6 := by
    rw [freshCost,namedCost,Run.first,ok.path,(charged_bound ok.exactCount).1]
    omega
  dsimp only
  rw [extra]
  refine ⟨by rw [ok.first]; omega,?_,?_⟩
  · intro one
    have limits := ok.sequential one
    omega
  intro many
  rw [ok.fork many]
  omega

noncomputable section
variable (p : Frontier.Inputs S W m t r)
  (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
  {X : Embedding.Draws S z (Q*(M+1))}
  {h : D1Traverse.Arrays Q M (P z).PK (Bits (bits z))}
  {hdr : D1Reset.Header Q M}
variable {order : Fin Q → List ℕ} {u : Fin Q}

theorem accepted (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X)
    (hit : (tr.idx u).plan (tr.cmd u) = .receive x i)
    (row : ((tr.idx u).state.hist.event i).row.isSome)
    (active : Active (tr.idx u).state.hist.dag (tr.idx u).state.hist.event
      ((tr.idx u).state.hist.dag.atEvent i) x)
    (past : (tr.idx u).state.hist.dag.past i ⊆ (tr.idx u).state.hist.inbox x)
    (sched : Schedule tr x order (u.val+1)) :
    let n := u.val + 1
    let e := allocation tr x order n u.pos
    let g := (tr.base n).state.hist
    let label := Head.LocalName.address (tr.base n).state i
    order u = [i] ∧
    station tr e x order n = (station tr e x order u.val).applyOne x (item tr e n i) ∧
    ∃ q v, lookup tr.flags i = some q ∧ ∀ k,
      let res := openName p tr e x order n k label
      held tr e k n x = held tr e k u.val x ∧
      Outcome p tr e n i x k res ∧
      (D1Recovery.age g i x < k →
        ∃ y, res = some y ∧ y.word = List.ofFn (tr.lane (session M q)).1.word ∧
          Charge (Recover.messages tr u.val i) ((tr.base n).book i) v
            (D1Wire.forked tr q (g.event i)) y) ∧
      (k ≤ D1Recovery.age g i x → res = none) := by
  intro n e g label
  have arr := arrival tr hit
  have unique := distinct u.isLt sched u.pos
  have zero := allocation_zero tr x order (u.val+1) u.pos
  obtain ⟨cell,j,b,q,v,_,ok,all⟩ :=
    witnessed p tr ordinary honest hit row active past unique zero sched
  refine ⟨one_item tr hit past sched,applied tr hit past sched e,q,v,ok.registered.birth,?_⟩
  intro k
  have result := processed p tr ordinary honest u.isLt unique
    (D1Access.running u.isLt unique zero sched) arr.accepted k
  have eq := physical p tr u.isLt sched arr.accepted e k
  have proof := all k
  dsimp only
  rw [eq]
  refine ⟨receive_unchanged tr e _ hit,result,?_,proof.2.1⟩
  intro young
  obtain ⟨out,eq,word,count⟩ := proof.1 young
  have work := ok.charge count
  rw [arr.same] at work
  exact ⟨out,eq,word,work⟩

end
end BeeKEMVariants.Dynamic.D1Access
