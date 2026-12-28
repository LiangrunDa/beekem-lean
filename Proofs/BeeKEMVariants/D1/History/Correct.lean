module

public import Proofs.BeeKEMVariants.D1.History.CorrectDelivery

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

structure Correct (p : Frontier.Inputs S W m t r) (z k : ℕ)
    (d : Controller.Lane (Q*(M+1)) (P z).PK (P z).SK (Bits (bits z)))
    (w : Stage.Public Q M (P z).PK (Bits (bits z))) : Prop where
  state : ∀ s ⊆ w.idx.state.hist.seen, w.idx.state.hist.dag.Closed s → WellFormed w.idx s
  agree : Agreement (β := (P z).SK) w
  merge : ∀ s ⊆ w.idx.state.hist.seen, w.idx.state.hist.dag.Closed s →
    w.idx.state.hist.dag.Fork s → Merge w.idx.state.hist s
  event : ∀ i ∈ w.idx.state.hist.seen, EventLaw (Embedding.primitive S z) d w i
  process : ∀ i (mem : i ∈ w.idx.state.hist.seen), Process p z d w i mem
  updates : ∀ i (mem : i ∈ w.idx.state.hist.seen), (w.idx.state.hist.event i).row.isSome →
    ∀ x, (historical w.idx.state.hist i).Member x → Delivery p z d w i mem x
  wallet : ∀ x R j sk, (j,sk) ∈ hold d w x R → ∃ b, lookup w.idx.sent j = some b ∧
    (w.idx.state.hist.event j).row = some x ∧ sk = some (d (member M b)).1.pair.2
  windows : ∀ i ∈ w.idx.state.hist.seen, ∀ x l, (actual p z l d w i x).isSome = true ↔
    qualifies l w.idx.state.hist i x
  judge : Judge p z k d w

variable (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
  {X : Embedding.Draws S z (Q*(M+1))}

theorem correctness (ordinary : tr.π = Embedding.primitive S z) (honest : tr.lane = lane S z X)
    (n : ℕ) (le : n ≤ Q) :
    Correct p z tr.k tr.lane (tr.step n).value.app.data where
  state _ sub closed := wellFormed tr le sub closed
  agree := agreement _
  merge _ _ _ fork := merge fork
  event _ mem := by
    rw [← ordinary]
    exact event tr le mem
  process _ mem := process p tr ordinary honest le mem
  updates _ mem row _ active := updates p tr ordinary honest le mem row active
  wallet := hold_known tr le
  windows _ mem := actual_iff p tr le mem
  judge := Recover.judge p tr ordinary honest n le

namespace Correct

variable {p : Frontier.Inputs S W m t r} (ok : Correct p z k d w)

include ok

theorem globalState : WellFormed w.idx w.idx.state.hist.seen :=
  ok.state _ (Finset.Subset.refl _) w.idx.state.hist.closed

theorem localState (x : Fin M) : WellFormed w.idx (w.idx.state.hist.inbox x) :=
  ok.state _ (w.idx.state.hist.sub x) (w.idx.state.hist.localClosed x)

theorem recovery (mem : i ∈ w.idx.state.hist.seen) (row : (w.idx.state.hist.event i).row = some u)
    (recipient : (materialize w.idx.state.hist (w.idx.state.hist.dag.past i)).Member x ∨ x = u) :
    Delivery p z d w i mem x :=
  ok.updates i mem (Option.isSome_iff_exists.mpr ⟨u,row⟩) _
    (((ok.event i mem).recipients row).mpr recipient)

theorem judge_at (l : ℕ) : Judge p z l d w := by
  constructor
  · exact fun i mem x ↦ ok.windows i mem x l
  · intro i mem x bit cost eq
    obtain ⟨got,row,active,recent⟩ := (ok.windows i mem x l).mp (by rw [eq];rfl)
    obtain ⟨_,_,q,v,res⟩ := ok.updates i mem row x (member_iff.mpr active)
    have value := res.actual l
    rw [ite_eq_left ⟨got,recent⟩] at value
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (eq.symm.trans value))
    exact ⟨q,res.path.target,rfl,Nat.succ_pos _,res.path.cost⟩
  intro i mem u row pos age
  have author := (ok.event i mem).author
  have mine := w.idx.state.hist.mine i mem
  dsimp only at author
  rw [Variants.C1.Event.author_of_row row] at author mine
  exact (ok.windows i mem u l).mpr
    ⟨mine,Option.isSome_iff_exists.mpr ⟨u,row⟩,member_iff.mp author,age.symm ▸ pos⟩

theorem administrative (mem : i ∈ w.idx.state.hist.seen)
    (no : (w.idx.state.hist.event i).row = none) (x : Fin M) (l : ℕ) :
    secret d w (historical w.idx.state.hist i) = none ∧ actual p z l d w i x = none :=
  ⟨secret_none no,(ok.judge_at l).empty mem fun h ↦ by
    have hr := h.2.1
    rw [no] at hr
    contradiction⟩

theorem activation (mem : i ∈ w.idx.state.hist.seen)
    (row : (w.idx.state.hist.event i).row = some u) :
    let g := w.idx.state.hist
    ((materialize g (g.dag.past i)).Member u ↔ g.event i = .update u) ∧
    (¬ (materialize g (g.dag.past i)).Member u ↔ g.event i = .join u) := by
  obtain ⟨_,before,req,creator,_,_,_,_,permit,rows,ext,prior,_⟩ := (ok.event i mem).origin
  have cmd := (rows u).mp row
  subst req
  let g := w.idx.state.hist
  have old := (before.state.hist.publish_extends (g.event i)).trans ext
  dsimp only
  rw [member_iff,prior,old.active (before.state.hist.sub _)]
  cases eq : w.idx.state.hist.event i with
  | join y =>
    rw [eq] at row permit
    have same : y = u := Option.some.inj row
    subst y
    simp [Variants.C1.Event.author,(Policy.join_iff.mp permit).1]
  | update y =>
    rw [eq] at row permit
    have same : y = u := Option.some.inj row
    subst y
    simp [Variants.C1.Event.author,Policy.update_iff.mp permit]
  | _ => rw [eq] at row; contradiction

theorem output (mem : i ∈ w.idx.state.hist.seen) :
    ∃ q, lookup w.idx.sent i = some q ∧
      secret d w (historical w.idx.state.hist i) =
        if (w.idx.state.hist.event i).row.isSome then some (d (session M q)).1.word else none := by
  obtain ⟨q,_,_,_,hit,_⟩ := (ok.event i mem).origin
  refine ⟨q,hit,?_⟩
  cases row : (w.idx.state.hist.event i).row with
  | none => exact secret_none row
  | some u => exact secret_session (Option.isSome_iff_exists.mpr ⟨u,row⟩) hit

end Correct

end BeeKEMVariants.Dynamic.D1Correct
end
