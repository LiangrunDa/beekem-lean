module

public import Proofs.BeeKEMVariants.D1.History.CorrectOpen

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

def hold (d : Controller.Lane (Q*(M+1)) α β γ) (w : Stage.Public Q M α γ)
    (x : Fin M) (R : Retention) : Held β :=
  let g := w.idx.state.hist
  (R.keep (rows g.event (g.inbox x) x)).map fun j ↦
    (j,(lookup w.idx.sent j).map fun b ↦ (d (member M b)).1.pair.2)

theorem hold_last (d : Controller.Lane (Q*(M+1)) α β γ) (w : Stage.Public Q M α γ)
    (x : Fin M) (k : ℕ) :
    hold d w x (.last k) = savedKeys k d w x := rfl

theorem hold_stream (d : Controller.Lane (Q*(M+1)) α β γ) (w : Stage.Public Q M α γ)
    (x : Fin M) (R : Retention) :
    hold d w x R = R.accumulate (hold d w x .all).reverse := by
  rw [Retention.accumulate_eq,List.reverse_reverse]
  cases R with
  | all => rfl
  | last k => simp [hold,Retention.keep,Retention.trim,List.map_take]

theorem hold_limit (d : Controller.Lane (Q*(M+1)) α β γ) (w : Stage.Public Q M α γ)
    (x : Fin M) (k : ℕ) :
    (hold d w x (.last k)).length ≤ k := by
  rw [hold_stream]
  exact Retention.limited _ _

theorem hold_known (run : Trace Q M α β γ A) (le : n ≤ Q) (x : Fin M)
    (R : Retention) (j : ℕ) (item : Option β)
    (held : (j,item) ∈ hold run.lane (run.step n).value.app.data x R) :
    ∃ b, lookup (run.base n).sent j = some b ∧
      ((run.base n).state.hist.event j).row = some x ∧
      item = some (run.lane (member M b)).1.pair.2 := by
  obtain ⟨j',mem,e⟩ := List.mem_map.mp held
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  let g := (run.base n).state.hist
  have hit : j' ∈ rows g.event (g.inbox x) x := by
    cases R with
    | all => exact (Finset.mem_sort _).mp mem
    | last k => exact (Finset.mem_sort _).mp (List.mem_of_mem_take mem)
  obtain ⟨inbox,row⟩ := Finset.mem_filter.mp hit
  obtain ⟨b,_,_,now⟩ := (run.sound n le).old (g.sub x inbox)
  exact ⟨b,now,row,congrArg (Option.map _) now⟩

variable {P : ℕ → Suite} {bits : ℕ → ℕ} {W : Wire P} {S : Setup P bits}
  {m t r : ℕ → ℕ} (p : Frontier.Inputs S W m t r)
variable {w : Stage.Public Q M (P z).PK (Bits (bits z))}
    {d : Controller.Lane (Q*(M+1)) (P z).PK (P z).SK (Bits (bits z))}
    {b : Fin Q} {v : ℕ}

private theorem keys_lookup (j : ℕ) (xs : List ℕ) (f : ℕ → Word) :
    (xs.map (fun a ↦ (a,f a))).lookup j = if j ∈ xs then some (f j) else none := by
  induction xs with
  | nil => simp
  | cons a tail ih =>
    by_cases eq : j = a
    · subst a; simp
    simp [List.lookup_cons,beq_eq_false_iff_ne.mpr eq,eq,ih]

theorem hold_lookup (hit : lookup w.idx.sent j = some b) (x : Fin M) (R : Retention) :
    let g := w.idx.state.hist
    (encodeHeld (message S z) (hold d w x R)).lookup j =
      if j ∈ R.keep (rows g.event (g.inbox x) x)
        then some (message S z (d (member M b)).1.pair.2) else none := by
  simp only [hold,encodeHeld,List.map_map,Function.comp_def]
  rw [keys_lookup,hit]
  rfl

def recover (p : Frontier.Inputs S W m t r) (z : ℕ)
    (d : Controller.Lane (Q*(M+1)) (P z).PK (P z).SK (Bits (bits z)))
    (w : Stage.Public Q M (P z).PK (Bits (bits z))) (i : ℕ)
    (mem : i ∈ w.idx.state.hist.seen) (x : Fin M) (R : Retention) :=
  let held := hold d w x R
  resume p.program W z (message S z) (localPacket w i held) x (packet_coherent mem x held) i

def delivered (p : Frontier.Inputs S W m t r) (z : ℕ)
    (d : Controller.Lane (Q*(M+1)) (P z).PK (P z).SK (Bits (bits z)))
    (w : Stage.Public Q M (P z).PK (Bits (bits z))) (i : ℕ) (x : Fin M) (R : Retention) :=
  let held := hold d w x R
  resume p.program W z (message S z) (w.snapshot x held) x (snapshot_coherent w x held) i

theorem delivered_last (k : ℕ) :
    delivered p z d w i x (.last k) = actual p z k d w i x := rfl

theorem delivered_eq (mem : i ∈ w.idx.state.hist.seen) (x : Fin M) (R : Retention) :
    delivered p z d w i x R =
      if i ∈ w.idx.state.hist.inbox x then recover p z d w i mem x R else none := by
  dsimp only [delivered,recover]
  rw [resume_eq,packet_resume p mem]
  by_cases got : i ∈ w.idx.state.hist.inbox x
  · simp [D1Recovery.read,got,DAG.atEvent,Finset.inter_eq_right.mpr
      (w.idx.state.hist.localClosed x i got)]
  simp [D1Recovery.read,got]

theorem Route.recover {p : Frontier.Inputs S W m t r} (ok : Route p z d w i j b q v)
    (mem : i ∈ w.idx.state.hist.seen) (row : (w.idx.state.hist.event i).row.isSome)
    (key : (historical w.idx.state.hist i).key x = some j) (R : Retention) :
    let g := w.idx.state.hist
    D1Correct.recover p z d w i mem x R =
      if j ∈ R.keep (rows g.event (g.inbox x) x)
        then some (List.ofFn (d (session M q)).1.word,Nat.log 2 v + 1) else none := by
  have got : i ∈ w.idx.state.hist.dag.atEvent i := Finset.mem_insert_self ..
  have last := latest_at (w.idx.state.hist.dag.event_closed i) got key
  dsimp only [D1Correct.recover]
  rw [packet_resume p mem]
  by_cases hit : j ∈ R.keep (rows w.idx.state.hist.event (w.idx.state.hist.inbox x) x)
  · rw [ite_eq_left hit]
    exact ok.read (w.idx.state.hist.dag.event_closed i) got row key _
      ((hold_lookup (S := S) (d := d) ok.source x R).trans (ite_eq_left hit))
  have miss := hold_lookup (S := S) (d := d) ok.source x R
  dsimp only at miss ⊢
  rw [ite_eq_right hit] at miss
  rw [D1Recovery.read,ite_eq_left ⟨got,row⟩,last,ite_eq_right hit]
  simp [ok.pos,miss]

theorem full_keeps (mem : i ∈ g.seen) (key : (historical g i).key x = some j) :
    j ∈ Retention.all.keep (rows g.event (g.inbox x) x) := by
  rw [mine_rows g.sub g.mine,Retention.keep,Finset.mem_sort]
  obtain ⟨inside,row,_⟩ := address_row key
  exact Finset.mem_filter.mpr ⟨g.dag.event_subset g.closed mem inside,row⟩

theorem last_keeps (mem : i ∈ g.seen) (key : (historical g i).key x = some j) (k : ℕ) :
    j ∈ (Retention.last k).keep (rows g.event (g.inbox x) x) ↔ D1Recovery.age g i x < k := by
  have act := (address_iff.mp key).1
  have eq := Option.some.inj (key.symm.trans (address_source act))
  rw [eq]
  exact D1Recovery.retained (.refl _) mem act

theorem enough (mem : i ∈ g.seen) (key : (historical g i).key x = some j) {a : ℕ}
    (past : Bound g.event (g.dag.atEvent i) x a)
    (recent : ((issued g.event (g.inbox x) x).filter (a < ·)).card < k) :
    D1Recovery.age g i x < k :=
  (D1Recovery.bound (.refl _) mem (address_iff.mp key).1).mp (.inr ⟨a,past,recent⟩)

end BeeKEMVariants.Dynamic.D1Correct
end
