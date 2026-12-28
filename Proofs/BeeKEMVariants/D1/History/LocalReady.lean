module

public import Proofs.BeeKEMVariants.D1.History.LocalReadySchedule

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1LocalReady

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open BeeKEMVariants.Dynamic.TransportReview

variable {U : Type} [DecidableEq U] {o a b x y z : U} {g h f : History U} {s t : Ledger.State U}
    {i j k n m r w : ℕ} {K H F L : View} {R : Finset U} {e : Event U} {u : Fin w ↪ ℕ}

variable {p : Population U w r}
namespace Schedule
variable (d : Schedule p)
    (X Y : Fin r → Finset (Fin w)) (i : Fin r)

def endpoint : Endpoint U (X i) (Y i) := (d.row X Y i).trial.endpoint

theorem allowed_row : (d.endpoint X Y i).allowed ↔ X i ⊆ Y i :=
  (d.endpoint X Y i).iff_subset

theorem address (j : Fin w) : (d.addr j).1 = p.former j := by
  have actual := (Ledger.index_sound (d.indexed j)).2
  rw [(d.prepared.old j).event] at actual
  exact actual.symm

theorem independent (j k : Fin w) :
    d.old j ∉ (execute p d.initial).hist.dag.past (d.old k) := by
  have old := d.prepared.old
  exact fun past ↦ (old j).skip ((old k).past past)

theorem occurs :
    ∃ rest, d.requests X Y = d.offset X Y i ++
      .update (p.a i) :: .deliver (p.a i) (d.num i) (p.b i) :: rest := by
  refine ⟨tests p d.num ((List.finRange r).drop (i.val+1)),?_⟩
  rw [d.after,List.append_assoc]
  rfl

theorem rosters :
    let s := d.before X Y i
    let g := (sent s (p.a i)).hist
    let j := s.hist.rank
    let members := team p i
    Scene s.hist (s.hist.inbox (p.a i)) members ∧
    Scene s.hist (s.hist.inbox (p.b i)) members ∧
    Scene g (g.dag.atEvent j) members ∧
    Scene g (g.inbox (p.b i) ∪ g.dag.atEvent j) members := by
  have row := d.row X Y i
  have test := row.trial
  have base := row.chosen.scene
  have stock := row.chosen.pair.old
  let s := d.before X Y i
  let h := (sent s (p.a i)).hist
  have ext : s.hist.Extends h := Ledger.step_extends _ _
  have active := base.select stock (X i)
  have xmem := base.select stock (Y i)
  have add := active.updated test.before.left
  refine ⟨?_,?_,?_,?_⟩
  · rw [test.before.left]; exact active
  · rw [test.before.right]; exact xmem
  · rw [DAG.atEvent,test.past,test.history]; exact add
  have pair := base.select stock (X i ∪ Y i)
  have sub : h.dag.past s.hist.rank ⊆ d.common i ∪ (X i ∪ Y i).map d.old := by
    rw [test.past]
    exact Finset.union_subset_union (Finset.Subset.refl _) (Finset.map_subset_map.mpr
      Finset.subset_union_left)
  have raised := (pair.later ext).rotate (Ledger.index_sound test.index).1
    (fun mem ↦ s.hist.fresh (pair.sub mem)) sub test.event
  rw [test.box,DAG.atEvent,test.past,Finset.union_insert]
  have same : d.common i ∪ (Y i).map d.old ∪ (d.common i ∪ (X i).map d.old) =
      d.common i ∪ (X i ∪ Y i).map d.old := by
    ext j
    simp only [Finset.map_union,Finset.mem_union]
    tauto
  rw [same]
  exact raised

theorem criterion :
    let s := d.before X Y i
    let t := sent s (p.a i)
    let g := t.hist
    let j := s.hist.rank
    Ledger.plan s (.update (p.a i)) = .publish (.update (p.a i)) ∧
    t.index (p.a i) (d.num i) = some j ∧
    g.dag.past j = d.common i ∪ (X i).map d.old ∧
    g.inbox (p.b i) = d.common i ∪ (Y i).map d.old ∧
    Policy.paid g.dag g.event (g.inbox (p.b i)) (p.b i) j = true ∧
    (Policy.ready g.dag g.event g.seen g.inbox j (p.b i) = true ↔ X i ⊆ Y i) ∧
    (Ledger.delivery t (p.a i) (d.num i) (p.b i) = some j ↔ X i ⊆ Y i) ∧
    Ledger.plan t (.deliver (p.a i) (d.num i) (p.b i)) =
      if X i ⊆ Y i then .receive (p.b i) j else .deny := by
  have row := d.row X Y i
  have test := row.trial
  exact ⟨test.issued,test.index,test.past,test.box,test.paid row.chosen.second,
    test.ready,test.accepted,test.decision⟩

theorem inbox_after :
    let s := d.before X Y i
    let h := (finish s (p.a i) (p.b i) (d.num i)).hist
    h.inbox (p.b i) =
      if X i ⊆ Y i then insert s.hist.rank (d.common i ∪ (Y i).map d.old)
      else d.common i ∪ (Y i).map d.old := by
  have test := (d.row X Y i).trial
  dsimp only
  rw [test.result]
  split
  · rename_i sub
    rw [receive_full (Ledger.index_sound test.index).1, test.box]
    rw [test.past,test.box]
    exact Finset.union_subset_union (Finset.Subset.refl _) (Finset.map_subset_map.mpr sub)
  exact test.box

end Schedule

theorem family (w r : ℕ) :
    ∃ d : Schedule (people w r), ∀ X Y : Fin r → Finset (Fin w),
      (∀ i, (d.endpoint X Y i).allowed ↔ X i ⊆ Y i) ∧
      (Accepted (Ledger.init (people w r).root) (d.requests X Y) ↔ ∀ i, X i ⊆ Y i) ∧
      (execute (people w r) (d.requests X Y)).hist.seen.card = 1+4*w+7*r ∧
      ∀ qs, List.IsPrefix qs (d.requests X Y) → Small (execute (people w r) qs).hist := by
  obtain ⟨d⟩ := schedule (people w r)
  exact ⟨d,fun X Y ↦ ⟨d.allowed_row X Y,d.allowed_iff X Y,d.count_seen X Y,
    fun _ pre ↦ d.prefix_small X Y pre⟩⟩

theorem fixed_common (valid : Ledger.Valid s) (left : s.hist.inbox a = K)
    (right : s.hist.inbox b = K) (ne : a ≠ b)
    (ha : In s.hist K a) (hb : In s.hist K b)
    (ca : Threshold.removals s.hist.event K a = ∅)
    (cb : Threshold.removals s.hist.event K b = ∅)
    (stock : Stock s.hist K u) :
    ∃ addr, Indexed s u addr ∧ ∀ X Y : Finset (Fin w),
      let qs := choices addr a b X Y
      let t := Ledger.run s qs
      ReadOnly s qs ∧ Trial t K {a,b} u a b (s.count a+1) X Y ∧
      (Ready (sent t a).hist t.hist.rank b ↔ X ⊆ Y) ∧
      Ledger.plan (sent t a) (.deliver a (s.count a+1) b) =
        if X ⊆ Y then .receive b t.hist.rank else .deny := by
  have sub : K ⊆ s.hist.seen := left ▸ s.hist.sub a
  have closed : s.hist.dag.Closed K := left ▸ s.hist.localClosed a
  have owner : ∃ o, s.owner = some o := by
    cases eq : s.owner with
    | none =>
      obtain ⟨j,mem,_⟩ := after_drops (Roster.mem_members.mpr ha)
      exact (Finset.notMem_empty _ (valid.empty eq ▸ sub mem)).elim
    | some o => exact ⟨o,rfl⟩
  obtain ⟨o,own⟩ := owner
  obtain ⟨addr,idx⟩ := names own stock.known
  have clean {z : U} (none : Threshold.removals s.hist.event K z = ∅) : Clean s.hist K z := by
    intro i hi bad
    have hit : i ∈ Threshold.removals s.hist.event K z := Finset.mem_filter.mpr ⟨hi,bad⟩
    rw [none] at hit
    contradiction
  have base : LiveSet s.hist K {a,b} := by
    refine ⟨sub,closed,?_,?_⟩
    · simpa [Finset.forall_mem_insert] using And.intro ha hb
    simpa [Finset.forall_mem_insert] using
      And.intro (clean ca) (clean cb)
  refine ⟨addr,idx,?_⟩
  intro X Y
  obtain ⟨only,pre,_⟩ := choices_run idx base stock (by simp) (by simp) ne left right X Y
  have step := pre.trial ((Ledger.run_progress _ _).owner own)
    (congrArg (· + 1) (only.count own a))
  exact ⟨only,step,step.ready,step.decision⟩

end BeeKEMVariants.Dynamic.D1LocalReady
