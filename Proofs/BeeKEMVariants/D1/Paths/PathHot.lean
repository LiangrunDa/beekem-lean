module

public import Proofs.BeeKEMVariants.D1.Paths.PathBatch
public import Proofs.BeeKEMVariants.D1.Paths.PathLocal

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Path
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Stage Roster

variable {Q M n j : ℕ} {q : Fin Q} {v w : Version Q M} {c : Change}
  {pos : ℕ → Option ℕ} {addr : Fin M → Option ℕ}
  {g : Variants.C1.History (Fin M)} {a : Variants.C1.Event (Fin M)}
  {creator : Fin M} {r : Request (Fin M)} {db : Book Q M}

structure Hot (Q M : ℕ) where
  change : Change
  size : ℕ
  plan : Plan (Symbol Q M)
  delta : Batch

def hot (q : Fin Q) (j n : ℕ) (root : Node (Symbol Q M))
    (addr : Fin M → Option ℕ) (pos : ℕ → Option ℕ) (a : Variants.C1.Event (Fin M)) : Hot Q M :=
  let c := choose addr pos a
  let z := withSlots q j n root c
  ⟨c,nextSize n c,z.1,updates n j c pos z.2⟩

def Hot.steps (z : Hot Q M) :=
  z.plan.steps + 1 + z.delta.length + z.plan.instructions.length

def Hot.writes (z : Hot Q M) := z.plan.permanent + z.delta.length

def Hot.records (z : Hot Q M) (n j : ℕ) :=
  z.plan.records + z.plan.instructions.length + (slots n z.change).length +
    (extra j z.change).length + z.delta.length + z.delta.length

structure Published (q : Fin Q) (n j : ℕ) (pos : ℕ → Option ℕ)
    (w : Version Q M) (z : Hot Q M) : Prop where
  legal : Legal n z.change
  size : z.size = w.n
  verified : Verified q n w z.plan
  distinct : (z.delta.map Prod.fst).Nodup
  small : z.delta.length ≤ 3
  changed : atKey pos z.delta = fun x ↦ advance n j z.change x (pos x)
  next : D1Recovery.Index (tag Q M) w.n w.nodes (atKey pos z.delta)

theorem hot_spec (q : Fin Q) (cat : Catalog g db) (permit : Permit g creator r a)
    (source : sourceVersion db g a.author = some v)
    (tab : ∀ x, addr x = address g (g.inbox a.author) x)
    (idx : D1Recovery.Index (tag Q M) v.n v.nodes pos) :
    let z := hot q g.rank v.n (v.nodes 1) addr pos a
    z.change = action g v a ∧ Published q v.n g.rank pos (publish db q g a) z := by
  have old := cat.get source
  have known := choose_eq old idx tab
  have legal : Legal v.n (choose addr pos a) := known.symm ▸ (edit_ok q permit old).2
  have fresh := rank_unused old idx
  have eq : edit q g.rank v (choose addr pos a) = publish db q g a := by
    rw [publish,source,known]
  refine ⟨known,legal,publish_size q source known,?_,?_,?_,?_,?_⟩
  · dsimp only [hot]
    rw [withSlots_fst]
    exact publish_spec q cat permit source known
  · dsimp only [hot]
    rw [withSlots_snd q _ old.wired legal,updates,List.map_map]
    change (List.map id _).Nodup
    rw [List.map_id]
    exact keys_distinct old legal (rank_fresh _ _)
  · dsimp only [hot]
    rw [withSlots_snd q _ old.wired legal,updates,List.length_map]
    exact keys_small _ _ _
  · dsimp only [hot]
    rw [withSlots_snd q _ old.wired legal,updates_eq idx fresh]
  dsimp only [hot]
  rw [withSlots_snd q _ old.wired legal,← eq]
  exact updates_index q legal idx fresh

theorem extra_small (j : ℕ) (c : Change) : (extra j c).length ≤ 1 := by
  cases c <;> simp [extra]

theorem Published.time {z : Hot Q M} (ok : Published q n j pos w z) :
    let h := Nat.clog 2 (n+1)
    z.steps ≤ 8+6*h ∧ z.writes ≤ 5+2*h ∧ z.records n j ≤ 12+8*h ∧
      z.plan.frames ≤ 3+4*h := by
  have b := ok.verified.bounds
  have steps := b.steps
  have records := b.records
  have perm := b.permanent
  have ins := ok.verified.schedule.2.trans_le
    (ok.verified.exactData.count.symm.trans_le b.forks)
  have small := ok.small
  have touched := (slots_ok ok.legal).2.1
  have additional := extra_small j z.change
  exact ⟨by unfold Hot.steps; omega,by unfold Hot.writes; omega,
    by unfold Hot.records; omega,b.frames⟩

theorem hot_time (q : Fin Q) (cat : Catalog g db) (permit : Permit g creator r a)
    (source : sourceVersion db g a.author = some v)
    (tab : ∀ x, addr x = address g (g.inbox a.author) x)
    (idx : D1Recovery.Index (tag Q M) v.n v.nodes pos) :
    let z := hot q g.rank v.n (v.nodes 1) addr pos a
    let w := publish db q g a
    let h := Nat.clog 2 (v.n+1)
    z.change = action g v a ∧ z.size = w.n ∧ z.plan.out.root = w.nodes 1 ∧
    z.plan.instructions.map Prod.fst = w.dirty.sort (· ≥ ·) ∧
    z.plan.instructions.length = w.dirty.card ∧
    D1Recovery.Index (tag Q M) w.n w.nodes (atKey pos z.delta) ∧
    (z.delta.map Prod.fst).Nodup ∧ z.delta.length ≤ 3 ∧
    z.plan.probes ≤ 2 ∧ z.plan.down ≤ 2*h ∧
    z.steps ≤ 8+6*h ∧ z.writes ≤ 5+2*h ∧ z.records v.n g.rank ≤ 12+8*h ∧
    z.plan.frames ≤ 3+4*h := by
  obtain ⟨known,ok⟩ := hot_spec q cat permit source tab idx
  have b := ok.verified.bounds
  exact ⟨known,ok.size,ok.verified.exactData.root,ok.verified.schedule.1,ok.verified.schedule.2,
    ok.next,ok.distinct,ok.small,b.starts,b.edges,ok.time⟩

end BeeKEMVariants.Dynamic.D1Path
