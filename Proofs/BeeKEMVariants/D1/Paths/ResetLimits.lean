module

public import Proofs.BeeKEMVariants.D1.Paths.ResetDevice

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Reset
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Stage Roster D1Path

variable {K : Type} {M Q n i : ℕ} {q : Fin Q} {g : Variants.C1.History (Fin M)}
  {s : View} {key : ℕ → K} {x creator : Fin M} {input : Input M K}
  {t : Tables M} {a : Variants.C1.Event (Fin M)} {r : Request (Fin M)} {w : Version Q M}
  {bank : Bank Q M} {db : Book Q M} {z : Result Q M K} {xs : List ℕ} {read : Reader M K}

def Result.tableReads (z : Result Q M K) (t : Tables M) :=
  (D1Pool.run (D1Pool.rebuildCode z.positions) t.byBirth).reads +
    (D1Pool.run (D1Pool.rebuildCode z.identities) t.byOwner).reads

def Result.tableWrites (z : Result Q M K) (t : Tables M) :=
  (D1Pool.run (D1Pool.rebuildCode z.positions) t.byBirth).writes +
    (D1Pool.run (D1Pool.rebuildCode z.identities) t.byOwner).writes

def Result.physicalSteps (z : Result Q M K) (x : Fin M) (t : Tables M) :=
  z.steps x + z.positions.length + z.identities.length + z.tableReads t + z.tableWrites t

def Result.physicalRecords (z : Result Q M K) (x : Fin M) (t : Tables M) :=
  z.records x + z.frames x + z.positions.length + z.identities.length +
    ((install t z).byBirth.h.cap - t.byBirth.h.cap) +
    ((install t z).byOwner.h.cap - t.byOwner.h.cap)

theorem Rebuilt.physical (ok : Rebuilt q read xs w z) (fit : w.ok (roster g s))
    (seen : Available g s key read) (nd : xs.Nodup) (valid : t.Valid n) (x : Fin M) :
    let u := install t z
    let k := w.n
    u.matchesFrame (z.frame x) ∧ u.byBirth.h.cap = max t.byBirth.h.cap k ∧
    u.byOwner.h.cap = max t.byOwner.h.cap k ∧
    z.tableReads t ≤ 2+4*k ∧ z.tableWrites t ≤ 2+6*k ∧
    z.physicalSteps x t ≤ 6+24*k ∧ z.writes + z.tableWrites t ≤ 4+10*k ∧
    z.physicalRecords x t ≤ 8+20*k := by
  obtain ⟨b,o,e⟩ := ok.install_ok fit seen nd valid x
  have br := b.program.correct.2.2.1
  have bw := b.program.correct.2.2.2
  have orr := o.program.correct.2.2.1
  have ow := o.program.correct.2.2.2
  have rd : z.tableReads t ≤ 2+4*w.n := by unfold Result.tableReads; omega
  have wr : z.tableWrites t ≤ 2+6*w.n := by unfold Result.tableWrites; omega
  have bp : z.positions.length = w.n := by rw [Result.positions,pairs,List.length_map,ok.count]
  have op : z.identities.length = w.n := by rw [Result.identities,pairs,List.length_map,ok.count]
  obtain ⟨st,writes,_,_,records⟩ := ok.time x
  refine ⟨e,b.cap,o.cap,rd,wr,?_,by omega,?_⟩
  · rw [Result.physicalSteps,bp,op]
    omega
  dsimp only [Result.physicalRecords,install]
  rw [bp,op,b.cap,o.cap]
  omega

theorem physical_time (q : Fin Q) (x : Fin M) (cat : Catalog g db)
    (permit : Permit g creator r a) (valid : t.Valid n)
    (off : g.inbox a.author = ∅ ∨ g.dag.Fork (g.inbox a.author))
    (input : xs = listAt (g.publish a) (post g a))
    (seen : Available (g.publish a) (post g a) key read) :
    let w := publish db q g a
    let k := w.n
    let z := make q read xs
    Coherent x q (g.publish a) (post g a) w (z.frame x) ∧
    (install t z).matchesFrame (z.frame x) ∧
    (install t z).byBirth.h.cap = max t.byBirth.h.cap k ∧
    (install t z).byOwner.h.cap = max t.byOwner.h.cap k ∧
    z.tableReads t ≤ 2+4*k ∧ z.tableWrites t ≤ 2+6*k ∧
    z.physicalSteps x t ≤ 6+24*k ∧ z.writes + z.tableWrites t ≤ 4+10*k ∧
    z.physicalRecords x t ≤ 8+20*k := by
  have no := (no_source db g a.author).mpr off
  have ok := publish_spec q read no input
  have fit := publish_ok q cat permit
  have nd : xs.Nodup := input.symm ▸ (listAt_spec _).1
  exact ⟨ok.frame_ok fit seen nd x,ok.physical fit seen nd valid x⟩

theorem Archive.patch_cost (ok : Archive x g db bank) (q : Fin Q)
    (permit : Permit g creator r a) (good : input.good g a key)
    (ready : CacheReady t bank input.source) (origin : input.source = some i) :
    let z := current t (bank i) q g.rank a
    let b := D1Pool.run (applyCode z.delta) t.byBirth
    let o := D1Pool.run (applyCode (bindOne g.rank a).toList) t.byOwner
    z.delta.length ≤ 3 ∧ b.reads + o.reads ≤ 16 ∧ b.writes + o.writes ≤ 24 ∧
    b.state.h.cap ≤ max t.byBirth.h.cap ((bank i).size+3) ∧
    o.state.h.cap ≤ max t.byOwner.h.cap ((bank i).size+1) := by
  rw [Input.good,origin] at good
  rw [origin] at ready
  obtain ⟨mem,eq⟩ := good
  obtain ⟨_,old⟩ := ok i mem
  rw [← eq] at old
  have source : sourceVersion db g a.author = some (db i) := by
    simp [sourceVersion,eq,g.dag.cut_event]
  have hot := (hot_spec q ok.catalog permit source old.table old.index).2
  have small : (current t (bank i) q g.rank a).delta.length ≤ 3 := by
    rw [current,(Tables.cached ready g.rank a q).1,old.size,old.output.root]
    exact hot.small
  have matched : t.matchesFrame (bank i) := ready
  exact ⟨small,(commit_cost matched.1 g.rank a small).2.2⟩

end BeeKEMVariants.Dynamic.D1Reset
