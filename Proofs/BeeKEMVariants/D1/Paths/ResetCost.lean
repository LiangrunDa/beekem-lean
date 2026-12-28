module

public import Proofs.BeeKEMVariants.D1.Paths.ResetRun

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Reset
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Stage Roster D1Path

variable {K : Type} {M Q : ℕ} {q : Fin Q} {xs : List ℕ} {read : Reader M K}
  {g : Variants.C1.History (Fin M)} {key : ℕ → K}
  {x creator : Fin M} {a : Variants.C1.Event (Fin M)} {r : Request (Fin M)}
  {w : Version Q M} {db : Book Q M} {z : Result Q M K}

structure Rates where
  base : ℕ
  length : ℕ
  lookup : ℕ
  leaf : ℕ
  index : ℕ
  compare : ℕ
  transfer : ℕ
  pop : ℕ
  push : ℕ
  parent : ℕ
  command : ℕ

def Result.cost (z : Result Q M K) (x : Fin M) (p : Rates) :=
  p.base + z.size*p.length + z.reads*p.lookup + z.rows.length*p.leaf +
    2*z.rows.length*p.index + (z.seat x).visits*p.compare +
    z.work.moved*p.transfer + z.work.pops*p.pop + z.work.pushes*p.push +
    z.work.out.rounds*p.parent + (z.frame x).commands.length*p.command

def Result.steps (z : Result Q M K) (x : Fin M) :=
  z.cost x ⟨1,1,1,1,1,1,1,1,1,1,1⟩

def Result.writes (z : Result Q M K) :=
  2 + z.rows.length + z.work.out.rounds + 2*z.rows.length

def Result.records (z : Result Q M K) (x : Fin M) :=
  z.writes + 2*z.rows.length + z.work.pushes + z.work.moved +
    z.work.out.writes.length + (z.frame x).commands.length

def Result.frames (z : Result Q M K) (x : Fin M) :=
  6 + z.size + z.rows.length + z.work.out.rounds + z.work.moved +
    (z.frame x).commands.length + (z.seat x).visits

namespace Rebuilt

theorem rounds (ok : Rebuilt q read xs w z) : z.work.out.rounds = w.n-1 := by
  rw [ok.output.count,ok.dirty,Heap.rebuild]

theorem commands (ok : Rebuilt q read xs w z) (x : Fin M) :
    (z.frame x).commands.length = w.n-1 := by
  dsimp only [Frame.commands,Result.frame]
  rw [List.length_map,ok.output.size,ok.rounds]

theorem weighted (ok : Rebuilt q read xs w z) (x : Fin M) (p : Rates) :
    let n := w.n
    let k := n-1
    z.cost x p ≤ p.base + n*p.length + n*p.lookup + n*p.leaf + 2*n*p.index +
      n*p.compare + k*p.transfer + (2*k+1)*p.pop + k*p.push + k*p.parent + k*p.command := by
  have visit : (z.seat x).visits ≤ w.n := (query_le _ _ _ _).trans_eq ok.count
  have bound := Nat.mul_le_mul_right p.compare visit
  rw [Result.cost,ok.size,ok.reads,ok.count,ok.moved,ok.pops,ok.pushes,
    ok.rounds,ok.commands]
  omega

theorem exact_cost (ok : Rebuilt q read xs w z) (x : Fin M) :
    let n := w.n
    z.steps x = 2 + 5*n + (z.seat x).visits + 6*(n-1) ∧
    z.writes = 2 + 3*n + (n-1) ∧ z.records x = 2 + 5*n + 5*(n-1) := by
  dsimp only [Result.steps,Result.cost,Result.records,Result.writes]
  rw [ok.size,ok.count,ok.reads,ok.moved,ok.pops,ok.pushes,ok.output.size,
    ok.rounds,ok.commands]
  omega

theorem time (ok : Rebuilt q read xs w z) (x : Fin M) :
    z.steps x ≤ 2+12*w.n ∧ z.writes ≤ 2+4*w.n ∧ z.records x ≤ 2+10*w.n ∧
      z.frames x ≤ 6+6*w.n ∧ z.records x + z.frames x ≤ 8+16*w.n := by
  have visit : (z.seat x).visits ≤ w.n := (query_le _ _ _ _).trans_eq ok.count
  obtain ⟨steps,writes,records⟩ := ok.exact_cost x
  have frames : z.frames x ≤ 6+6*w.n := by
    rw [Result.frames,ok.size,ok.count,ok.rounds,ok.moved,ok.commands]
    omega
  omega

end Rebuilt

theorem reset_time (q : Fin Q) (x : Fin M) (cat : Catalog g db)
    (permit : Permit g creator r a)
    (off : g.inbox a.author = ∅ ∨ g.dag.Fork (g.inbox a.author))
    (input : xs = listAt (g.publish a) (post g a))
    (seen : Available (g.publish a) (post g a) key read) :
    let w := publish db q g a
    let z := make q read xs
    let f := z.frame x
    let n := w.n
    Coherent x q (g.publish a) (post g a) w f ∧ 0 < n ∧ n ≤ M ∧
    z.rows.map Row.born = xs ∧ z.rows.length = n ∧ z.reads = n ∧
    (∀ row ∈ z.rows, row.key = key row.born) ∧
    (z.rows.map Row.owner).Nodup ∧ (z.rows.map Row.born).Nodup ∧
    f.out.root = w.nodes 1 ∧ f.commands.map Prod.fst = w.dirty.sort (· ≥ ·) ∧
    f.commands.length = n-1 ∧ z.work.moved = n-1 ∧ z.work.pops = 2*(n-1)+1 ∧
    z.work.pushes = n-1 ∧ z.steps x ≤ 2+12*n ∧ z.writes ≤ 2+4*n ∧
    z.records x ≤ 2+10*n ∧ z.frames x ≤ 6+6*n ∧ z.records x + z.frames x ≤ 8+16*n := by
  have no := (no_source db g a.author).mpr off
  have ok := publish_spec q read no input
  have fit := publish_ok q cat permit
  have nd : xs.Nodup := input.symm ▸ (listAt_spec _).1
  have f := ok.frame_ok fit seen nd x
  have card := (publish_cost cat permit q).2.2
  rw [no] at card
  exact ⟨f,Version.pos fit permit,Version.size f.fit,ok.rows,ok.count,ok.reads,
    fun _ h ↦ (ok.public_row fit seen h).2,ok.owners fit seen nd,ok.distinct nd,
    f.output.root,f.schedule.1,f.schedule.2.trans card,
    ok.moved,ok.pops,ok.pushes,ok.time x⟩

end BeeKEMVariants.Dynamic.D1Reset
