module

public import Proofs.BeeKEMVariants.D1.Paths.ResetCost
public import Proofs.BeeKEMVariants.D1.Machine.PoolBuild

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Reset
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Stage Roster D1Path

variable {U A V K : Type} {M Q i n m : ℕ} {q : Fin Q} {xs : List ℕ} {read : Reader M K}
  {g : Variants.C1.History (Fin M)} {s : View} {key : ℕ → K}
  {x : Fin M} {w : Version Q M} {z : Result Q M K} {f : Frame Q M}

def pairs (k : A → U) (v : A → V) (ys : List A) := ys.map fun y ↦ (k y,v y)

structure Loaded [DecidableEq U] (old : D1Pool.State U V) (ys : List (U × V))
    (n : ℕ) (value : U → Option V) : Prop where
  valid : D1Pool.Valid (D1Pool.rebuild old ys) n
  cap : (D1Pool.rebuild old ys).h.cap = max old.h.cap n
  program : D1Pool.Runs (D1Pool.rebuildCode ys) old (D1Pool.rebuild old ys) ()
    (1+2*n) (1+3*n)
  exactRead : D1Pool.read (D1Pool.rebuild old ys) = value
  lookup : ∀ u, D1Pool.Runs (D1Pool.readCode u) (D1Pool.rebuild old ys)
    (D1Pool.rebuild old ys) (value u) 3 0

theorem load [DecidableEq U] {old : D1Pool.State U V} (valid : D1Pool.Valid old m)
    (k : A → U) (v : A → V) {ys : List A} (size : ys.length = n)
    (nd : (ys.map k).Nodup) :
    Loaded old (pairs k v ys) n (fun u ↦ (query k v u ys).value) := by
  have unique : ((pairs k v ys).map Prod.fst).Nodup := by
    rw [pairs,List.map_map]
    exact nd
  have length : (pairs k v ys).length = n := by rw [pairs,List.length_map,size]
  have eq : D1Pool.read (D1Pool.rebuild old (pairs k v ys)) =
      fun u ↦ (query k v u ys).value := by
    funext u
    apply Option.ext
    intro b
    rw [valid.read_rebuild unique,query_iff k v u b nd,pairs,List.mem_map]
    simp only [Prod.mk.injEq]
  have done := valid.rebuild_ok unique
  have cap := valid.rebuild_cap unique
  have run := valid.rebuild_cost unique
  rw [length] at done cap run
  refine ⟨done,cap,run,eq,?_⟩
  intro u
  have got := D1Pool.read_cost done u
  rw [eq] at got
  exact got

structure Tables (M : ℕ) where
  byBirth : D1Pool.State ℕ ℕ
  byOwner : D1Pool.State (Fin M) ℕ

def Tables.empty (M : ℕ) : Tables M := ⟨D1Pool.empty,D1Pool.empty⟩

def Tables.Valid (t : Tables M) (n : ℕ) :=
  D1Pool.Valid t.byBirth n ∧ D1Pool.Valid t.byOwner n

theorem Tables.start (M : ℕ) : (Tables.empty M).Valid 0 :=
  ⟨D1Pool.valid_empty,D1Pool.valid_empty⟩

def Tables.matchesFrame (t : Tables M) (f : Frame Q M) :=
  t.Valid f.size ∧ D1Pool.read t.byBirth = f.pos ∧ D1Pool.read t.byOwner = f.addr

def Result.positions (z : Result Q M K) := pairs Row.born Row.slot z.rows
def Result.identities (z : Result Q M K) := pairs Row.owner Row.born z.rows

def install (t : Tables M) (z : Result Q M K) : Tables M :=
  ⟨D1Pool.rebuild t.byBirth z.positions,D1Pool.rebuild t.byOwner z.identities⟩

theorem Rebuilt.install_ok {t : Tables M} (ok : Rebuilt q read xs w z)
    (fit : w.ok (roster g s)) (seen : Available g s key read) (nd : xs.Nodup)
    (valid : t.Valid m) (x : Fin M) :
    Loaded t.byBirth z.positions w.n z.pos ∧ Loaded t.byOwner z.identities w.n z.addr ∧
    (install t z).matchesFrame (z.frame x) := by
  have pos := load valid.1 Row.born Row.slot ok.count (ok.distinct nd)
  have addr := load valid.2 Row.owner Row.born ok.count (ok.owners fit seen nd)
  refine ⟨pos,addr,?_,pos.exactRead,addr.exactRead⟩
  change (install t z).Valid z.size
  rw [ok.size]
  exact ⟨pos.valid,addr.valid⟩

theorem Tables.cached {t : Tables M} (matchFrame : t.matchesFrame f)
    (j : ℕ) (a : Variants.C1.Event (Fin M)) (q : Fin Q) :
    D1Path.hot q j f.size f.out.root (D1Pool.read t.byOwner) (D1Pool.read t.byBirth) a =
      D1Path.hot q j f.size f.out.root f.addr f.pos a ∧
    (∀ k, D1Pool.Runs (D1Pool.readCode k) t.byBirth t.byBirth (f.pos k) 3 0) ∧
    (∀ y, D1Pool.Runs (D1Pool.readCode y) t.byOwner t.byOwner (f.addr y) 3 0) := by
  obtain ⟨valid,pos,addr⟩ := matchFrame
  rw [← pos,← addr]
  exact ⟨rfl,D1Pool.read_cost valid.1,D1Pool.read_cost valid.2⟩

end BeeKEMVariants.Dynamic.D1Reset
