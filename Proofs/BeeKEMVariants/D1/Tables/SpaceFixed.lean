module

public import Proofs.BeeKEMVariants.D1.Tables.SpaceImage

@[expose] public section

namespace BeeKEMVariants.Dynamic.Space

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1

variable {Q M n : ℕ} {P S W A : Type} (tr : Stage.Trace Q M P S W A)

open Maintained
variable {g : Variants.C1.History (Fin M)} {s : View} {z : Site M} {x y : Fin M}
  {f : ℕ → ℕ} {ids : Finset (Fin M)} {m : ℕ}

def Image.cells (im : Image ids m) :=
  8 + im.pool.cap + ids.card + (3 + 6*m)

structure Decodes (im : Image ids m) (z : Site M) (g : Variants.C1.History (Fin M))
    (s : View) : Prop where
  source : im.source = z.source
  top : im.pool = z.store.pool.h
  root : im.root = D1Pool.root z.store.tree.root
  epoch : im.markEpoch = z.marks.epoch
  fresh : ∀ y, im.marks.beginBatch.hit y = false
  pool : D1Pool.Valid im.table (HotRoster.rows g s).length
  lookup : D1Pool.read im.table = D1Pool.read z.store.pool
  current : D1Pool.active im.table im.source.addr = z.current
  fields : D1Pool.Holds im.table im.fields z.store.tree.root
  path : RosterTree.Fast.Linked z.store.tree im.next g s

theorem decode (ok : Good z g s x f) (zero : f 0 = 0) :
    Decodes (encode ok) z g s := by
  have src := source_eq ok zero
  obtain ⟨same,see⟩ := reads ok
  refine ⟨src,rfl,rfl,rfl,?_,valid ok,same,?_,?_,chain ok⟩
  · exact CatchUp.Marks.hit_begin _
  · rw [Site.current,src]
    funext y
    rw [D1Pool.active,D1Pool.active,same]
  intro e mem
  rw [see]
  exact ok.ready.fields _ mem

def known (n : ℕ) (x : Fin M) := persons (tr.base n).state.hist
    ((tr.base n).state.hist.inbox x)

def state (le : n ≤ Q) (x : Fin M) :
    Image (known tr n x) (station tr n x).source.index.n :=
  encode ((prefix_at tr n le).current.sites x)

theorem known_mono {j : ℕ} (early : j ≤ n) (le : n ≤ Q) (x : Fin M) :
    known tr j x ⊆ known tr n x :=
  persons_grow (Home.progress tr early le).hist ((tr.base j).state.hist.sub x)
    ((Home.progress tr early le).hist.inbox x)

theorem finite_station (le : n ≤ Q) (x : Fin M) :
    let g := (tr.base n).state.hist
    let im := state tr le x
    Decodes im (station tr n x) g (g.inbox x) ∧
    (known tr n x).card ≤ 2*(arrived tr n x).card ∧
    im.cells ≤ 11 + 9*(arrived tr n x).card ∧
    (arrived tr n x).card ≤ n := by
  dsimp only
  have ids : (known tr n x).card ≤ 2*(arrived tr n x).card := by
    rw [arrived_card tr le]
    exact persons_bound _ _
  obtain ⟨ok,small⟩ := hot_at tr le x
  refine ⟨decode ((prefix_at tr n le).current.sites x) rfl,ids,?_,small⟩
  change 8 + (station tr n x).capacity + (known tr n x).card +
       (3 + 6*(station tr n x).source.index.n) ≤ _
  have cap := ok.capacity
  have size := ok.index
  omega

end BeeKEMVariants.Dynamic.Space
