module

public import Proofs.BeeKEMVariants.D1.Paths.PathShrink
public import Proofs.BeeKEMVariants.D1.Stage.Book

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Path
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Stage Roster

variable {α : Type} {Q M n i : ℕ} {q : Fin Q} {v w : Version Q M} {c : Change}
  {g : Variants.C1.History (Fin M)} {a : Variants.C1.Event (Fin M)}
  {creator : Fin M} {r : Request (Fin M)} {db : Book Q M}

theorem Correct.sorted {o : Output α} {u : Layout α} {nm : ℕ → α} {D : Finset ℕ}
    (ok : Correct o u nm D) : D.sort (· ≥ ·) = o.ids := by
  have eq : o.ids.toFinset = D := by
    ext j
    rw [List.mem_toFinset,ok.keys]
  rw [← eq]
  exact ok.order.sortedGT.sort_toFinset

theorem Correct.written {o : Output α} {u : Layout α} {nm : ℕ → α} {D : Finset ℕ}
    (ok : Correct o u nm D) (y : Node α) :
    (i,y) ∈ o.writes ↔ i ∈ D ∧ y = u i := by
  constructor
  · intro h
    exact ⟨(ok.keys i).mp (List.mem_map.mpr ⟨_,h,rfl⟩),(ok.stored _ _ h).1⟩
  rintro ⟨hit,rfl⟩
  obtain ⟨⟨j,x⟩,m,eq⟩ := List.mem_map.mp ((ok.keys i).mpr hit)
  change j = i at eq
  subst j
  rwa [← (ok.stored _ _ m).1]

def nextSize (n : ℕ) : Change → ℕ
  | .keep | .replace _ => n
  | .grow => n+1
  | .shrink _ => n-1

def run (q : Fin Q) (j n : ℕ) (root : Node (Symbol Q M)) : Change → Plan (Symbol Q M)
  | .keep => keep root
  | .grow => extend root n (tag Q M j) (names M q)
  | .replace i => change root i (tag Q M j) (names M q)
  | .shrink i => contract root n i (names M q)

theorem nextSize_eq (q : Fin Q) (j : ℕ) (v : Version Q M) (c : Change) :
    nextSize v.n c = (edit q j v c).n := by cases c <;> rfl

theorem nextSize_le (n : ℕ) (c : Change) : nextSize n c ≤ n+1 := by
  cases c <;> simp only [nextSize] <;> omega

structure Verified (q : Fin Q) (n : ℕ) (w : Version Q M) (p : Plan (Symbol Q M)) : Prop where
  exactData : Correct p.out w.nodes (names M q) w.dirty
  wired : Wired w.n w.nodes
  inside : w.dirty ⊆ parents w.n
  bounded : p.Bounded n
  total : p.out.rounds ≤ w.n - 1
  depth : p.out.rounds ≤ 2 * Nat.clog 2 (max n w.n)
  width : w.n ≤ n+1

theorem edit_data (q : Fin Q) (j : ℕ) (old : Wired v.n v.nodes) (legal : Legal v.n c) :
    let w := edit q j v c
    let p := run q j v.n (v.nodes 1) c
    Correct p.out w.nodes (names M q) w.dirty ∧ Wired w.n w.nodes ∧ p.Bounded v.n := by
  cases c with
  | keep => exact ⟨empty _ _,old,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  | grow => exact ⟨extend_correct old _ _,old.grow _ _,extend_bound old _ _⟩
  | replace i => exact ⟨change_correct old legal _ _,old.rotate _ _ legal,
      change_bound old legal _ _⟩
  | shrink i => exact ⟨contract_correct old legal _,old.shrink _ legal,
      contract_bound old legal _⟩

theorem edit_spec (q : Fin Q) (j : ℕ) (old : Wired v.n v.nodes) (legal : Legal v.n c) :
    Verified q v.n (edit q j v c) (run q j v.n (v.nodes 1) c) := by
  obtain ⟨data,wired,small⟩ := edit_data q j old legal
  obtain ⟨sub,bound⟩ := edit_cost (v := v) (j := j) q legal
  exact ⟨data,wired,sub,small,
    data.count.trans_le ((Finset.card_le_card sub).trans_eq (Heap.rebuild _)),
    data.count.trans_le bound,(nextSize_eq q j v c).symm.trans_le (nextSize_le _ _)⟩

theorem publish_spec (q : Fin Q) (cat : Catalog g db) (permit : Permit g creator r a)
    (source : sourceVersion db g a.author = some v) (known : c = action g v a) :
    Verified q v.n (publish db q g a) (run q g.rank v.n (v.nodes 1) c) := by
  have old := cat.get source
  have step := edit_spec q g.rank old.wired (c := c) (known.symm ▸ (edit_ok q permit old).2)
  have eq : edit q g.rank v c = publish db q g a := by rw [publish,source,known]
  rw [eq] at step
  obtain ⟨sub,all,cost⟩ := publish_cost cat permit q
  rw [source] at cost
  exact ⟨step.exactData,step.wired,sub,step.bounded,step.exactData.count.trans_le all,
    step.exactData.count.trans_le cost,step.width⟩

theorem publish_size (q : Fin Q) (source : sourceVersion db g a.author = some v)
    (known : c = action g v a) :
    nextSize v.n c = (publish db q g a).n := by
  rw [nextSize_eq q g.rank v c,publish,source,known]

variable {p : Plan (Symbol Q M)}

theorem Verified.read (ok : Verified q n w p) (lo : 0 < i) (hi : i < 2*w.n) :
    (seek p.out.root i).here = w.nodes i ∧ (seek p.out.root i).down ≤ Nat.clog 2 w.n := by
  rw [ok.exactData.root]
  exact ⟨by rw [seek_spec ok.wired lo hi],seek_cost ok.wired lo hi⟩

theorem Verified.children (ok : Verified q n w p) {y : Node (Symbol Q M)}
    (m : (i,y) ∈ p.out.writes) (s : Bool) :
    branch y (side i s) = w.nodes (side i s) := by
  obtain ⟨d,rfl⟩ := (ok.exactData.written y).mp m
  exact branch_eq ok.wired (ok.inside d) (by cases s <;> simp [side])

end BeeKEMVariants.Dynamic.D1Path
