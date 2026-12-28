module

public import Proofs.BeeKEMVariants.D1.Tables.SpaceRows

@[expose] public section

namespace BeeKEMVariants.Dynamic.Space

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1

variable {Q M n : ℕ} {P S W A : Type} (tr : Stage.Trace Q M P S W A)

open Maintained
variable {g : Variants.C1.History (Fin M)} {s : View} {z : Site M} {x y : Fin M}
  {f : ℕ → ℕ} {ids : Finset (Fin M)} {m : ℕ}

def Image.source (im : Image ids m) : CatchUp.Source M :=
  ⟨im.packed.decode,fun y ↦ (im.lookup y).drops,fun y ↦ (im.lookup y).last,im.self⟩

def Image.marks (im : Image ids m) : CatchUp.Marks M :=
  ⟨im.markEpoch,fun y ↦ min (im.lookup y).marked im.markEpoch,
   fun _ ↦ min_le_right _ _⟩

def encode (ok : Good z g s x f) := pack z (persons g s) ok.index.built

theorem locate_eq (ok : Good z g s x f) :
    D1Pool.locate (encode ok).table = D1Pool.locate z.store.pool := by
  funext u
  by_cases mem : u ∈ persons g s
  · simp [D1Pool.locate,Image.table,Image.lookup,encode,pack,mem,Person.get]
  rw [(outside ok mem).2.2]
  simp [D1Pool.locate,Image.table,Image.lookup,encode,pack,mem,
    Person.blank,D1Pool.Ref.atEpoch]

theorem source_eq (ok : Good z g s x f) (zero : f 0 = 0) :
    (encode ok).source = z.source := by
  have counts : (fun y ↦ ((encode ok).lookup y).drops) = z.source.count := by
    funext y
    by_cases mem : y ∈ persons g s
    · simp [Image.lookup,mem,encode,pack,Person.get]
    rw [(outside ok mem).1]
    simp [Image.lookup,mem,Person.blank]
  have addr : (fun y ↦ ((encode ok).lookup y).last) = z.source.addr := by
    funext y
    by_cases mem : y ∈ persons g s
    · simp [Image.lookup,mem,encode,pack,Person.get]
    rw [(outside ok mem).2.1,zero]
    simp [Image.lookup,mem,Person.blank]
  rw [Image.source,counts,addr]
  simp only [encode,pack,Range.Program.decode_encode]

theorem cap_eq (ok : Good z g s x f) (i : ℕ) (lt : i < z.capacity) :
    (encode ok).table.node i = z.store.pool.node i ∧
    (encode ok).fields i = z.store.memory i := by
  unfold Site.capacity at lt
  simp [Image.table,Image.fields,encode,pack,lt]

theorem valid (ok : Good z g s x f) :
    D1Pool.Valid (encode ok).table (HotRoster.rows g s).length := by
  have v := ok.ready.pool.past.exact.1
  refine ⟨v.capacity,?_,?_,?_⟩
  · intro u
    by_cases mem : u ∈ persons g s
    · simpa [Image.table,Image.lookup,mem,Person.get,encode,pack] using v.stamp u
    simp [Image.table,Image.lookup,mem,Person.blank]
  · intro u i hit
    rw [locate_eq] at hit
    obtain ⟨lt,w,data⟩ := v.live _ _ hit
    exact ⟨lt,w,(cap_eq ok _ (lt.trans_le v.capacity)).1.trans data⟩
  obtain ⟨ls,head,chain,nd,below,all,size⟩ := v.holes
  refine ⟨ls,head,?_,nd,below,?_,size⟩
  · suffices ∀ l, D1Pool.chain z.store.pool.node l →
        (∀ i ∈ l, i < z.store.pool.h.top) → D1Pool.chain (encode ok).table.node l from
      this ls chain below
    intro l
    induction l with
    | nil => exact fun _ _ ↦ trivial
    | cons i is ih =>
      intro path bound
      exact ⟨(cap_eq ok _ ((bound i List.mem_cons_self).trans_le v.capacity)).1.trans path.1,
        ih path.2 (fun j hj ↦ bound j (List.mem_cons_of_mem i hj))⟩
  rw [locate_eq]
  exact all

theorem reads (ok : Good z g s x f) :
    D1Pool.read (encode ok).table = D1Pool.read z.store.pool ∧
    D1Pool.peek (encode ok).table (encode ok).fields =
      D1Pool.peek z.store.pool z.store.memory := by
  have ofHit (u : Fin M) (i : ℕ) (hit : D1Pool.locate z.store.pool u = some i) :=
    cap_eq ok i ((ok.ready.pool.past.exact.1.live _ _ hit).1.trans_le
      ok.ready.pool.past.exact.1.capacity)
  constructor
  · funext u
    rw [D1Pool.read,D1Pool.read,locate_eq]
    cases hit : D1Pool.locate z.store.pool u with
    | none => rfl
    | some i => simp only [Option.bind_some,(ofHit u i hit).1]
  funext u
  rw [D1Pool.peek,D1Pool.peek,locate_eq]
  cases hit : D1Pool.locate z.store.pool u with
  | none => rfl
  | some i => simp only [Option.map_some,(ofHit u i hit).2]

theorem chain (ok : Good z g s x f) :
    RosterTree.Fast.Linked z.store.tree (encode ok).next g s := by
  refine ⟨ok.ready.chain.tree,ok.ready.chain.path.move rfl ?_⟩
  intro u hu
  obtain ⟨k,mem,rfl⟩ := List.mem_map.mp hu
  have touch := active_person ((HotRoster.rows_mem k).mp mem).1
  simp [RosterTree.Fast.slot,Image.next,Image.lookup,touch,Person.get,encode,pack]

end BeeKEMVariants.Dynamic.Space
