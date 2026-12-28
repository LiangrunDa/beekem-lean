module

public import Proofs.BeeKEMVariants.D1.Paths.ResetFrame

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Reset
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Stage Roster D1Path

variable {K : Type} {M Q i j : ℕ} {q b : Fin Q}
  {g h : Variants.C1.History (Fin M)} {key : ℕ → K}
  {x creator : Fin M} {a : Variants.C1.Event (Fin M)} {r : Request (Fin M)}
  {v w : Version Q M} {db : Book Q M}

abbrev Bank (Q M : ℕ) := ℕ → Frame Q M

def emptyBank (Q M : ℕ) : Bank Q M :=
  fun _ ↦ ⟨0,⟨.leaf (tag Q M 0),[],0⟩,none,fun _ ↦ none,fun _ ↦ none⟩

def Archive (x : Fin M) (g : Variants.C1.History (Fin M)) (db : Book Q M)
    (bank : Bank Q M) : Prop :=
  ∀ j ∈ g.seen, ∃ b : Fin Q, Coherent x b g (g.dag.atEvent j) (db j) (bank j)

structure Input (M : ℕ) (K : Type) where
  source : Option ℕ
  births : List ℕ
  read : Reader M K

def Input.good (input : Input M K) (g : Variants.C1.History (Fin M))
    (a : Variants.C1.Event (Fin M)) (key : ℕ → K) :=
  match input.source with
  | some j => j ∈ g.seen ∧ g.inbox a.author = g.dag.atEvent j
  | none =>
    (g.inbox a.author = ∅ ∨ g.dag.Fork (g.inbox a.author)) ∧
    input.births = listAt (g.publish a) (post g a) ∧
    Available (g.publish a) (post g a) key input.read

def reference (g : Variants.C1.History (Fin M)) (a : Variants.C1.Event (Fin M))
    (key : ℕ → K) : Input M K :=
  let s := g.inbox a.author
  let j := g.dag.cut s
  let read := fun k ↦ (((g.publish a).event k).author,key k)
  if s = g.dag.atEvent j then ⟨some j,[],read⟩ else
    ⟨none,listAt (g.publish a) (post g a),read⟩

theorem reference_good (g : Variants.C1.History (Fin M)) (a : Variants.C1.Event (Fin M))
    (key : ℕ → K) : (reference g a key).good g a key := by
  dsimp only [reference]
  split
  · rename_i eq
    refine ⟨g.sub a.author ?_,eq⟩
    exact (congrArg (fun s : View ↦ g.dag.cut (g.inbox a.author) ∈ s) eq).mpr
      (Finset.mem_insert_self ..)
  rename_i ne
  have none : sourceVersion (fun _ ↦ blank 0 M) g a.author = none := by
    simp only [sourceVersion,ne,ite_false]
  exact ⟨(no_source _ _ _).mp none,rfl,fun _ _ ↦ rfl⟩

def advance (q : Fin Q) (j : ℕ) (x : Fin M) (a : Variants.C1.Event (Fin M))
    (bank : Bank Q M) (input : Input M K) : Frame Q M :=
  match input.source with
  | none => (make q input.read input.births).frame x
  | some i => patch q j x a (bank i)

variable {bank : Bank Q M} {input : Input M K}

namespace Archive

theorem initial (Q : ℕ) (anchor x : Fin M) :
    Archive x (Index.start Q anchor).state.hist (Index.start Q anchor).book (emptyBank Q M) :=
  fun _ mem ↦ False.elim (Finset.notMem_empty _ mem)

theorem catalog (ok : Archive x g db bank) : Catalog g db := by
  intro j mem
  obtain ⟨_,h⟩ := ok j mem
  exact h.fit

theorem retain (ok : Archive x g db bank) (ext : g.Extends h) (mem : i ∈ g.seen) :
    ∃ b : Fin Q, Coherent x b h (h.dag.atEvent i) (db i) (bank i) := by
  obtain ⟨b,old⟩ := ok i mem
  rw [ext.atEvent mem]
  exact ⟨b,old.retain ext (g.dag.event_subset g.closed mem)⟩

theorem pass (ok : Archive x g db bank) (ext : g.Extends h) (seen : h.seen = g.seen) :
    Archive x h db bank :=
  fun _ mem ↦ ok.retain ext (seen ▸ mem)

theorem fresh (ok : Archive x g db bank) (q : Fin Q) (permit : Permit g creator r a)
    (correct : input.good g a key) :
    Coherent x q (g.publish a) (post g a) (publish db q g a)
      (advance q g.rank x a bank input) := by
  unfold Input.good at correct
  rw [advance]
  cases origin : input.source with
  | none =>
    rw [origin] at correct
    obtain ⟨off,list,keys⟩ := correct
    exact from_scratch q x ((no_source _ _ _).mpr off) list keys
  | some i =>
    rw [origin] at correct
    obtain ⟨mem,eq⟩ := correct
    have source : sourceVersion db g a.author = some (db i) := by
      simp [sourceVersion,eq,g.dag.cut_event]
    obtain ⟨b,old⟩ := ok i mem
    exact from_single q ok.catalog permit source (b := b) (by rw [eq]; exact old)

theorem send (ok : Archive x g db bank) (q : Fin Q) (permit : Permit g creator r a)
    (correct : input.good g a key) :
    Archive x (g.publish a) (Function.update db g.rank (publish db q g a))
      (Function.update bank g.rank (advance q g.rank x a bank input)) := by
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl | mem
  · rw [Function.update_self,Function.update_self]
    exact ⟨q,ok.fresh q permit correct⟩
  rw [Function.update_of_ne (g.before mem).ne,Function.update_of_ne (g.before mem).ne]
  exact ok.retain (g.publish_extends a) mem

end Archive
end BeeKEMVariants.Dynamic.D1Reset
