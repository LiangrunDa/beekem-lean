module

public import Proofs.BeeKEMVariants.D1.Protocol.ChainMaterialOrder

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.ChainMaterial

open Security Head.LocalName
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage D1Wire

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q b : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ} {s u : View} {g : History (Fin M)}

abbrev Book (M : ℕ) := Directory.Archive M Unit

def advance (d : Book M) (p : Meta.Item M) := (d.dispatch p).state

def book (s : View) := (list tr s).foldl advance (Directory.Archive.empty M Unit)

def contains (n : ℕ) (s : View) (key : Ptr (Fin M)) : Prop :=
  ∃ i ∈ s, key = .inl (address (tr.base n).state i)

structure Correct (n : ℕ) (s : View) : Prop where
  valid : (book tr s).Valid
  origin : Directory.Archive.Origin (Meta.pool tr n) (book tr s)
  known : ∀ key, Known (book tr s).cache key ↔ contains tr n s key

theorem store_iff (db : Cache (Fin M)) (p : Meta.Item M) (k : Ptr (Fin M)) :
    Known (store db p) k ↔ k = p.id ∨ Known db k := by
  by_cases same : k = p.id
  · subst k
    exact iff_of_true (store_known ..) (.inl rfl)
  rw [or_iff_right same]
  unfold store
  split
  · rfl
  rw [Known,Known]
  simp only [Function.update_of_ne same]
theorem admission (all : Direct tr n) (last : n ≤ Q)
    (old : Correct tr n s) (hi : i ∈ (tr.base n).state.hist.seen)
    (full : (tr.base n).state.hist.dag.past i ⊆ s) :
    Ready (book tr s).cache (item tr i) := by
  intro p hp
  obtain ⟨j,prev,eq⟩ := earlier tr all last hi p hp
  exact (old.known _).mpr ⟨j,full prev,eq⟩

theorem expand (all : Direct tr n) (last : n ≤ Q) (old : Correct tr n s)
    (hi : i ∈ (tr.base n).state.hist.seen) (full : (tr.base n).state.hist.dag.past i ⊆ s)
    (later : ∀ j ∈ s, j < i) :
    Correct tr n (insert i s) := by
  obtain ⟨published,name⟩ := issued tr last hi
  have ok := Directory.Archive.dispatch_spec old.valid old.origin
    (Material.consistent tr last) published
  have ack := ok.ready.mpr (admission tr all last old hi full)
  have data := ok.meaning
  rw [ite_eq_left ack] at data
  have table : book tr (insert i s) = ((book tr s).dispatch (item tr i)).state := by
    rw [book,push tr later,List.foldl_append]
    rfl
  refine ⟨by rw [table]; exact ok.valid,?_,?_⟩
  · rw [table]
    exact @ok.origin
  intro key
  rw [table,← (receive_iff.mp data.symm).2,store_iff,old.known,name]
  simp only [contains,Finset.exists_mem_insert]

theorem correct (all : Direct tr n) (last : n ≤ Q)
    (known : s ⊆ (tr.base n).state.hist.seen) (closed : (tr.base n).state.hist.dag.Closed s) :
    Correct tr n s := by
  induction s using Finset.induction_on_max with
  | empty =>
    have empty : book tr ∅ = Directory.Archive.empty M Unit := by simp [book,list]
    refine ⟨by rw [empty]; exact Directory.Archive.valid_empty ..,?_,?_⟩
    · rw [empty]
      exact Directory.Archive.origin_empty _
    intro k
    rw [empty]
    have none : (Directory.Archive.empty M Unit).cache k = none := rfl
    simp [Known,none,contains]
  | insert a s greater ih =>
    have mem := Finset.mem_insert_self a s
    have cut : (tr.base n).state.hist.dag.Closed s := by
      intro i hi j hj
      have lt := (tr.base n).state.hist.dag.ranked hj
      exact (Finset.mem_insert.mp (closed i (Finset.mem_insert_of_mem hi) hj)).resolve_left
        (lt.trans (greater i hi)).ne
    apply expand tr all last (ih ((Finset.subset_insert _ _).trans known) cut) (known mem) _
      greater
    intro j prev
    exact (Finset.mem_insert.mp (closed a mem prev)).resolve_left
      ((tr.base n).state.hist.dag.ranked prev).ne
def held (n : ℕ) (x : Fin M) := book tr ((tr.base n).state.hist.inbox x)

theorem resident (all : Direct tr n) (last : n ≤ Q) (x : Fin M) :
    Correct tr n ((tr.base n).state.hist.inbox x) :=
  correct tr all last ((tr.base n).state.hist.sub x) ((tr.base n).state.hist.localClosed x)

theorem bit (all : Direct tr n) (last : n ≤ Q) (x : Fin M) (a : Name (Fin M)) :
    Known (held tr n x).cache (.inl a) ↔ D1Paid.done (D1Paid.received (tr.base n).state x) a := by
  rw [held,(resident tr all last x).known,D1Paid.done,decide_eq_true_eq,
    D1Paid.received,Finset.mem_image]
  simp only [contains,Sum.inl.injEq,eq_comm]
end Proofs.BeeKEM.Variants.C1.ChainMaterial
