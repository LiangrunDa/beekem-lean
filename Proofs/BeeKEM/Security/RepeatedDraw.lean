module

public import Proofs.BeeKEM.Security.LiveSeries
public import Proofs.BeeKEM.Security.LiveMultiAlign
public import Proofs.BeeKEM.Security.PoolBox
public import Proofs.BeeKEM.Security.PoolRefresh
public import Proofs.BeeKEM.Security.DualFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Repeated

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n q : Nat}

abbrev Slot (q : Nat) := Fin (q+1)
abbrev Entry (q : Nat) := Fin (q+2)
abbrev Earlier {q : Nat} (i : Slot q) := Fin (i.val+1)
abbrev Table (P : Suite) (q : Nat) := Entry q → Batch.Pair P
abbrev Row (P : Suite) {q : Nat} (i : Slot q) :=
  Batch.Root.Origin P × (Earlier i → P.Coins) × Layer P 1
abbrev Rows (P : Suite) (q : Nat) := ∀ i : Slot q, Row P i
abbrev Book (P : Suite) (q : Nat) := Table P q × Rows P q
abbrev Draw (P : Suite) (q : Nat) := Book P q × Book P q

def book (x : Draw P q) (u : Bool) : Book P q := if u then x.2 else x.1

def slot (q m : Nat) : Slot q :=
  if h : m-1 < q+1 then ⟨m-1, h⟩ else 0

theorem slot_val {m : Nat} (bound : m ≤ q+1) : (slot q m).val = m-1 := by
  rw [slot, dite_eq_left (by omega : m-1 < q+1)]

def early (i : Slot q) (r : Earlier i) : Entry q :=
  ⟨r.val, by have := r.isLt; omega⟩

abbrev width (i : Slot q) (j : Fin 2) : Nat := if j = 0 then i.val+1 else 1

def prefixOf (pk : Entry q → P.PK) (i : Slot q) : Earlier i → P.PK :=
  fun r ↦ pk (early i r)

def key (x : Draw P q) (u : Bool) (r : Entry q) : P.PK := ((book x u).1 r).1

def peers (x : Draw P q) (u : Bool) (i : Slot q) : Earlier i → P.PK :=
  prefixOf (P := P) (key x (!u)) i

def tape (x : Draw P q) (u : Bool) (i : Slot q) : Tape P :=
  let row := (book x u).2 i
  { key := fun l ↦ if l = 0 then key x u i.succ else
      if l = 1 then row.2.2.1.1.1 else row.1.2.1
    dummy := fun _ ↦ row.2.2.1.2 0
    coins := fun l pk ↦ if l = 1 then Batch.Pool.byKey (peers x u i) row.2.1 (row.2.2.2 0) pk
      else row.2.2.2 0 }

def generate (q : Nat) (K : Keys P) (e : P.SK ↪ Bits n) : Data Bool (Draw P q) P n where
  anchor := false
  keys _ := K
  initial x u := key x u 0
  tape x u m := tape x u (slot q m)
  encode := e

def ValidBook (K : Keys P) (b : Book P q) : Prop :=
  (∀ j, K.sk (b.1 j).1 = (b.1 j).2) ∧
  (∀ i, K.sk (b.2 i).1.2.1 = (b.2 i).1.2.2 ∧
    K.sk (b.2 i).2.2.1.1.1 = (b.2 i).2.2.1.1.2)

def Valid (K : Keys P) (x : Draw P q) : Prop := ∀ u, ValidBook K (book x u)

def Root (x : Draw P q) (p : Public.Root Bool P) : Prop :=
  2 ≤ p.op ∧ p.op ≤ q+1 ∧ Series.Shape p.tree ∧ ∃ a, p.tree.key (!p.author) = some a ∧
    a ∈ List.ofFn (peers x p.author (slot q p.op))

def Allowed (K : Keys P) (e : P.SK ↪ Bits n) (k : Nat)
    (A : Game.Player Bool (Pair.Response P n)) (x : Draw P q) : Prop :=
  ((generate q K e).publicInputs x).Multi k A (Root x)

theorem peer_mem (K : Keys P) (e : P.SK ↪ Bits n) (x : Draw P q) {p : Public.Root Bool P}
    (h : Series.roots ((generate q K e).initial x) (Series.personal (generate q K e) x) p ∧
       p.op ≤ q+1) : Root x p := by
  obtain ⟨a, eq, known⟩ := Series.peer_bounded h
  refine ⟨h.1.1, h.2, h.1.2.1, a, eq, List.mem_ofFn.mpr ?_⟩
  rcases known with rfl | ⟨j, lo, lt, rfl⟩
  · exact ⟨0, rfl⟩
  · have prev : j.val < (slot q p.op).val+1 := by
      rw [slot_val h.2]
      omega
    have idx : early (slot q p.op) ⟨j.val, prev⟩ = (slot q j.val).succ := by
      apply Fin.ext
      change j.val = (slot q j.val).val + 1
      rw [slot_val j.isLt.le]
      omega
    exact ⟨⟨j.val, prev⟩, congrArg (key x (!p.author)) idx⟩

theorem adapt {I : Public.Inputs Bool P} {k : Nat} {r s : Public.Root Bool P → Prop}
    {a : Strategy Bool (Pair.Response P n)} {state : Public.State Bool P}
    (le : ∀ p, r p → s p) (old : I.FollowsRoots k r state a) :
    I.FollowsRoots k s state a := by
  induction a generalizing state with
  | stop => trivial
  | ask req next ih =>
    refine ⟨?_, fun v ↦ ih v (old.2 v)⟩
    have h := old.1
    cases req <;> cases eq : state.1 <;> rw [eq] at h <;>
      first | exact h | exact fun f ↦ le _ (h f)

theorem allowed (K : Keys P) (e : P.SK ↪ Bits n) (k : Nat) (x : Draw P q)
    {tail : Fork.Tail P n} (policy : Series.Policy tail)
    (queries : Game.QueryBound (Series.player tail) (q+1)) :
    Allowed K e k (Series.player tail) x := by
  let D := generate q K e
  exact adapt (fun _ p ↦ peer_mem K e x p) (Series.real_bounded D x k policy queries)

end Proofs.BeeKEM.Security.Live.Repeated
