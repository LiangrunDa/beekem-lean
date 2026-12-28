module

public import Proofs.BeeKEM.Security.PoolBound

@[expose] public section

namespace Proofs.BeeKEM.Security.Batch.Pool

open MeasureTheory IdealSecret

variable {P : Suite} {W State : Type} {n h N : Nat}

def extract (rows : List (Fin N)) (v : Version P) : Version P :=
  { v with boxes := rows.filterMap fun j ↦ v.boxes[j.val]? }

theorem extract_pack (rows : List (Fin N)) (p : Public P N) (pk : P.PK) (ct : Fin N → P.CT) :
    extract rows (p.pack pk ct) = ⟨pk, p.focus, rows.map fun j ↦ (p.peer j, ct j)⟩ := by
  change Version.mk pk p.focus _ = _
  congr 1
  exact List.filterMap_eq_map_iff_forall_eq_some.mpr (fun j _ ↦ box_pack p pk ct j)

def selected (x : Input P W h N) (i : Fin h) (rows : List (Fin N)) : Version P :=
  let a := x.1.2 i
  let q := Path.above x.1.1.1.2 (layers x) i
  ⟨q.1, a.1.1, rows.map fun j ↦ (x.2 j, P.enc (P.share (x.2 j) a.1.2) q.2 (a.2 j))⟩

theorem extract_versions (x : Input P W h N) (i : Fin h) (rows : List (Fin N)) :
    extract rows (versions x i) = selected x i rows :=
  extract_pack rows (Public.mk (P := P) (x.1.2 i).1.1 x.2)
    (Path.above x.1.1.1.2 (layers x) i).1
    (encrypt (P := P) (fun j ↦ P.share (x.2 j) (x.1.2 i).1.2)
      (Path.above x.1.1.1.2 (layers x) i).2 (x.1.2 i).2)

theorem selected_wrap (x : Input P W h N) (i : Fin h) (fallback : P.Coins)
    (qs : List P.PK) (present : ∀ q ∈ qs, q ∈ List.ofFn x.2) :
    selected x i (qs.pmap (first x.2) present) =
      let q := Path.above x.1.1.1.2 (layers x) i
      Version.wrap (P := P) (x.1.2 i).1.1 (x.1.2 i).1.2 q.1 q.2 qs
        (byKey x.2 (x.1.2 i).2 fallback) := by
  simp only [selected, Version.wrap, List.map_pmap, first_eq x.2]
  congr 1
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.pmap_cons, List.map_cons, byKey_mem x.2 q (present q (by simp))]
    exact congrArg _ (ih _)

structure Header (P : Suite) (n h N : Nat) where
  peers : Fin N → P.PK
  initial : P.PK
  root : P.PK
  focus : Fin h → P.PK
  candidate : Bits n

def header (x : Input P W h N) (v : Bits n) : Header P n h N :=
  ⟨x.2, x.1.1.1.1, x.1.1.1.2.1, fun i ↦ (x.1.2 i).1.1, v⟩

abbrev Query (h N : Nat) := Fin h × List (Fin N)
abbrev Reply (P : Suite) (h N : Nat) := Fin h → List (Fin N) → Version P

structure Controller (P : Suite) (W State : Type) (n h N : Nat) where
  encode : P.SK ↪ Bits n
  fill : P.SK
  start : W → Header P n h N → State
  request : Header P n h N → State → Option (Query h N)
  advance : Header P n h N → State → Fin h → Version P → State
  finish : Header P n h N → State → Bool

namespace Controller

variable (C : Controller P W State n h N) (m : Nat)

def poll (a : Header P n h N) (reply : Reply P h N) : Nat → State → Bool
  | 0, s => C.finish a s
  | k + 1, s =>
    match C.request a s with
    | none => C.finish a s
    | some (i, rows) => poll a reply k (C.advance a s i (reply i rows))

def delivery : Delivery P W n h N where
  encode := C.encode
  fill := C.fill
  observe pool w pk root vs v :=
    let a : Header P n h N := ⟨pool, pk, root, fun i ↦ (vs i).focus, v⟩
    C.poll a (fun i rows ↦ extract rows (vs i)) m (C.start w a)

def actual (x : Input P W h N) (v : Bits n) : Bool :=
  C.poll (header x v) (selected x) m (C.start x.1.1.2 (header x v))

theorem actual_eq (x : Input P W h N) (v : Bits n) :
    (C.delivery m).actual x v = C.actual m x v := by
  have replies : (fun i rows ↦ extract rows (versions x i)) = selected x :=
    funext fun i ↦ funext (extract_versions x i)
  exact congrArg (fun f ↦ C.poll (header x v) f m (C.start x.1.1.2 (header x v))) replies

def trial (b : Bool) (x : Input P W h N × Bits n) : Bool :=
  C.actual m x.1 (Root.candidate C.encode b (x.1.1.1.1, x.2))

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Path.Sources P W)

noncomputable def prob (b : Bool) : ℝ :=
  ((inputs S h N).prod (uniform n)).real {x | C.trial m b x = true}

theorem prob_eq (b : Bool) : C.prob m S b = (C.delivery m).acceptance S b := by
  have e : C.trial m b = (C.delivery m).endpoint b := by
    funext x
    exact (C.actual_eq m _ _).symm
  rw [prob, e]
  rfl

variable [Countable W] [MeasurableSingletonClass W] [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem signed :
    Path.diff (C.prob m S) =
      2 * (h : ℝ) * (Path.diff ((C.delivery m).testH S) + Path.diff ((C.delivery m).testE S)) +
        Path.diff ((C.delivery m).output S) := by
  rw [show C.prob m S = (C.delivery m).acceptance S from funext (C.prob_eq m S)]
  exact (C.delivery m).signed S

theorem bound : |C.prob m S true - C.prob m S false| ≤ (C.delivery m).expense S := by
  rw [C.prob_eq, C.prob_eq]
  exact (C.delivery m).bound S

end Controller
end Proofs.BeeKEM.Security.Batch.Pool
