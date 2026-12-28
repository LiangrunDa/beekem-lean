module

public import Proofs.BeeKEM.Security.PoolController

@[expose] public section

namespace Proofs.BeeKEM.Security.Batch.Pool

open MeasureTheory IdealSecret

variable {P : Suite} {W State : Type} {n h N : Nat}

structure Recipients (P : Suite) (h : Nat) (pool : Fin N → P.PK) where
  layer : Fin h
  peers : List P.PK
  present : ∀ q ∈ peers, q ∈ List.ofFn pool

namespace Recipients

variable {pool : Fin N → P.PK}

def targets (pool : Fin N → P.PK) (i : Fin h) (dummy : Fin N) (qs : List P.PK)
    (registered : ∀ q ∈ qs, q ∈ List.ofFn pool) : Recipients P h pool where
  layer := i
  peers := Version.targets (P := P) (pool dummy) qs
  present := by
    cases qs with
    | nil =>
      intro q hq
      simp [Version.targets] at hq
      exact List.mem_ofFn.mpr ⟨dummy, hq.symm⟩
    | cons q qs => exact registered

def query (r : Recipients P h pool) : Query h N :=
  (r.layer, r.peers.pmap (first pool) r.present)

def wrapped (x : Input P W h N) (fallback : P.Coins) (r : Recipients P h x.2) : Version P :=
  let a := x.1.2 r.layer
  let q := Path.above x.1.1.1.2 (layers x) r.layer
  Version.wrap (P := P) a.1.1 a.1.2 q.1 q.2 r.peers (byKey x.2 a.2 fallback)

theorem query_eq (x : Input P W h N) (fallback : P.Coins) (r : Recipients P h x.2) :
    selected x r.query.1 r.query.2 = wrapped x fallback r :=
  selected_wrap x r.layer fallback r.peers r.present

theorem query_length (r : Recipients P h pool) :
    r.query.2.length = r.peers.length := by simp [query]

theorem query_peers (r : Recipients P h pool) :
    r.query.2.map pool = r.peers := by
  simpa only [query, id_eq, List.map_id_fun] using
    Selection.map_first pool r.peers r.present id

theorem query_distinct (r : Recipients P h pool) (uniq : r.peers.Nodup) : r.query.2.Nodup :=
  (Selection.keys pool r.peers r.present uniq).distinct

theorem unique_le (r : Recipients P h pool) (uniq : r.peers.Nodup) :
    r.query.2.length ≤ N :=
  (Selection.keys pool r.peers r.present uniq).width_le

end Recipients

structure KeyController (P : Suite) (W State : Type) (n h N : Nat) where
  encode : P.SK ↪ Bits n
  fill : P.SK
  start : W → Header P n h N → State
  request : ∀ a : Header P n h N, State → Option (Recipients P h a.peers)
  advance : Header P n h N → State → Fin h → Version P → State
  finish : Header P n h N → State → Bool

namespace KeyController

variable (C : KeyController P W State n h N)

def compile : Controller P W State n h N where
  encode := C.encode
  fill := C.fill
  start := C.start
  request a s := (C.request a s).map Recipients.query
  advance := C.advance
  finish := C.finish

def poll (fallback : P.Coins) (x : Input P W h N) (v : Bits n) : Nat → State → Bool
  | 0, s => C.finish (header x v) s
  | k + 1, s =>
    match C.request (header x v) s with
    | none => C.finish (header x v) s
    | some r => poll fallback x v k
        (C.advance (header x v) s r.layer (Recipients.wrapped x fallback r))

theorem poll_eq (fallback : P.Coins) (x : Input P W h N) (v : Bits n)
    (m : Nat) (s : State) :
    C.poll fallback x v m s = C.compile.poll (header x v) (selected x) m s := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih =>
    rw [poll, Controller.poll]
    simp only [compile]
    cases hq : C.request (header x v) s with
    | none => rfl
    | some r =>
      simp only [Option.map_some]
      exact (ih _).trans (congrArg (fun t ↦ C.compile.poll (header x v) (selected x) m
        (C.advance (header x v) s r.layer t)) (Recipients.query_eq x fallback r).symm)

variable (fallback : P.Coins) (m : Nat)

def trial (b : Bool) (x : Input P W h N × Bits n) : Bool :=
  let v := Root.candidate C.encode b (x.1.1.1.1, x.2)
  C.poll fallback x.1 v m (C.start x.1.1.1.2 (header x.1 v))

theorem trial_eq (b : Bool) :
    C.trial fallback m b = C.compile.trial m b := by
  funext x
  exact C.poll_eq fallback x.1 _ m _

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Path.Sources P W)

noncomputable def prob (b : Bool) : ℝ :=
  ((inputs S h N).prod (uniform n)).real {x | C.trial fallback m b x = true}

theorem prob_eq (b : Bool) : C.prob fallback m S b = C.compile.prob m S b := by
  rw [prob, C.trial_eq]
  rfl

variable [Countable W] [MeasurableSingletonClass W] [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem bound : |C.prob fallback m S true - C.prob fallback m S false| ≤
    (C.compile.delivery m).expense S := by
  rw [C.prob_eq, C.prob_eq]
  exact C.compile.bound m S

end KeyController
end Proofs.BeeKEM.Security.Batch.Pool
