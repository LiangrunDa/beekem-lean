module

public import Proofs.BeeKEMVariants.D1.Tables.MaintainedPacket
public import Proofs.BeeKEMVariants.D1.Tables.MaintainedCost

@[expose] public section

namespace BeeKEMVariants.Dynamic.Maintained
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open HotRoster

variable {M i : Nat} {x y : Fin M} {g h : Variants.C1.History (Fin M)}
    {s t : View} {f : Nat → Nat} {e : Variants.C1.Event (Fin M)}

variable {Q : Nat} {P S W A : Type} (tr : Stage.Trace Q M P S W A)
    {φ : Slots M} {tape : Fin Q → Input M} {w : Network M} {msg : Input M}
    {n : Nat} {q : Fin Q}

variable {r : Request (Fin M)} {u a : Fin M} {j : Nat}

open Head.LocalName HistoryPull.Named
open D1Wire.Meta (token archiveHeaders papers pool)

def localCost (b : Fin Q) :=
  expense (online tr b.val) (creation tr b) (tip tr b.val) (stream tr b)

def requestCost (b : Fin Q) (bytes : Ptr (Fin M) → Nat) :=
  let g := (tr.idx b).state.hist
  match (tr.idx b).plan (tr.cmd b) with
  | .receive x i =>
    if g.dag.past i ⊆ g.inbox x then 0 else net tr b (remote tr b) x i bytes
  | _ => 0

def answer (b : Fin Q) :=
  (execute (online tr b.val) (creation tr b) (tip tr b.val) (stream tr b)).2

structure Round (b : Fin Q) : Prop where
  old : Exact tr (online tr b.val) (handles tr (names M)) b.val
  update : (execute (online tr b.val) (creation tr b) (tip tr b.val) (stream tr b)).1 =
    online tr (b.val+1)
  after : Exact tr (online tr (b.val+1)) (handles tr (names M)) (b.val+1)
  locally : localCost tr b ≤ price tr b
  permission : Home.Round tr b

theorem round (b : Fin Q) : Round tr b :=
  let step := charged_step tr b (stream_ok tr (b.val+1))
  ⟨online_ok tr _ b.isLt.le,step.1,online_ok tr _ b.isLt,step.2,Home.round tr b⟩

theorem publish (hit : (tr.idx q).plan (tr.cmd q) = .publish e) :
    let st := (tr.idx q).state
    let db := (tr.idx q).book
    let k := handles tr (names M) e.author
    let c := 104 * RosterTree.levels (people st.hist e.author) + 813
    (Stage.sourceVersion db st.hist e.author = none →
      answer tr q = some (.rebuild ((Stage.listAt (st.hist.publish e)
        (Roster.post st.hist e)).map k)) ∧
      localCost tr q ≤ c + (4*people (st.hist.publish e) e.author + 3) + 1) ∧
    (∀ v, Stage.sourceVersion db st.hist e.author = some v →
      (∃ j, st.hist.inbox e.author = st.hist.dag.atEvent j ∧ db j = v ∧
        answer tr q = some (.revise (address st j) ((oldSlot st.hist e).map k))) ∧
      localCost tr q ≤ c + 3 + 1) := by
  have cost := (round tr q).locally
  rw [price,hit,boundFor,pubBound] at cost
  have source := (source_eq tr q e.author).1
  have next := (round tr q).old.dispatch_output tr hit
  dsimp only [answer]
  rw [issue_input tr hit]
  constructor
  · intro no
    rw [source.mpr no] at cost
    exact ⟨next.1 no,cost⟩
  intro v someV
  cases p : tip tr q.val e.author with
  | none =>
    have off := source.mp p
    rw [someV] at off
    contradiction
  | some id =>
    rw [p] at cost
    exact ⟨next.2 v someV,cost⟩

theorem ordinary (hit : (tr.idx q).plan (tr.cmd q) = .receive x i)
    (full : Home.Ordinary tr q x i) (bytes : Ptr (Fin M) → Nat) :
    let g := (tr.idx q).state.hist
    requestCost tr q bytes = 0 ∧
      localCost tr q ≤ ceiling (people g x) (people (g.receive x i) x)
        (splitAtEvent g (g.inbox x) i) + 6 := by
  constructor
  · dsimp only [requestCost]
    rw [hit]
    unfold Home.Ordinary at full
    simp only [full,ite_true]
  rw [localCost,ordinary_input tr hit full]
  exact ((round tr q).old.ordinary tr (names M) hit _ full).2

theorem delayed (hit : (tr.idx q).plan (tr.cmd q) = .receive x i)
    (lag : ¬ Home.Ordinary tr q x i) (bytes : Ptr (Fin M) → Nat) :
    let g := (tr.idx q).state.hist
    let h := (gap g x i).card
    2 ≤ h ∧ localCost tr q + requestCost tr q bytes ≤
      repair (people (g.receive x i) x) h + (3*h+3) +
      networkBill tr q (remote tr q) x i bytes := by
  have out := (round tr q).old.delayed tr (names M) hit (untouched tr.anchor)
    (remote tr q) bytes lag
  refine ⟨out.2.2.1,?_⟩
  rw [localCost,delayed_input tr hit lag]
  dsimp only [requestCost]
  rw [hit]
  unfold Home.Ordinary at lag
  simp only [lag,ite_false]
  exact out.2.2.2

structure Prefix (n : Nat) : Prop where
  home : Home.Prefix tr n
  current : Exact tr (online tr n) (handles tr (names M)) n
  register : Published (pool tr n) (directory tr n)
  prior : ∀ b : Fin Q, b.val < n → Round tr b
  next : ∀ b : Fin Q, b.val = n → Round tr b
  any : ∀ (φ : Slots M) (tape : Fin Q → Input M),
    Fits tr φ tape n → Exact tr (localAt tr φ tape n) φ n

theorem prefix_at (n : Nat) (le : n ≤ Q) : Prefix tr n :=
  ⟨Home.prefix_at tr n le,online_ok tr n le,directory_ok tr n le,
    fun b _ ↦ round tr b,fun b _ ↦ round tr b,fun _ _ ok ↦ exactAt tr n le ok⟩

end BeeKEMVariants.Dynamic.Maintained
