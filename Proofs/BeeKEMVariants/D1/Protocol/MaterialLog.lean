module

public import Proofs.BeeKEMVariants.D1.Protocol.MaterialDevice

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Material

open Security Head.LocalName
open Head.Relay
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage D1Wire

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q b : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ}

def request (q : Fin Q) (x : Fin M) : Option (Report M) :=
  match tr.cmd q with
  | .inr (.deliver a l y) =>
    if x = y then do
      let k ← (tr.idx q).state.index a l
      let c ← Birth.lookup (tr.idx q).sent k
      let v ← (tr.idx c).event (tr.cmd c)
      if c.val < q.val then some (report tr q.val c v) else none
    else none
  | _ => none

def log (n : ℕ) (x : Fin M) :=
  ((List.finRange Q).take n).filterMap (fun q ↦ request tr q x)

theorem next (q : Fin Q) (x : Fin M) :
    log tr (q.val+1) x = log tr q.val x ++ (request tr q x).toList := by
  rw [log,Home.segment,List.filterMap_append,log]
  simp [List.filterMap_cons,Option.toList]
  cases request tr q x <;> rfl

theorem hit (cmd : tr.cmd q = .inr (.deliver a j x))
    (idx : (tr.idx q).state.index a j = some i)
    (src : Home.Origin tr q.val i b r e) :
    request tr q x = some (report tr q.val b e) := by
  have pos : Birth.lookup (tr.idx q).sent i = some b := by rw [tr.old]; exact src.localLookup
  have pub := Index.event_iff.mpr src.actual
  simp only [request,cmd,ite_true,idx,Option.bind_eq_bind,Option.bind_some,pos,pub,
    ite_eq_left src.before]

theorem miss (cmd : tr.cmd q = .inr (.deliver a j x))
    (idx : (tr.idx q).state.index a j = none) : request tr q x = none := by
  rw [request,cmd]
  simp only [ite_true,idx,Option.bind_eq_bind,Option.bind_none]

theorem source {p : Report M} (result : request tr q x = some p) :
    ∃ b e, tr.Posted b e ∧ b.val < q.val ∧ report tr q.val b e = p := by
  unfold request at result
  split at result
  · split at result
    · obtain ⟨i,_,rest⟩ := Option.bind_eq_some_iff.mp result
      obtain ⟨c,_,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨v,posted,rest⟩ := Option.bind_eq_some_iff.mp rest
      split at rest
      · exact ⟨c,v,posted,by assumption,Option.some.inj rest⟩
      contradiction
    contradiction
  contradiction

theorem stopped {bit : Bool} (stop : tr.cmd q = .inl bit) (x : Fin M) :
    log tr (q.val+1) x = log tr q.val x := by
  rw [next,request,stop]
  exact List.append_nil _
theorem stable (e : Event (Fin M)) (prior : b.val ≤ j) (le : j ≤ n) (bound : n ≤ Q) :
    report tr n b e = report tr j b e := by
  unfold report response
  apply congrArg (Prod.mk _)
  apply List.map_congr_left
  intro p hp
  have present : p ∈ Meta.papers tr j e.author :=
    Meta.retain tr prior (le.trans bound) e.author (Depot.subset _ _ hp)
  have eq := congrArg Meta.cachePacket (Meta.stored_stable tr le bound present [] [])
  rw [Meta.cache_attach,Meta.cache_attach] at eq
  exact Packet.aux.inj eq

theorem past {p : Report M} (bound : n ≤ Q) (mem : p ∈ log tr n x) :
    ∃ b e, tr.Posted b e ∧ b.val < n ∧ report tr n b e = p := by
  induction n with
  | zero => simp [log] at mem
  | succ m ih =>
    let q : Fin Q := ⟨m,bound⟩
    rw [show m+1 = q.val+1 from rfl,next,List.mem_append] at mem
    rcases mem with old | now
    · obtain ⟨b,e,pub,prior,eq⟩ := ih (Nat.le_of_succ_le bound) old
      exact ⟨b,e,pub,by omega,(stable tr e prior.le (Nat.le_succ _) bound).trans eq⟩
    obtain ⟨b,e,pub,prior,eq⟩ := source tr (Option.mem_toList.mp now)
    exact ⟨b,e,pub,prior.trans (Nat.lt_succ_self _),
      (stable tr e prior.le (Nat.le_succ _) bound).trans eq⟩
def bundle (n : ℕ) (x : Fin M) (b : Fin Q) (e : Event (Fin M)) :=
  log tr n x ++ [report tr n b e]

theorem batch (cmd : tr.cmd q = .inr (.deliver a j x))
    (idx : (tr.idx q).state.index a j = some i)
    (src : Home.Origin tr q.val i b r e) :
    log tr (q.val+1) x = bundle tr q.val x b e := by
  rw [next,hit tr cmd idx src]
  rfl

theorem actual (pub : tr.Posted b e) (prior : b.val < n) (bound : n ≤ Q)
    {p : Report M} (mem : p ∈ bundle tr n x b e) :
    ∃ c v, tr.Posted c v ∧ c.val < n ∧ report tr n c v = p := by
  rcases List.mem_append.mp mem with old | now
  · exact past tr bound old
  exact ⟨b,e,pub,prior,(List.mem_singleton.mp now).symm⟩

theorem trusted (pub : tr.Posted b e) (prior : b.val < n) (bound : n ≤ Q) (x : Fin M) :
    ∀ p ∈ bundle tr n x b e, Accurate (dictionary tr n) p := by
  intro p hp
  obtain ⟨c,v,sent,lt,rfl⟩ := actual tr pub prior bound hp
  exact accurate tr sent lt bound

def packets (xs : List (Report M)) : List (Meta.Item M) :=
  xs.flatMap fun p ↦ p.2.map Packet.aux
theorem signed (pub : tr.Posted b e) (prior : b.val < n) (bound : n ≤ Q) (x : Fin M) :
    ∀ p ∈ packets (bundle tr n x b e), Meta.pool tr n p := by
  intro p hp
  obtain ⟨h,mem,attach⟩ := List.mem_flatMap.mp hp
  obtain ⟨c,v,sent,lt,rfl⟩ := actual tr pub prior bound mem
  obtain ⟨f,old,rfl⟩ := List.mem_map.mp attach
  exact current tr lt.le bound v f old

theorem count_batch (n : ℕ) (x : Fin M) (b : Fin Q) (e : Event (Fin M)) :
    (rows (bundle tr n x b e)).length =
      (rows (log tr n x)).length + (names (response tr n b e)).length := by
  rw [bundle,append_rows,List.length_append,rows,rows,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,count_report]

theorem count_notes (n : ℕ) (x : Fin M) (b : Fin Q) (e : Event (Fin M)) :
    (packets (bundle tr n x b e)).length =
      (packets (log tr n x)).length + (response tr n b e).length := by
  simp only [packets,bundle,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.length_append,List.length_map,report]
end Proofs.BeeKEM.Variants.C1.Material
