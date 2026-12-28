module

public import Proofs.BeeKEM.Security.GeneralHeaderPlan
public import Proofs.BeeKEM.Security.GeneralRosterWallet

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.HeaderLog

open Header

variable {L : Type} [DecidableEq L] {P : Suite} {m q h i : Nat}
  {g : DAG} {qs : List (Query (User m))} {v : BeeKEM.Sample (User m) P}
  {x : Draw P m q h} {hh : 0 < h}

def founder (g : DAG) (qs : List (Query (User m))) : User m :=
  let first := ((Roster.events qs).find? (fun z ↦ decide (0 < z.1))).map Prod.fst
  (Roster.creator g qs (first.getD 0)).getD 0

theorem founder_eq (log : Roster.Aligned v g qs) (someEvent : v.seen.Nonempty) :
    founder g qs = v.net.creator := by
  unfold founder
  cases hit : (Roster.events qs).find? (fun z ↦ decide (0 < z.1)) with
  | none =>
    obtain ⟨i, hi⟩ := someEvent
    have pos := log.positive i hi
    have used := (log.records i pos _).mpr ⟨hi, rfl⟩
    exact (List.find?_eq_none.mp hit _ used (decide_eq_true pos)).elim
  | some pair =>
    obtain ⟨j, evt⟩ := pair
    have found := List.find?_some hit
    have pos : 0 < j := of_decide_eq_true found
    have mem := ((log.records j pos evt).mp (List.mem_of_find?_eq_some hit)).1
    simp only [Option.map_some, Option.getD_some, log.creator mem]

abbrev Tags (L : Type) (m q h : Nat) := Address m q h → L

variable (z : Tags L m q h)

def strip (i : Slot q) : Tape (labels L) where
  key l := if hl : l < h then z (focus i ⟨l,hl⟩) else z (init 0)
  dummy l := if hl : l-1 < h then z (spare i ⟨l-1,hl⟩) else z (init 0)
  coins _ _ := ()

def action (qs : List (Query (User m))) (i : Nat) : Action (User m) (labels L) :=
  match Roster.eventAt qs i with
  | some (.add a b) => .add a b (z (init b))
  | some (.remove a b) => .remove a b
  | some (.update a) => .update a (strip z (Repeated.slot q i))
  | none => .remove 0 0

abbrev Log (L : Type) [DecidableEq L] (m : Nat) := Nat → Message (User m) (labels L)

def network (g : DAG) (qs : List (Query (User m))) (ms : Log L m) :
    Network (User m) (labels L) :=
  ⟨g, founder g qs, z (init (founder g qs)), ms⟩

def replay (g : DAG) (qs : List (Query (User m))) : Nat → Log L m
  | 0 => fun _ ↦ .remove 0 []
  | n+1 =>
    let ms := replay g qs n
    let t := (network z g qs ms).materialize (g.past (n+1))
    let msg := (action z qs (n+1)).send (keys L) t
    fun i ↦ if i = n+1 then msg else ms i

theorem now (g : DAG) (qs : List (Query (User m))) (n : Nat) :
    replay z g qs (n+1) (n+1) = (action z qs (n+1)).send (keys L)
      ((network z g qs (replay z g qs n)).materialize (g.past (n+1))) := by
  simp only [replay, ↓reduceIte]

theorem earlier (g : DAG) (qs : List (Query (User m))) (n : Nat) (lt : i < n+1) :
    replay z g qs (n+1) i = replay z g qs n i := by
  simp only [replay, ite_eq_right lt.ne]

structure Matches (hh : 0 < h) (x : Draw P m q h) (v : BeeKEM.Sample (User m) P)
    (g : DAG) (qs : List (Query (User m))) (z : Tags L m q h) (read : L → P.PK) : Prop where
  allocated : Origin.Allocated hh x v
  log : Roster.Aligned v g qs
  inj : Function.Injective read
  value : ∀ a, read (z a) = table x a

namespace Matches

variable {z} {read : L → P.PK} (matchLog : Matches hh x v g qs z read)
include matchLog

omit [DecidableEq L] in
theorem initial (present : v.seen.Nonempty) :
    read (z (init (founder g qs))) = v.net.initial := by
  rw [matchLog.value, founder_eq matchLog.log present]
  exact (matchLog.allocated.leaf v.net.creator 0 v.net.initial
    (by simp [Network.issued, Network.personal]) (by simp [Network.personal])).symm

omit [DecidableEq L] in
theorem invite {a b : User m} {p : P.PK} (hi : i ∈ v.seen) (ev : v.ops i = .add a b p) :
    read (z (init b)) = p := by
  have msg := (v.honest _ hi).2
  rw [ev, Action.send] at msg
  have key : v.net.personal b (i+1) = some p := by
    simp [Network.personal, msg, Message.fresh]
  have used : i+1 ∈ v.net.issued v.seen b := issued_succ_iff.mpr
    ⟨hi, .inl (by rw [msg]; rfl)⟩
  have entry : Archive.entry v.net (i+1) = none := by
    simp [Archive.entry, Network.isUpdate, msg]
  rw [matchLog.value]
  simpa only [entry, Origin.personal] using (matchLog.allocated.leaf b _ p used key).symm

theorem view {s : View} {ms : Log L m} (present : v.seen.Nonempty)
    (same : ∀ i ∈ s, message read (ms i) = message id (v.net.msg i)) :
    tree read ((network z g qs ms).materialize s) = tree id (v.net.materialize s) := by
  have history : Unchanged (net id v.net) (net read (network z g qs ms)) s :=
    ⟨founder_eq matchLog.log present, matchLog.initial present,
      fun i _ ↦ congrArg (fun G : DAG ↦ G.past i) matchLog.log.graph.symm, same⟩
  rw [materialize matchLog.inj, materialize Function.injective_id]
  exact history.materialize

end Matches
end Proofs.BeeKEM.Security.Live.Wide.HeaderLog
