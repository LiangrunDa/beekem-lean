module

public import Proofs.BeeKEM.Security.PhaseTrafficScanFilteredSchedule
public import Proofs.BeeKEM.Security.PhaseLearningColorStaggerBit
public import Proofs.BeeKEM.Security.PhaseCostTeachGroup

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.ClockRows

open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Serial throughRow)
open Learning.BatchFit.Prune
open Learning.HeldOut (Trace)
open Cost (Tick ViewBound)
open ScanRows.Intervals.Breaks (Truth)

variable {m q k r d e : Nat} {s i j a b u v : Wide.Slot q} {x y z : User m}
    {t w : Trace m} {qs ys : List (Query (User m))}

def issuedBy (x : User m) : Query (User m) → Bool
  | .update y e => decide (x = y ∧ 0 < e)
  | _ => false

def tick (x : User m) (qs : List (Query (User m))) := qs.countP (issuedBy x)

def ordinal (qs : List (Query (User m))) (x : User m) (i : Wide.Slot q) :=
  tick x (throughRow i qs)

abbrev Key (m : Nat) := User m × Nat

def key (qs : List (Query (User m))) (x : User m) (i : Wide.Slot q) : Key m :=
  (x,ordinal qs x i)

theorem ordinal_le : ordinal qs x i ≤ qs.length :=
  List.countP_le_length.trans (Pack.through_length _ _)

theorem ordinal_lt (log : Serial 1 qs) (new : Query.update x (j.val+1) ∈ qs) (lt : i < j) :
    ordinal qs x i < ordinal qs x j := by
  have seen := (log.through_update (s := j) x).mpr ⟨new,le_rfl⟩
  have notYet : Query.update x (j.val+1) ∉ throughRow i qs :=
    fun h ↦ lt.not_ge ((log.through_update x).mp h).2
  have sub : throughRow i qs <+: throughRow j qs :=
    (List.prefix_or_prefix_of_prefix (Pack.through_prefix i _) (Pack.through_prefix j _)).resolve_right
      fun bad ↦ notYet (bad.subset seen)
  obtain ⟨tail,eq⟩ := sub
  have mem : Query.update x (j.val+1) ∈ tail := by
    rw [← eq] at seen
    exact (List.mem_append.mp seen).resolve_left notYet
  have add : 0 < tick x tail := List.countP_pos_iff.mpr ⟨_,mem,by simp [issuedBy]⟩
  rw [ordinal,ordinal,← eq,tick,tick,List.countP_append]
  exact Nat.lt_add_of_pos_right add

theorem key_eq (log : Serial 1 qs)
    (old : Query.update x (i.val+1) ∈ qs) (new : Query.update y (j.val+1) ∈ qs)
    (eq : key qs x i = key qs y j) : i = j := by
  obtain ⟨rfl,h⟩ := Prod.mk.inj eq
  rcases lt_trichotomy i j with lt | same | gt
  · exact ((ordinal_lt log new lt).ne h).elim
  · exact same
  exact ((ordinal_lt log old gt).ne h.symm).elim

theorem tick_eq (log : List.Forall₂ Weakens qs ys) : tick x qs = tick x ys := by
  unfold tick
  induction log with
  | nil => rfl
  | cons h _ ih =>
    cases h <;> simp only [List.countP_cons,ih]
    rfl

theorem key_stable (log : List.Forall₂ Weakens qs ys) :
    key qs x i = key ys x i :=
  Prod.ext rfl (tick_eq (Polar.Stagger.through log))

abbrev width (m q : Nat) := (m+1)*(q+2)+1

def encode (q : Nat) (p : Key m) : Fin (width m q) :=
  (finProdFinEquiv (p.1, (⟨min p.2 (q+1),by omega⟩ : Fin (q+2)))).succ

theorem encode_ne (p : Key m) : encode q p ≠ 0 := Fin.succ_ne_zero _

theorem encode_eq {A B : Key m} (ha : A.2 ≤ q+1) (hb : B.2 ≤ q+1)
    (same : encode q A = encode q B) : A = B := by
  obtain ⟨first,second⟩ := Prod.mk.inj (finProdFinEquiv.injective (Fin.succ_injective _ same))
  exact Prod.ext first (by simpa only [min_eq_left ha,min_eq_left hb] using congrArg Fin.val second)

def field (m q : Nat) : Feature m q (width m q) where
  get _ xs := match xs.getLast? with
    | some (.update x _) => encode q (x,tick x xs)
    | _ => 0

theorem field_hit (log : Serial 1 qs) (up : Query.update x (i.val+1) ∈ qs) :
    (field m q).get i (throughRow i qs) = encode q (key qs x i) := by
  simp only [field,(log.last_update x).mpr up,key,ordinal]

theorem match_row (left : Serial 1 qs) (right : Serial 1 ys)
    (lhs : qs.length ≤ q+1) (rhs : ys.length ≤ q+1)
    (first : Query.update x (i.val+1) ∈ qs) (last : Query.update y (j.val+1) ∈ ys)
    (eq : (field m q).get i (throughRow i qs) = (field m q).get j (throughRow j ys)) :
    key qs x i = key ys y j := by
  rw [field_hit left first,field_hit right last] at eq
  exact encode_eq (ordinal_le.trans lhs) (ordinal_le.trans rhs) eq

def group (q : Nat) (t : Trace m) : Fin (width m q) :=
  match Learning.Teach.Meter.Group.target q t with
  | none => 0
  | some i => (field m q).get i (throughRow i t.log)

def Alone (q : Nat) (t : Trace m) : Prop :=
  ∀ i j : Wide.Slot q, Targets (Common.all m) t.log i → Targets (Common.all m) t.log j → i = j

theorem located (hit : Targets (Common.all m) t.log i) (quiet : Alone q t) :
    Learning.Teach.Meter.Group.target q t = some i := by
  cases h : Learning.Teach.Meter.Group.target q t with
  | none =>
    have yes := (Common.target_iff ..).mpr hit
    exact ((List.find?_eq_none.mp h) i (List.mem_finRange _) yes).elim
  | some j => exact congrArg some (quiet _ _ (Learning.Teach.Meter.Group.found h) hit)

theorem group_hit (log : Serial 1 t.log) (quiet : Alone q t)
    (hit : Targets (Common.all m) t.log i) (up : Query.update x (i.val+1) ∈ t.log) :
    group q t = encode q (key t.log x i) := by
  rw [group,located hit quiet]
  exact field_hit log up

theorem group_other (log : Serial 1 t.log) (quiet : Alone q t)
    (hit : Targets (Common.all m) t.log i)
    (eq : group q t = group q w) :
    ∃ j : Wide.Slot q, Targets (Common.all m) w.log j := by
  obtain ⟨u,op⟩ := hit.2
  rw [group_hit log quiet hit op,group] at eq
  split at eq
  · exact (encode_ne _ eq).elim
  rename_i j h
  exact ⟨j,Learning.Teach.Meter.Group.found h⟩

def rule (m q : Nat) : Shard.Rule m q (width m q) (width m q) :=
  ⟨Nat.succ_pos _,field m q,group q⟩

end Proofs.BeeKEM.Security.Live.Phase.Traffic.ClockRows
