module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointBookCounterFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints

open ClockRows
open ClockRows.Names (label Stable Codes Fast Steady)
open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Serial throughRow)
open Learning.BatchFit.Prune
open Learning.HeldOut (Trace)
open Cost (Tick ViewBound)
open ScanRows.Intervals.Breaks (Truth)

namespace Rows

open Check (preMark)
open Pack (Online)
open Pack.Meter (Routine)

namespace Counter

namespace Audit

def scan {U : Type} (f : List U → U → Bool) (p : List U) : List U → Bool
  | [] => true
  | r :: rs => f p r && scan f (p ++ [r]) rs

theorem scan_iff {U : Type} {f : List U → U → Bool} {p xs : List U} :
    scan f p xs = true ↔ ∀ pre r post, xs = pre ++ r :: post → f (p ++ pre) r = true := by
  induction xs generalizing p with
  | nil =>
    constructor
    · rintro _ pre r post eq
      simp at eq
    exact fun _ ↦ rfl
  | cons y ys ih =>
    rw [scan,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨first,rest⟩ (_ | ⟨a,as⟩) r post eq
      · obtain ⟨rfl,rfl⟩ := List.cons.inj eq
        simpa
      have tail := (List.cons.inj eq).2
      obtain ⟨rfl,_⟩ := List.cons.inj eq
      simpa using rest as r post tail
    intro all
    exact ⟨by simpa using all [] y ys rfl,fun pre r post eq ↦ by
      simpa using all (y::pre) r post (by simp [eq])⟩

variable {m q k r d e : Nat} {s i j a b u v : Wide.Slot q} {x y z : User m}
    {t w : Trace m} {qs ys : List (Query (User m))}

variable {F : Feature m q 2} {early : User m → Bool}

open Recovery.Audit (behind behind_iff order order_iff)
variable {P : Plan m q} {l : View}

def flag (P : Plan m q) (t : Trace m) (x : User m) (e : Nat) : Bool :=
  if h : 0 < e ∧ e ≤ q+1 then
    ready P x (throughRow (⟨e-1,by omega⟩ : Wide.Slot q) t.log)
  else false

theorem flag_iff : flag P t x e = true ↔ ∃ a : Wide.Slot q, e = a.val+1 ∧ after P t x a := by
  constructor
  · rw [flag]
    split
    · rename_i h
      exact fun yes ↦ ⟨⟨e-1,by omega⟩,by simp [Nat.sub_add_cancel h.1],yes⟩
    simp
  rintro ⟨a,rfl,yes⟩
  rw [flag,dite_eq_left ⟨Nat.succ_pos _,a.isLt⟩]
  exact yes

def peer (P : Plan m q) (early : User m → Bool) (t : Trace m) (d : Nat) (x : User m) : Bool :=
  decide (early x ≠ true ∧ ∀ p ∈ Scan.updates t.log, p.1 = x → p.2 ∉ t.dag.past d) ||
    (Scan.updates t.log).any (fun p ↦ decide (p.1 = x ∧ p.2 ∈ t.dag.past d) &&
      flag P t x p.2 && (decide (early x ≠ true) || behind t.log (t.dag.past d) x p.2))

theorem peer_iff : peer P early t d x = true ↔ Peer P early t d x := by
  simp only [peer,Peer,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,
    Prod.exists,Prod.forall,Scan.mem_updates,flag_iff,behind_iff,preMark]
  apply or_congr
  · apply and_congr Iff.rfl
    constructor
    · exact fun h e mem up ↦ h x e up rfl mem
    rintro h _ e up rfl mem
    exact h e mem up
  constructor
  · rintro ⟨_,_,up,⟨⟨rfl,mem⟩,a,rfl,ok⟩,order⟩
    exact ⟨a,mem,up,ok,order⟩
  rintro ⟨a,mem,up,ok,order⟩
  exact ⟨x,_,up,⟨⟨rfl,mem⟩,a,rfl,ok⟩,order⟩

def live (t : Trace m) (d : Nat) (x : User m) :=
  (Recovery.Quick.root t.dag t.log d x).isSome

theorem live_eq : live t d x = Roster.active t.dag t.log d x := by
  rw [live,Recovery.Quick.root_eq]
  exact Recovery.Audit.live_eq

def sends (P : Plan m q) (early : User m → Bool) (t : Trace m) (i : Wide.Slot q) : Bool :=
  decide (∀ p ∈ Scan.updates t.log,
    (p.2 = i.val+1 → flag P t p.1 p.2 = true) ∧
    (p.2 ∈ t.dag.atEvent (i.val+1) → flag P t p.1 p.2 = true →
      ∀ x, x ≠ p.1 → live t p.2 x = true → peer P early t p.2 x = true))

theorem sends_iff : sends P early t i = true ↔
    (∀ y, Query.update y (i.val+1) ∈ t.log → after P t y i) ∧
    ∀ j : Wide.Slot q, j.val+1 ∈ t.dag.atEvent (i.val+1) →
      ∀ y, Query.update y (j.val+1) ∈ t.log → after P t y j →
        ∀ x, x ≠ y → Roster.active t.dag t.log (j.val+1) x = true →
          Peer P early t (j.val+1) x := by
  simp only [sends,decide_eq_true_eq,Prod.forall,Scan.mem_updates,flag_iff,live_eq,peer_iff]
  constructor
  · intro h
    constructor
    · intro y up
      obtain ⟨a,eq,rot⟩ := (h y _ up).1 rfl
      exact (Fin.ext (Nat.succ.inj eq) : i = a).symm ▸ rot
    exact fun j mem y up rot ↦ (h y _ up).2 mem ⟨j,rfl,rot⟩
  rintro ⟨start,sent⟩ x e up
  constructor
  · rintro rfl
    exact ⟨i,rfl,start x up⟩
  rintro mem ⟨j,rfl,rot⟩
  exact sent j mem x up rot

def leak (P : Plan m q) (early : User m → Bool) (t : Trace m) (i : Wide.Slot q)
    (pre : List (Query (User m))) : Query (User m) → Bool
  | .compromise x l =>
    decide ((early x = true ∧ ready P x pre = false) ∨
      (i.val+1 ∈ l ∧ (early x ≠ true → order t l x i = true)))
  | _ => true

theorem leaks_iff : scan (leak P early t i) [] t.log = true ↔
    ∀ pre post x l, t.log = pre ++ .compromise x l :: post →
      (early x = true ∧ ready P x pre = false) ∨
      (i.val+1 ∈ l ∧ (preMark early x → Timing.JoinsBefore t.dag t.log (i.val+1) l x)) := by
  simp only [scan_iff,List.nil_append]
  constructor
  · intro h pre post x l eq
    simpa only [leak,decide_eq_true_eq,order_iff,preMark] using h pre _ post eq
  intro h pre op post eq
  cases op <;> try rfl
  simp only [leak,decide_eq_true_eq,order_iff]
  exact h pre post _ _ eq

def test (P : Plan m q) (early : User m → Bool) (t : Trace m) : Bool :=
  decide (∀ i, Common.target (Common.all m) t.log i = true →
    sends P early t i = true ∧ scan (leak P early t i) [] t.log = true)

theorem test_iff : test P early t = true ↔ Stages P early t := by
  simp only [test,decide_eq_true_eq,Common.target_iff,sends_iff,leaks_iff,
    Stages,Delivered,Observed]
  exact ⟨fun h ↦ ⟨fun i hit ↦ (h i hit).1,fun i hit ↦ (h i hit).2⟩,
    fun h i hit ↦ ⟨h.1 i hit,h.2 i hit⟩⟩

end Audit

end Counter

end Rows

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
