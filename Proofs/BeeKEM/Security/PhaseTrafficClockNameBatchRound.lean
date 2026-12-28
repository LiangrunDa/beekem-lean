module

public import Proofs.BeeKEM.Security.PhaseTrafficClockNameBatch

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.ClockRows.Names

open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Serial throughRow)
open Learning.BatchFit.Prune
open Learning.HeldOut (Trace)
open Cost (Tick ViewBound)
open ScanRows.Intervals.Breaks (Truth)

namespace Batch

variable {m q k r d e : Nat} {s i j a b u v : Wide.Slot q} {x y z : User m}
    {t w : Trace m} {qs ys : List (Query (User m))}

variable {F : Feature m q 2}

open ScanRows.Intervals.Breaks (Stayed)

def sources (x : User m) (n : Fin (q+2)) : Entry m (size m q) → Prop
  | .inl y => y ≠ x ∧ n.val = 0
  | .inr p => ∃ y, y ≠ x ∧ ∃ a : Fin (q+2), a.val+1 = n.val ∧ p = name y a 0

def chart (m q : Nat) : Diagram m (size m q) :=
  fun _ node p ↦ ∃ x : User m, ∃ n c : Fin (q+2), node = name x n c ∧ sources x n p

theorem chart_at {n c : Fin (q+2)} {node : Fin (size m q)} {p : Entry m (size m q)} :
    chart m q node (name x n c) p ↔ sources x n p := by
  constructor
  · rintro ⟨y,a,b,eq,need⟩
    obtain ⟨rfl,rfl,_⟩ := name_injective eq
    exact need
  exact fun need ↦ ⟨x,n,c,rfl,need⟩

def AtRow (F : Feature m q 2) (t : Trace m) (i : Wide.Slot q) (x y : User m) : Prop :=
  let n := (prior F t.log x i).val
  (n = 0 ∧ Roster.source t.dag t.log (i.val+1) y = some none) ∨
    ∃ a : Wide.Slot q, (prior F t.log y a).val + 1 = n ∧ label F t a = 1 ∧
      Roster.source t.dag t.log (i.val+1) y = some (some (a.val+1))

def Aligned (F : Feature m q 2) (t : Trace m) : Prop :=
  ∀ i : Wide.Slot q, ∀ x, Query.update x (i.val+1) ∈ t.log →
    ∀ y, y ≠ x → AtRow F t i x y

theorem leaf (good : Truth t) (up : Query.update x (i.val+1) ∈ t.log)
    (tags : ∀ y, y ≠ x → AtRow F t i x y) :
    RosterInitial t.dag t.log i y ↔ y ≠ x ∧ (prior F t.log x i).val = 0 := by
  constructor
  · rintro ⟨⟨z,rot,ne,_⟩,tag⟩
    obtain rfl := good.log.unique _ (Nat.succ_pos _) x z up rot
    rcases tags y ne with ⟨zero,_⟩ | ⟨j,_,_,eq⟩
    · exact ⟨ne,zero⟩
    exact (by cases eq.symm.trans tag)
  rintro ⟨ne,zero⟩
  rcases tags y ne with ⟨_,tag⟩ | ⟨j,bad,_⟩
  · exact ⟨⟨x,up,ne,good.ground.cold _ (Nat.succ_pos _) ⟨x,up⟩ y tag⟩,tag⟩
  exact (Nat.succ_ne_zero _ (bad.trans zero)).elim

theorem edge (good : Truth t) (up : Query.update x (i.val+1) ∈ t.log)
    (tags : ∀ y, y ≠ x → AtRow F t i x y) {p : Fin (size m q)} :
    immediate (field F) t i (.inr p) ↔ sources x (prior F t.log x i) (.inr p) := by
  constructor
  · rintro ⟨j,⟨z,y,rot,ne,_,old,_,tag⟩,eq⟩
    obtain rfl := good.log.unique _ (Nat.succ_pos _) x z up rot
    rcases tags y ne with ⟨_,val⟩ | ⟨u,n,mark,val⟩
    · cases tag.symm.trans val
    have same : j = u := Fin.ext (Nat.succ.inj (Option.some.inj (Option.some.inj
      (tag.symm.trans val))))
    subst u
    refine ⟨y,ne,_,n,?_⟩
    rw [← eq,label_at good.ground.serial old,suffix,ite_eq_left mark]
  rintro ⟨y,ne,a,n,rfl⟩
  rcases tags y ne with ⟨zero,_⟩ | ⟨j,eq,mark,tag⟩
  · exact (Nat.succ_ne_zero _ (n.trans zero)).elim
  obtain rfl := Fin.ext (Nat.succ.inj (n.trans eq.symm))
  have old := (good.current _ (Nat.succ_pos _) x y up ne _ tag).2.2.1
  refine ⟨j,good.edge up ne tag,?_⟩
  rw [label_at good.ground.serial old,suffix,ite_eq_left mark]

theorem Aligned.describes (ok : Aligned F t) (good : Truth t)
    (hit : Targets (Common.all m) t.log i) : Describes (field F) (chart m q) t i := by
  intro j path p
  obtain ⟨x,up⟩ := reached hit path
  rw [label_at good.ground.serial up,chart_at]
  cases p with
  | inl y => exact leaf good up (ok j x up)
  | inr p => exact edge good up (ok j x up)

theorem Aligned.certified (ok : Aligned F t) (good : Truth t) :
    Certified (field F) (r := r) (fun _ ↦ chart m q) k t :=
  fun _ _ hit _ ↦ ⟨distinct good.ground.serial,0,ok.describes good hit⟩

def Received (F : Feature m q 2) (t : Trace m) (i : Wide.Slot q) (x y : User m) : Prop :=
  let s := t.dag.past (i.val+1)
  let n := (prior F t.log x i).val
  Admitted t (i.val+1) y ∧ Stayed t.log s y ∧
    ((n = 0 ∧ ∀ d ∈ s, Query.update y d ∉ t.log) ∨
      ∃ j : Wide.Slot q, (prior F t.log y j).val+1 = n ∧ label F t j = 1 ∧
        Query.update y (j.val+1) ∈ t.log ∧ j.val+1 ∈ s ∧
        (∀ d ∈ s, Query.update y d ∈ t.log → d ≤ j.val+1) ∧
        ∀ a d, d ∈ s → Query.add a y d ∈ t.log → d < j.val+1)

theorem Received.atRow (ok : Received F t i x y) (good : Truth t)
    (up : Query.update x (i.val+1) ∈ t.log) (other : y ≠ x) : AtRow F t i x y := by
  obtain ⟨member,stayed,history⟩ := ok
  have live := member.active stayed
  rcases history with ⟨zero,none⟩ | ⟨j,step,mark,rot,known,upper,early⟩
  · refine .inl ⟨zero,?_⟩
    cases tag : Roster.source t.dag t.log (i.val+1) y with
    | none =>
      simp [Roster.source] at tag
      simp [Roster.active,tag] at live
    | some a =>
      cases a with
      | none => rfl
      | some e =>
        obtain ⟨_,prior,old,_⟩ := good.current _ (Nat.succ_pos _) x y up other _ tag
        exact (none _ prior old).elim
  have warm : Renewed t.log (t.dag.past (i.val+1)) y :=
    ⟨_,known,Nat.succ_pos _,rot,fun d hd a ↦ early a d hd⟩
  obtain ⟨e,_,past,turn,last,tag⟩ := good.source (Nat.succ_pos _) up other live warm
  have eq := Nat.le_antisymm (upper e past turn)
    (last.2 _ (Finset.mem_insert_of_mem known) rot)
  subst e
  exact .inr ⟨j,step,mark,tag⟩

def Delivered (F : Feature m q 2) (t : Trace m) : Prop :=
  ∀ i : Wide.Slot q, ∀ x, Query.update x (i.val+1) ∈ t.log →
    ∀ y, y ≠ x → Received F t i x y

theorem Delivered.aligned (h : Delivered F t) (good : Truth t) : Aligned F t :=
  fun i x up y other ↦ (h i x up y other).atRow good up other

end Batch

end Proofs.BeeKEM.Security.Live.Phase.Traffic.ClockRows.Names
