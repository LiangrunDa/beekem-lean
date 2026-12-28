module

public import Proofs.BeeKEMVariants.D1.Machine.RingCorrect

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Ring

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Stage Birth

variable {Q M n k i j : ℕ} {q : Fin Q} {α β γ A : Type}
    (tr : Trace Q M α β γ A) {x : Fin M}

structure Store (M : ℕ) (β : Type) where
  privateState : Fin M → State (ℕ × Option β)
  tags : ℕ → Option (Fin M × Pointer)

def Store.start (M : ℕ) (β : Type) : Store M β := ⟨fun _ ↦ empty,fun _ ↦ none⟩

def forOwner (x : Fin M) (tag : Option (Fin M × Pointer)) :=
  tag.bind fun a ↦ if a.1 = x then some a.2 else none

def Store.project (s : Store M β) (x : Fin M) : Book (Option β) :=
  ⟨s.privateState x,fun j ↦ forOwner x (s.tags j)⟩

def Store.add (k : ℕ) (s : Store M β) (a : Fin M) (j : ℕ) (v : β) : Store M β :=
  let priv := s.privateState a
  let res := run (register k (j,some v)) priv
  ⟨Function.update s.privateState a res.state,
   Function.update s.tags j (some (a,ticket priv))⟩

def Store.next (k : ℕ) (s : Store M β) (event : Option (Fin M × ℕ × β)) :=
  match event with
  | none => s
  | some (a,j,v) => s.add k a j v

variable {s : Store M β}

theorem Store.project_add_self (k : ℕ) (s : Store M β) (a : Fin M) (j : ℕ) (v : β)
    {xs : List (ℕ × Option β)} (ok : Valid k (s.privateState a) xs) :
    (s.add k a j v).project a = record k (s.project a) j (some v) := by
  have done := (ok.register_cost (j,some v)).correct.1
  simp only [project,add,record,Function.update_self,done]
  congr 1
  funext i
  by_cases h : i = j <;> simp [h,forOwner]

theorem Store.project_add_other (k : ℕ) (v : β) {a : Fin M} (ne : x ≠ a) (blank : s.tags j = none) :
    (s.add k a j v).project x = s.project x := by
  simp only [project,add,Function.update_of_ne ne]
  congr 1
  funext i
  by_cases h : i = j <;> simp [h,forOwner,Ne.symm ne,blank]

def agrees (k n : ℕ) (s : Store M β) : Prop :=
  ∀ x, s.project x = stream tr k x n

theorem no_previous (ok : agrees tr k q.val s) : s.tags (tr.idx q).state.hist.rank = none := by
  cases hit : s.tags (tr.idx q).state.hist.rank with
  | none => rfl
  | some a =>
    rcases a with ⟨x,u⟩
    have has : ((stream tr k x q.val).mark (tr.idx q).state.hist.rank).isSome := by
      rw [←ok x]
      simp [Store.project,forOwner,hit]
    have h := (stream_support tr k q.isLt.le x _).mp has
    rw [personal,←tr.old] at h
    exact ((tr.idx q).state.hist.fresh
      ((tr.idx q).state.hist.sub x (Finset.mem_filter.mp h).1)).elim

def arrival (q : Fin Q) :=
  (((tr.idx q).event (tr.cmd q)).bind Event.row).map fun a ↦
    (a,(tr.idx q).state.hist.rank,(tr.lane (member M q)).1.pair.2)

theorem agrees.next (ok : agrees tr k q.val s) :
    agrees tr k (q.val+1) (s.next k (arrival tr q)) := by
  intro x
  rw [stream_step,tick,arrival]
  cases hit : ((tr.idx q).event (tr.cmd q)).bind Event.row with
  | none => simp [Store.next,ok x]
  | some a =>
    simp only [Option.map_some,Store.next]
    by_cases same : x = a
    · subst x
      have good : Valid k (s.project a).ring (full tr q.val a) := by
        rw [ok a]
        exact (stream_ok tr k q.isLt.le a).valid
      rw [Store.project_add_self k s a _ _ good,ok a,ite_eq_left rfl]
    rw [Store.project_add_other k _ same (no_previous tr ok),ok x]
    simp [Ne.symm same]

def machine (k : ℕ) : ℕ → Store M β
  | 0 => .start _ _
  | i+1 =>
    if h : i < Q then (machine k i).next k (arrival tr ⟨i,h⟩)
    else machine k i

theorem machine_step (k : ℕ) (q : Fin Q) :
    machine tr k (q.val+1) = (machine tr k q.val).next k (arrival tr q) := by
  rw [machine,dite_eq_left q.isLt]

theorem projected (k : ℕ) (le : n ≤ Q) : agrees tr k n (machine tr k n) := by
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    let q : Fin Q := ⟨n,le⟩
    rw [machine_step tr k q]
    exact agrees.next tr (q := q) (ih (Nat.le_of_succ_le le))

theorem marked (k : ℕ) (le : n ≤ Q) (j : ℕ) (x : Fin M) :
    (∃ u, (machine tr k n).tags j = some (x,u)) ↔
      j ∈ (tr.base n).state.hist.seen ∧ ((tr.base n).state.hist.event j).row = some x := by
  have h := stream_support tr k le x j
  rw [←projected tr k le x,Store.project,personal,mine_rows
    (tr.base n).state.hist.sub (tr.base n).state.hist.mine,rows,Finset.mem_filter] at h
  rw [←h]
  dsimp only
  cases hit : (machine tr k n).tags j with
  | none => simp [forOwner]
  | some value =>
    rcases value with ⟨a,u⟩
    by_cases same : a = x <;> simp [forOwner,same]

def Store.probe (k : ℕ) (s : Store M β) (x : Fin M) (j : ℕ) : Option (Option β) × ℕ :=
  match forOwner x (s.tags j) with
  | none => (none,1)
  | some u =>
    let r := run (pointerCode k u) (s.privateState x)
    (r.value.map Prod.snd,1+r.reads)

theorem Store.probe_spec (k : ℕ) (s : Store M β) (x : Fin M) (j : ℕ) :
    (s.probe k x j).1 = lookup k (s.project x) j ∧ (s.probe k x j).2 ≤ 3 := by
  simp only [probe,lookup,project]
  cases h : forOwner x (s.tags j) with
  | none => exact ⟨rfl,show 1 ≤ 3 by decide⟩
  | some u =>
    obtain ⟨_,val,reads,_⟩ := (pointer_cost k (s.privateState x) u).correct
    simp only [val,Option.bind_some]
    exact ⟨trivial,by omega⟩

theorem machine_probe (k : ℕ) (le : n ≤ Q) (j : ℕ) (x : Fin M) :
    let r := (machine tr k n).probe k x j
    r.1 = (D1Correct.hold tr.lane (tr.step n).value.app.data x (.last k)).lookup j ∧
      r.2 ≤ 3 := by
  have spec := (machine tr k n).probe_spec k x j
  have ready := stream_ok tr k le x
  rw [projected tr k le x,ready.lookup_eq,←ready.valid.snapshot_eq,stream_snapshot tr k le] at spec
  exact spec

theorem add_cost (ok : agrees tr k n s) (le : n ≤ Q) (x : Fin M) (j : ℕ) (v : β) :
    let h := s.privateState x
    let res := run (register k (j,some v)) h
    res.state = push k h (j,some v) ∧ res.reads ≤ 1 ∧ res.writes + 1 ≤ 4 ∧
      (s.add k x j v).tags = Function.update s.tags j (some (x,ticket h)) := by
  have valid : Valid k (s.project x).ring (full tr n x) := by
    rw [ok x]
    exact (stream_ok tr k le x).valid
  obtain ⟨eq,_,hr,hw⟩ := (valid.register_cost (j,some v)).correct
  have bound : (run (register k (j,some v)) (s.project x).ring).writes ≤ 3 :=
    hw.trans (by split_ifs <;> decide)
  exact ⟨eq,hr,Nat.succ_le_succ bound,rfl⟩

def rotations (n : ℕ) := (Finset.univ : Finset (Fin M)).biUnion (personal tr n)

theorem rotation_tag (k : ℕ) (le : n ≤ Q) (j : ℕ) :
    ((machine tr k n).tags j).isSome ↔ j ∈ rotations tr n := by
  rw [rotations,Finset.mem_biUnion]
  constructor
  · intro tag
    obtain ⟨⟨x,u⟩,hit⟩ := Option.isSome_iff_exists.mp tag
    refine ⟨x,Finset.mem_univ _,(stream_support tr k le x j).mp ?_⟩
    rw [←projected tr k le x]
    simp [Store.project,forOwner,hit]
  · rintro ⟨x,_,h⟩
    have tag := (stream_support tr k le x j).mpr h
    rw [←projected tr k le x] at tag
    cases hit : (machine tr k n).tags j with
    | none => simp [Store.project,forOwner,hit] at tag
    | some _ => rfl

theorem rotations_card (n : ℕ) :
    (rotations tr n).card = ∑ x, (personal tr n x).card := by
  apply Finset.card_biUnion
  intro a _ b _ ne
  apply Finset.disjoint_left.mpr
  intro j ha hb
  exact ne (Option.some.inj ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2))

theorem space (k : ℕ) (le : n ≤ Q) :
    (∑ x, ((machine tr k n).privateState x).head.width k) ≤ (rotations tr n).card := by
  rw [rotations_card]
  apply Finset.sum_le_sum
  intro x _
  change ((machine tr k n).project x).ring.head.width k ≤ _
  rw [projected tr k le x,stream_width tr k le]
  exact min_le_left ..

theorem rotations_step (q : Fin Q) :
    (rotations tr (q.val+1)).card = (rotations tr q.val).card +
      if (arrival tr q).isSome then 1 else 0 := by
  have one (x : Fin M) :
      (personal tr (q.val+1) x).card = (personal tr q.val x).card +
        if ((tr.idx q).event (tr.cmd q)).bind Event.row = some x then 1 else 0 := by
    rw [←stream_count tr 0 q.isLt x,←stream_count tr 0 q.isLt.le x,
      (stream_ok tr 0 q.isLt x).valid.length,(stream_ok tr 0 q.isLt.le x).valid.length,
      full_step tr q]
    split <;> rfl
  rw [rotations_card,rotations_card]
  cases h : ((tr.idx q).event (tr.cmd q)).bind Event.row <;>
    simp [one,Finset.sum_add_distrib,arrival,h]

theorem rotations_le (le : n ≤ Q) : (rotations tr n).card ≤ n := by
  induction n with
  | zero =>
    have zero (x : Fin M) : (personal tr 0 x).card = 0 :=
      Nat.eq_zero_of_le_zero (stream_history tr (Nat.zero_le Q) x)
    simp [rotations_card,zero]
  | succ n ih =>
    have past := ih (Nat.le_of_succ_le le)
    rw [rotations_step tr (⟨n,le⟩ : Fin Q)]
    dsimp only
    split <;> omega

theorem peak (k : ℕ) (le : n ≤ Q) :
    (∑ x, ((machine tr k n).privateState x).head.width k) + (rotations tr n).card ≤ 2*n := by
  have a := space tr k le
  have b := rotations_le tr le
  omega

end BeeKEMVariants.Dynamic.D1Ring
