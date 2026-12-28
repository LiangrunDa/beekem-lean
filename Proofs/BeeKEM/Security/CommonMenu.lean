module

public import Proofs.BeeKEM.Security.CommonDesign
public import Proofs.BeeKEM.Security.GeneralRecoveryLottery

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M : Nat}

abbrev Access (m : Nat) := User m → Nat → Bool

def all (m : Nat) : Access m := fun _ _ ↦ true

def Targets (use : Access m) (qs : List (Query (User m))) (i : Slot q) : Prop :=
  (∃ a c, use a c = true ∧ Query.challenge a c (i.val+1) ∈ qs) ∧ IsUpdate qs (i.val+1)

def addresses (use : Access m) (i : Slot q) : Query (User m) → Bool
  | .challenge a c d => use a c && decide (d = i.val+1)
  | _ => false

def target (use : Access m) (qs : List (Query (User m))) (i : Slot q) : Bool :=
  qs.any (addresses use i) && qs.any (Screen.updateAt (i.val+1))

theorem target_iff (use : Access m) (qs : List (Query (User m))) (i : Slot q) :
    target use qs i = true ↔ Targets use qs i := by
  simp only [target, Bool.and_eq_true, List.any_eq_true, Targets, IsUpdate]
  constructor
  · rintro ⟨⟨r, hr, c⟩, ⟨s, hs, a⟩⟩
    constructor
    · cases r with
      | challenge u j d =>
        obtain ⟨yes, eq⟩ := Bool.and_eq_true _ _ |>.mp c
        obtain rfl := of_decide_eq_true (show decide (d = i.val+1) = true from eq)
        exact ⟨u,j,yes,hr⟩
      | _ => contradiction
    · cases s with
      | update u d =>
        obtain rfl := of_decide_eq_true (show decide (d = i.val+1) = true from a)
        exact ⟨u,hs⟩
      | _ => contradiction
  · rintro ⟨⟨u,j,yes,asked⟩,⟨a,up⟩⟩
    exact ⟨⟨_,asked,by simp [addresses,yes]⟩,⟨_,up,by simp [Screen.updateAt]⟩⟩

theorem all_iff (qs : List (Query (User m))) (i : Slot q) :
    Targets (all m) qs i ↔ Timing.Checkpoint qs (i.val+1) := by
  simp [Targets, all, Timing.Checkpoint, Timing.Asked]

def ValidMask (use : Access m) (k : Nat) (t : Transcript (User m)) (R : Mask m q) : Prop :=
  (∀ i, Targets use t.log i → R.row i = true) ∧
    R.Rostered t.dag t.log ∧ R.OutsideWallet t.log k

def fits (use : Access m) (k : Nat) (t : Transcript (User m)) (R : Mask m q) : Bool :=
  (List.finRange (q+1)).all (fun i ↦ !(target use t.log i) || R.row i) &&
    (Scan.rostered R t.dag t.log && Scan.outsideWallet R t.log k)

theorem fits_iff (use : Access m) (k : Nat) (t : Transcript (User m)) (R : Mask m q) :
    fits use k t R = true ↔ ValidMask use k t R := by
  simp only [fits, Bool.and_eq_true, Scan.rostered_iff, Scan.outsideWallet_iff, ValidMask,
    List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, Bool.not_eq_true',
    ← target_iff]
  refine and_congr (forall_congr' fun i ↦ ?_) Iff.rfl
  cases target use t.log i <;> simp

structure Menu (m q L : Nat) where
  mask : Fin L → Mask m q
  fallback : Fin L

namespace Menu

variable (C : Menu m q L) (k : Nat) (use : Access m)

def pick (t : Transcript (User m)) : Fin L :=
  ((List.finRange L).find? fun r ↦ fits use k t (C.mask r)).getD C.fallback

def chosen (t : Transcript (User m)) : Bool := fits use k t (C.mask (C.pick k use t))

theorem chosen_iff (t : Transcript (User m)) :
    C.chosen k use t = true ↔ ∃ r, ValidMask use k t (C.mask r) := by
  simp only [chosen, ← fits_iff]
  refine ⟨fun h ↦ ⟨_,h⟩, ?_⟩
  rintro ⟨r,yes⟩
  unfold pick
  cases eq : (List.finRange L).find? (fun j ↦ fits use k t (C.mask j)) with
  | none => exact (List.find?_eq_none.mp eq r (List.mem_finRange r) yes).elim
  | some j =>
    have hit := List.find?_some eq
    exact hit

def design : Design m q k L 1 where
  ok := C.chosen k use
  choose t r := decide (C.pick k use t = r)
  mask := C.mask
  count t _ _ := by
    have eq : (Finset.univ.filter (fun r ↦ decide (C.pick k use t = r))) =
        {C.pick k use t} := by ext r; simp [eq_comm]
    rw [eq, Finset.card_singleton]

theorem picked {r : Fin L} {t : Transcript (User m)}
    (yes : (cell (C.design k use) r).Accept t) : ValidMask use k t (C.mask r) := by
  obtain ⟨⟨_,ok⟩,take⟩ := (cell_iff _ _ _).mp yes
  have eq : C.pick k use t = r := of_decide_eq_true take
  rw [← eq]
  exact (fits_iff ..).mp ok

theorem sound : Sound (C.design k use) (fun a c ↦ use a c = true) where
  includes _ _ yes i a c read ask up :=
    (C.picked k use yes).1 i ⟨⟨a,c,read,ask⟩,a,up⟩
  enough _ _ _ yes := (C.picked k use yes).2

end Menu

end Proofs.BeeKEM.Security.Live.Wide.Select.Common
