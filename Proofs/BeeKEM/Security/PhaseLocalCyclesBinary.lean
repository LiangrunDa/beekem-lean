module

public import Proofs.BeeKEM.Security.PhaseLocalCyclesFamily
public import Proofs.BeeKEM.Security.PhaseLocalCyclesLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace LocalCycles.Meter

open Growing Live.Wave Wide Wide.Select.Common.Pack
open Wide.Select.Meter (Actor)
open Cost (Tick)
open IdealSecret

variable {m n q d u : Nat} {P : Suite}

namespace Binary

variable {a b x : User m} {xs us : List (User m)}

def label (n : Nat) (x : User m) : Bits n := fun i ↦ x.val.testBit i.val

theorem distinct (room : m+1 ≤ 2^n) : Function.Injective (label (m := m) n) := by
  intro x y eq
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases low : i < n
  · exact congrFun eq ⟨i,low⟩
  have le : m+1 ≤ 2^i :=
    room.trans (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt low))
  rw [Nat.testBit_lt_two_pow (x.isLt.trans_le le),Nat.testBit_lt_two_pow (y.isLt.trans_le le)]

def same (p v : Bits n) : Nat → Tick Bool
  | 0 => ⟨true,1⟩
  | i+1 =>
    if h : i < n then
      let prev := same p v i
      ⟨prev.value && decide (p ⟨i,h⟩ = v ⟨i,h⟩),prev.steps+7⟩
    else ⟨false,2⟩

theorem same_iff (p v : Bits n) (j : Nat) (size : j ≤ n) :
    (same p v j).value = true ↔ ∀ i : Fin n, i.val < j → p i = v i := by
  induction j with
  | zero => simp [same]
  | succ j ih =>
    have lt : j < n := size
    rw [same,dite_eq_left lt,Bool.and_eq_true,decide_eq_true_eq,ih lt.le]
    constructor
    · rintro ⟨prior,here⟩ i hi
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with eq | before
      · exact (show i = ⟨j,lt⟩ from Fin.ext eq).symm ▸ here
      exact prior _ before
    intro all
    exact ⟨fun i hi ↦ all i (by omega),all _ (Nat.lt_succ_self _)⟩

theorem same_all (p v : Bits n) : (same p v n).value = true ↔ p = v := by
  rw [same_iff p v n le_rfl,funext_iff]
  exact ⟨fun ok i ↦ ok i i.isLt,fun ok i _ ↦ ok i⟩

theorem same_steps (p v : Bits n) (j : Nat) (size : j ≤ n) :
    (same p v j).steps = 7*j+1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have lt : j < n := size
    rw [same,dite_eq_left lt]
    dsimp only
    rw [ih lt.le]
    omega

abbrev Labels (m n : Nat) := Vector (Bits n) (m+1)

def words (m n : Nat) : Labels m n := Vector.ofFn (label n)

theorem lookup (x : User m) : (words m n).get x = label n x := by
  exact Vector.getElem_ofFn x.isLt

def select (book : Labels m n) (p : Bits n) :
    (us : List (User m)) → Tick (Option {x // x ∈ us})
  | [] => ⟨none,2⟩
  | x :: xs =>
    let hit := same (book.get x) p n
    if hit.value then ⟨some ⟨x,List.mem_cons_self⟩,hit.steps+4⟩
    else
      let rest := select book p xs
      ⟨rest.value.map (fun y ↦ ⟨y.val,List.mem_cons_of_mem _ y.property⟩),hit.steps+rest.steps+6⟩

theorem select_steps (book : Labels m n) (p : Bits n) (us : List (User m)) :
    (select book p us).steps ≤ us.length*(7*n+7)+2 := by
  induction us with
  | nil => simp [select]
  | cons x xs ih =>
    rw [List.length_cons,Nat.succ_mul xs.length]
    simp only [select,same_steps _ _ n le_rfl]
    split <;> dsimp only <;> omega

theorem select_of_mem (room : m+1 ≤ 2^n) (mem : x ∈ us) :
    (select (words m n) (label n x) us).value = some ⟨x,mem⟩ := by
  induction us with
  | nil => contradiction
  | cons y ys ih =>
    rw [select,lookup]
    dsimp only
    split
    · rename_i hit
      have eq := distinct room ((same_all _ _).mp hit)
      subst y
      rfl
    rename_i miss
    have ne : x ≠ y := by
      rintro rfl
      exact miss ((same_all _ _).mpr rfl)
    rw [ih ((List.mem_cons.mp mem).resolve_left ne)]
    rfl

def picker (a b : User m) (xs : List (User m)) (n : Nat) : Picker (a :: b :: xs) n :=
  fun key ↦ (select (words m n) key (a :: b :: xs)).value.getD ⟨a,List.mem_cons_self⟩

theorem pick_of_mem (room : m+1 ≤ 2^n) (mem : x ∈ a :: b :: xs) :
    (picker a b xs n (label n x)).val = x := by
  rw [picker,select_of_mem room mem]
  rfl

end Binary

end LocalCycles.Meter
end Proofs.BeeKEM.Security.Live.Phase
