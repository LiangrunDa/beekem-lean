module

public import Proofs.BeeKEM.Security.CommonPackCostMask
public import Proofs.BeeKEM.Security.CommonPackCostCells
public import Proofs.BeeKEM.Security.CommonPackSlice

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Meter

open IdealSecret
open Cost (Tick ViewBound)
open Select.Meter (Actor)
open Select.Meter.Actor (Code Tagged select fixed fixed_fits)
open Compile (Program Checker)

variable {P : Suite} {n m q h B c u : Nat}

structure Slicer (cut : Slice m q) where
  take : Slot q → List (Query (User m)) → Tick (List (Query (User m)))
  value : ∀ s xs, (take s xs).value = cut s xs
  sub : ∀ s xs, cut s xs <+: xs

namespace Slicer

variable {cut : Slice m q} (T : Slicer cut) (s : Slot q) (xs : List (Query (User m)))

def Within (u : Nat) : Prop :=
  ∀ s xs, xs.length ≤ q+1 → ViewBound xs (q+1) → (T.take s xs).steps ≤ u

theorem limits (len : xs.length ≤ q+1) (views : ViewBound xs (q+1)) :
    (T.take s xs).value.length ≤ q+1 ∧ ViewBound (T.take s xs).value (q+1) := by
  rw [T.value]
  exact ⟨(T.sub s xs).length_le.trans len,fun a v hit ↦ views a v ((T.sub s xs).subset hit)⟩

def scan (keep : Bool) : List (Query (User m)) → Tick (List (Query (User m)))
  | [] => ⟨[],1⟩
  | y :: ys =>
    if endsAt s y then ⟨if keep then [y] else [],7⟩
    else
      let tail := scan keep ys
      ⟨y :: tail.value,tail.steps+7⟩

theorem scan_steps (keep : Bool) : (scan s keep xs).steps ≤ 7*xs.length+1 := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [scan,List.length_cons]
    split <;> dsimp only <;> omega

theorem scan_before : (scan s false xs).value = beforeRow s xs := by
  induction xs with
  | nil => rfl
  | cons r xs ih => cases eq : endsAt s r <;> simp [eq,scan,beforeRow,ih]

theorem scan_through : (scan s true xs).value = throughRow s xs := by
  induction xs with
  | nil => rfl
  | cons r xs ih => cases eq : endsAt s r <;> simp [eq,scan,throughRow,ih]

theorem before_prefix : beforeRow s xs <+: xs := by
  induction xs with
  | nil => exact List.prefix_rfl
  | cons r xs ih =>
    rw [beforeRow]
    split
    · exact ⟨_,rfl⟩
    · obtain ⟨t,p⟩ := ih
      exact ⟨t,congrArg (r :: ·) p⟩

def before : Slicer (m := m) (q := q) beforeRow :=
  ⟨fun j ↦ scan j false,scan_before,before_prefix⟩

def through : Slicer (m := m) (q := q) throughRow :=
  ⟨fun j ↦ scan j true,scan_through,through_prefix⟩

def price (q : Nat) := 7*(q+1)+1

theorem before_within : (before (m := m) (q := q)).Within (price q) :=
  fun j ys len _ ↦ (scan_steps j ys false).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 7 len) 1)

theorem through_within : (through (m := m) (q := q)).Within (price q) :=
  fun j ys len _ ↦ (scan_steps j ys true).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 7 len) 1)

theorem price_poly {q : Nat → Nat} (pq : PolyBound q) :
    PolyBound (fun z ↦ price (q z)) :=
  ((PolyBound.const 7).mul (pq.add (PolyBound.const 1))).add (PolyBound.const 1)

end Slicer

structure Scanner (D : ScanRows P n m q h B) where
  initial : Slot q → Bool → Fin B → Input P n m q h → User m → Tick Bool
  read : Slot q → Bool → Fin B → Input P n m q h → Slot q → List (Query (User m)) → Tick Bool
  initial_value : ∀ j b i v a, (initial j b i v a).value = D.initial j b i v a
  read_value : ∀ j b i v s xs, (read j b i v s xs).value = D.read j b i v s xs

structure Scanner.Within {D : ScanRows P n m q h B} (T : Scanner D) (u : Nat) : Prop where
  initial : ∀ j b i v a, (T.initial j b i v a).steps ≤ u
  read : ∀ j b i v s xs, xs.length ≤ q+1 → ViewBound xs (q+1) → (T.read j b i v s xs).steps ≤ u

structure Routine (D : Online m q B) where
  initial : Fin B → User m → Tick Bool
  read : Fin B → Slot q → List (Query (User m)) → Tick Bool
  initial_value : ∀ i a, (initial i a).value = D.initial i a
  read_value : ∀ i s xs, (read i s xs).value = D.read i s xs

structure Routine.Within {D : Online m q B} (T : Routine D) (u : Nat) : Prop where
  initial : ∀ i a, (T.initial i a).steps ≤ u
  read : ∀ i s xs, xs.length ≤ q+1 → ViewBound xs (q+1) → (T.read i s xs).steps ≤ u

namespace Routine

variable {D : Online m q B} (V : Routine D)

def scan : Scanner (P := P) (n := n) (h := h) D.scan where
  initial _ _ i _ := V.initial i
  read _ _ i _ := V.read i
  initial_value _ _ i _ := V.initial_value i
  read_value _ _ i _ := V.read_value i

theorem scan_within (fast : V.Within u) : (V.scan (P := P) (n := n) (h := h)).Within u :=
  ⟨fun _ _ i _ ↦ fast.initial i,fun _ _ i _ ↦ fast.read i⟩

end Routine

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Meter
