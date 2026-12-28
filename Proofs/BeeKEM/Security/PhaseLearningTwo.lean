module

public import Mathlib.Data.List.FinRange

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Two

abbrev Table (n : Nat) := Vector (Vector (Option Bool) n) n

variable {n d : Nat} {edge : Fin n → Fin n → Bool}

def mark (T : Table n) (a b : Fin n) := T[a.val][b.val]

def initial (edge : Fin n → Fin n → Bool) (a b : Fin n) : Option Bool :=
  if a = b then some false else if edge a b then some true else none

def merge : Option Bool → Option Bool → Option Bool → Option Bool
  | some x,_,_ => some x
  | none,some l,some r => some (l ^^ r)
  | _,_,_ => none

def via (T : Table n) (i a b : Fin n) : Option Bool :=
  merge (mark T a b) (mark T a i) (mark T i b)

def build (edge : Fin n → Fin n → Bool) : Nat → Table n
  | 0 => Vector.ofFn fun a ↦ Vector.ofFn (initial edge a)
  | k+1 =>
    let prev := build edge k
    if h : k < n then Vector.ofFn fun a ↦ Vector.ofFn (via prev ⟨k,h⟩ a) else prev

def search (T : Table n) (b : Fin n) : Option (Fin n) :=
  (List.finRange n).find? fun a ↦ (mark T a b).isSome

def bit (T : Table n) (v : Fin n) : Fin 2 :=
  let a := (search T v).getD v
  if (mark T a v).getD false then 1 else 0

def color (n : Nat) (edge : Fin n → Fin n → Bool) : Fin n → Fin 2 :=
  let T := build edge n
  bit T

theorem mark_zero (a b : Fin n) : mark (build edge 0) a b = initial edge a b := by
  simp [mark,build]

theorem mark_succ (h : d < n) (a b : Fin n) :
    mark (build edge (d+1)) a b = via (build edge d) ⟨d,h⟩ a b := by
  simp [build,h,mark]

theorem merge_hit (x y z : Option Bool) : (merge x y z).isSome = true ↔
    x.isSome = true ∨ y.isSome = true ∧ z.isSome = true := by
  cases x <;> cases y <;> cases z <;> simp [merge]

def Hit (edge : Fin n → Fin n → Bool) (d : Nat) (a b : Fin n) : Prop :=
  (mark (build edge d) a b).isSome = true

theorem hit_succ (h : d < n) (a b : Fin n) :
    Hit edge (d+1) a b ↔ Hit edge d a b ∨ Hit edge d a ⟨d,h⟩ ∧ Hit edge d ⟨d,h⟩ b := by
  unfold Hit
  rw [mark_succ h,via,merge_hit]

theorem direct (d : Nat) (cap : d ≤ n) (a b : Fin n)
    (base : a = b ∨ edge a b = true) : Hit edge d a b := by
  induction d with
  | zero =>
    unfold Hit
    rw [mark_zero,initial]
    split
    · rfl
    next ne => simp [base.resolve_left ne]
  | succ d ih => exact (hit_succ cap a b).mpr (.inl (ih (by omega)))

theorem extend {a b c : Fin n} (step : edge b c = true) (cap : d ≤ n) (past : b.val < d)
    (hit : Hit edge d a b) : Hit edge d a c := by
  induction d generalizing a with
  | zero => omega
  | succ d ih =>
    let i : Fin n := ⟨d,cap⟩
    have seen := (hit_succ cap a b).mp hit
    apply (hit_succ cap a c).mpr
    have earlier : d ≤ n := by omega
    by_cases eq : b = i
    · subst b
      exact .inr ⟨seen.elim id And.left,direct d earlier _ _ (.inr step)⟩
    have lt : b.val < d := by
      have ne : b.val ≠ d := fun e ↦ eq (Fin.ext e)
      omega
    rcases seen with low | ⟨left,right⟩
    · exact .inl (ih earlier lt low)
    exact .inr ⟨left,ih earlier lt right⟩

theorem same_roots (symm : ∀ a b, edge a b = edge b a)
    {a b : Fin n} (e : edge a b = true) :
    search (build edge n) a = search (build edge n) b := by
  have rev : edge b a = true := (symm b a).trans e
  apply congrArg (fun f ↦ (List.finRange n).find? f)
  funext u
  exact Bool.eq_iff_iff.mpr ⟨extend e le_rfl a.isLt,extend rev le_rfl b.isLt⟩

theorem found (edge : Fin n → Fin n → Bool) (a : Fin n) :
    ∃ r, search (build edge n) a = some r := by
  cases h : search (build edge n) a with
  | some r => exact ⟨r,rfl⟩
  | none =>
    have miss := List.find?_eq_none.mp h a (List.mem_finRange a)
    exact (miss (direct n le_rfl a a (.inl rfl))).elim

def Correct (x : Option Bool) (a b : Fin 2) : Prop :=
  x = none ∨ x = some (decide (a ≠ b))

theorem parity (a i b : Fin 2) :
    (decide (a ≠ i) ^^ decide (i ≠ b)) = decide (a ≠ b) := by
  have small (z : Fin 2) : z = 0 ∨ z = 1 := by omega
  rcases small a with rfl | rfl <;> rcases small i with rfl | rfl <;>
    rcases small b with rfl | rfl <;> rfl

theorem compose {x y z : Option Bool} {a i b : Fin 2}
    (old : Correct x a b) (left : Correct y a i) (right : Correct z i b) :
    Correct (merge x y z) a b := by
  rcases old with rfl | rfl
  · rcases left with rfl | rfl
    · exact .inl rfl
    rcases right with rfl | rfl
    · exact .inl rfl
    exact .inr (congrArg some (parity a i b))
  exact .inr rfl

theorem invariant {c : Fin n → Fin 2} (ok : ∀ a b, edge a b = true → c a ≠ c b)
    (d : Nat) (cap : d ≤ n) (a b : Fin n) :
    Correct (mark (build edge d) a b) (c a) (c b) := by
  induction d generalizing a b with
  | zero =>
    rw [mark_zero,initial]
    split
    next eq => exact .inr (by simp [eq])
    split
    next e => exact .inr (by simp [ok _ _ e])
    exact .inl rfl
  | succ d ih =>
    rw [mark_succ cap,via]
    have h : d ≤ n := by omega
    exact compose (ih h a b) (ih h _ _) (ih h _ _)

theorem color_eq {c : Fin n → Fin 2} (ok : ∀ a b, edge a b = true → c a ≠ c b)
    {a r : Fin n} (root : search (build edge n) a = some r) :
    color n edge a = if c r ≠ c a then 1 else 0 := by
  have hit := List.find?_some root
  have same := (invariant ok n le_rfl r a).resolve_left
    (Option.isSome_iff_ne_none.mp hit)
  simp [color,bit,root,same]

theorem proper {n : Nat} {edge : Fin n → Fin n → Bool}
    (symm : ∀ a b, edge a b = edge b a)
    (existsC : ∃ c : Fin n → Fin 2, ∀ a b, edge a b = true → c a ≠ c b) :
    ∀ a b, edge a b = true → color n edge a ≠ color n edge b := by
  obtain ⟨c,ok⟩ := existsC
  intro a b e
  obtain ⟨r,foundA⟩ := found edge a
  have foundB := (same_roots symm e).symm.trans foundA
  rw [color_eq ok foundA,color_eq ok foundB]
  have ne := ok a b e
  split <;> split <;> omega

def verify (edge : Fin n → Fin n → Bool) (c : Fin n → Fin 2) : Bool :=
  (List.finRange n).all fun a ↦ (List.finRange n).all fun b ↦ !edge a b || decide (c a ≠ c b)

theorem verify_iff (c : Fin n → Fin 2) :
    verify edge c = true ↔ ∀ a b, edge a b = true → c a ≠ c b := by
  simp only [verify,List.all_eq_true,List.mem_finRange,true_implies,Bool.or_eq_true,
    Bool.not_eq_true',decide_eq_true_eq]
  refine forall_congr' fun a ↦ forall_congr' fun b ↦ ?_
  cases edge a b <;> simp

theorem exists_iff (symm : ∀ a b, edge a b = edge b a) :
    verify edge (color n edge) = true ↔
      ∃ c : Fin n → Fin 2, ∀ a b, edge a b = true → c a ≠ c b := by
  rw [verify_iff]
  exact ⟨fun ok ↦ ⟨_,ok⟩,proper symm⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Two
