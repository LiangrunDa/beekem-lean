module

public import Proofs.BeeKEM.Security.CommonPackLabelWords
public import Proofs.BeeKEM.Security.CommonPackCostRules

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling.Cache

open Cost (Tick ViewBound someOf someOf_true someOf_steps scanBound scan_poly)
open Pack.Meter (Routine)

variable {α : Type} {m q B p n W : Nat}

def pairing (eq : α → α → Tick Bool) : List α → List α → Tick Bool
  | [],[] => ⟨true,2⟩
  | x::xs,y::ys =>
    let head := eq x y
    let tail := pairing eq xs ys
    ⟨head.value && tail.value, head.steps + tail.steps + 4⟩
  | _,_ => ⟨false,2⟩

def pairPrice (n p : Nat) := n*(p+4)+2

theorem pairing_iff {eq : α → α → Tick Bool} (ok : ∀ a b, (eq a b).value = true ↔ a = b)
    (xs ys : List α) : (pairing eq xs ys).value = true ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [pairing]
  | cons x xs ih => cases ys <;> simp [pairing,ok,ih]

theorem pairing_steps {eq : α → α → Tick Bool} {xs : List α} (ys : List α)
    (len : xs.length ≤ n) (each : ∀ x ∈ xs, ∀ y, (eq x y).steps ≤ p) :
    (pairing eq xs ys).steps ≤ pairPrice n p := by
  apply le_trans _ (Nat.add_le_add_right (Nat.mul_le_mul_right (p+4) len) 2)
  clear len
  induction xs generalizing ys with
  | nil => cases ys <;> simp [pairing]
  | cons x xs ih =>
    cases ys with
    | nil => exact Nat.le_add_left _ _
    | cons y ys =>
      have head := each x (by simp) y
      have tail := ih ys (fun z hz ↦ each z (List.mem_cons_of_mem _ hz))
      simp only [pairing,List.length_cons,Nat.succ_mul]
      omega

def views (s t : View) : Tick Bool :=
  pairing (fun i j ↦ ⟨decide (i = j),1⟩) (s.sort (· ≤ ·)) (t.sort (· ≤ ·))

theorem views_iff (s t : View) : (views s t).value = true ↔ s = t := by
  rw [views,pairing_iff (fun a b ↦ decide_eq_true_iff)]
  exact ⟨fun eq ↦ by simpa using congrArg List.toFinset eq, by rintro rfl; rfl⟩

theorem views_steps {s : View} (t : View) (bound : s.card ≤ n) :
    (views s t).steps ≤ pairPrice n 1 :=
  pairing_steps _ (by simpa using bound) (fun _ _ _ ↦ le_rfl)

def query (x y : Query (User m)) : Tick Bool :=
  match x,y with
  | .compromise a s, .compromise b t =>
    let eq := views s t
    ⟨decide (a = b) && eq.value, eq.steps + 12⟩
  | _,_ => ⟨sameQuery x y,12⟩

theorem query_iff (x y : Query (User m)) : (query x y).value = true ↔ x = y := by
  unfold query
  split
  · simp only [Bool.and_eq_true,decide_eq_true_eq,views_iff,Query.compromise.injEq]
  exact sameQuery_iff x y

def queryPrice (n : Nat) := pairPrice n 1 + 12

theorem query_steps {xs : List (Query (User m))} (limits : ViewBound xs n)
    (x : Query (User m)) (mem : x ∈ xs) (y : Query (User m)) :
    (query x y).steps ≤ queryPrice n := by
  unfold query
  split
  · rename_i a s b t
    exact Nat.add_le_add_right (views_steps t (limits a s mem)) 12
  exact Nat.le_add_left _ _

variable (C : Cache m q B)

def lookup (i : Fin B) (j : Slot q) (xs : List (Query (User m))) : Tick Bool :=
  let result := someOf C.words[j.val][i.val] (pairing query xs)
  ⟨result.value,result.steps+5⟩

theorem lookup_value (i : Fin B) (j : Slot q) (xs : List (Query (User m))) :
    (C.lookup i j xs).value = C.online.read i j xs := by
  rw [Bool.eq_iff_iff,C.read_iff_mem]
  simp only [lookup,someOf_true,pairing_iff query_iff]
  exact ⟨fun ⟨_,mem,e⟩ ↦ e.symm ▸ mem,fun mem ↦ ⟨xs,mem,rfl⟩⟩

def routine : Routine C.online where
  initial i u := ⟨C.initial[i.val][u.val],4⟩
  read := C.lookup
  initial_value _ _ := rfl
  read_value := C.lookup_value

def price (q W : Nat) := scanBound W (pairPrice (q+1) (queryPrice (q+1))) + 5

def Width (W : Nat) : Prop := ∀ s : Slot q, ∀ i : Fin B, C.words[s.val][i.val].length ≤ W

theorem within (bound : C.Width W) : C.routine.Within (price q W) := by
  constructor
  · intro _ _
    exact le_trans (show 4 ≤ 5 from by decide) (Nat.le_add_left _ _)
  intro i j xs len limits
  exact Nat.add_le_add_right (someOf_steps (bound j i) fun ys _ ↦
    pairing_steps ys len (query_steps limits)) 5

theorem pairPrice_poly {n p : Nat → Nat} (pn : PolyBound n) (pp : PolyBound p) :
    PolyBound (fun z ↦ pairPrice (n z) (p z)) :=
  (pn.mul (pp.add (PolyBound.const 4))).add (PolyBound.const 2)

theorem price_poly {q W : Nat → Nat} (pq : PolyBound q) (pw : PolyBound W) :
    PolyBound (fun z ↦ price (q z) (W z)) :=
  let one := PolyBound.const 1
  let size := pq.add one
  let field := (pairPrice_poly size one).add (PolyBound.const 12)
  (scan_poly pw (pairPrice_poly size field)).add (PolyBound.const 5)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling.Cache
