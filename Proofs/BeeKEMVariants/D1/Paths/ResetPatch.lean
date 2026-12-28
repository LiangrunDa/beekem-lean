module

public import Proofs.BeeKEMVariants.D1.Paths.ResetSupport

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Reset
open D1Pool

variable {U V : Type} [DecidableEq U] {n : ℕ} {s : State U V}

def put (s : State U V) (x : U) : Option V → State U V
  | none => erase s x
  | some v => add (erase s x) x v

def putCode (x : U) : Option V → Op U V Unit
  | none => .seq (eraseCode x) (.done ())
  | some v => .seq (eraseCode x) (addCode x v)

theorem put_ok (ok : Valid s n) (x : U) (v : Option V) :
    (∃ m ≤ n+1, Valid (put s x v) m) ∧
    (put s x v).h.cap ≤ max s.h.cap (n+1) ∧
    Runs (putCode x v) s (put s x v) () 4 6 ∧
    ∀ y, read (put s x v) y = if y = x then v else read s y := by
  have good := ok.erase_ok x
  have gone : locate (erase s x) x = none :=
    (good.locate_none x).mpr (by rw [read_erase ok,ite_eq_left rfl])
  cases v with
  | none =>
    refine ⟨⟨_,?_,good⟩,?_,?_,fun y ↦ read_erase ok x y⟩
    · split <;> omega
    · rw [put,erase_cap]
      exact le_max_left _ _
    exact .seq (erase_cost ok x) (Runs.done (r := 2) (w := 3))
  | some v =>
    refine ⟨⟨_,?_,good.add_ok gone v⟩,?_,
      .seq (erase_cost ok x) (add_cost good x v),?_⟩
    · split <;> omega
    · rw [put,good.add_cap,erase_cap]
      split <;> omega
    intro y
    rw [put,read_add good,read_erase ok]
    by_cases h : y = x <;> simp [h]

def applyRows (s : State U V) : List (U × Option V) → State U V
  | [] => s
  | (x,v)::rest => put (applyRows s rest) x v

def applyCode : List (U × Option V) → Op U V Unit
  | [] => .done ()
  | (x,v)::rest => .seq (applyCode rest) (putCode x v)

structure Patched (s : State U V) (n : ℕ) (xs : List (U × Option V)) : Prop where
  valid : ∃ m ≤ n+xs.length, Valid (applyRows s xs) m
  capacity : (applyRows s xs).h.cap ≤ max s.h.cap (n+xs.length)
  program : Runs (applyCode xs) s (applyRows s xs) () (4*xs.length) (6*xs.length)
  exactRead : ∀ x, read (applyRows s xs) x = (xs.lookup x).getD (read s x)

theorem patch_ok (ok : Valid s n) (xs : List (U × Option V)) : Patched s n xs := by
  induction xs with
  | nil => exact ⟨⟨n,le_rfl,ok⟩,le_max_left _ _,.done,fun _ ↦ rfl⟩
  | cons e xs ih =>
    obtain ⟨x,v⟩ := e
    obtain ⟨m,le,valid⟩ := ih.valid
    obtain ⟨⟨k,small,good⟩,cap,run,reads⟩ := put_ok valid x v
    refine ⟨⟨k,?_,good⟩,?_,?_,?_⟩
    · rw [List.length_cons]
      omega
    · have prev := ih.capacity
      rw [applyRows,List.length_cons]
      omega
    · rw [applyCode,applyRows,List.length_cons,Nat.mul_succ,Nat.mul_succ]
      exact .seq ih.program run
    intro y
    rw [applyRows,reads,ih.exactRead]
    by_cases e : y = x
    · subst y
      simp
    simp [List.lookup_cons,beq_eq_false_iff_ne.mpr e,e]

end BeeKEMVariants.Dynamic.D1Reset
