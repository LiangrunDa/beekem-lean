module

public import Proofs.BeeKEMVariants.D1.Controller.Projection

/-! A single bottom-up table, one slot at a time. A path may point to
any earlier slot in the same atomic packet or a much older packet. -/

@[expose] public section

namespace BeeKEMVariants.Dynamic.Controller
open Replay

variable {B : ℕ} {β : Type} (T : Tree B β) (d : Env B β)
abbrev Sets (B : ℕ) := Fin B → Finset (Fin B)

def gather (S : Sets B) : Child B → Finset (Fin B)
  | .skip => ∅
  | .leaf q => {q}
  | .fork a => S a

def table : ℕ → Sets B
  | 0 => fun _ ↦ ∅
  | n+1 =>
    let h := table n
    if p : n < B then
      let b : Fin B := ⟨n,p⟩
      Function.update h b (gather h (T.edge false b d) ∪ gather h (T.edge true b d))
    else h

variable {T d} {n : ℕ} {b q : Fin B}

private theorem gather_iff (ord : Ordered T) (S : Sets B)
    (prev : ∀ a < b, q ∈ S a ↔ Uses T d q a) (r : Bool) :
    q ∈ gather S (T.edge r b d) ↔
    T.edge r b d = .leaf q ∨ ∃ a, T.edge r b d = .fork a ∧ Uses T d q a := by
  cases h : T.edge r b d with
  | skip => simp [gather]
  | leaf a => simp [gather,eq_comm]
  | fork a => simp [gather,prev a (ord.2 _ _ _ _ h)]

theorem table_iff (ord : Ordered T) (hb : b.val < n) :
    q ∈ table T d n b ↔ Uses T d q b := by
  induction n generalizing b with
  | zero => omega
  | succ n ih =>
    by_cases eq : b.val = n
    · subst n
      simp only [table,b.isLt,↓reduceDIte,Fin.eta,Function.update_self,Finset.mem_union]
      simp only [gather_iff ord _ (fun _ h ↦ ih h)]
      constructor
      · rintro ((l|⟨a,l,v⟩)|(r|⟨a,r,v⟩))
        · exact .base l
        · exact .link l v
        · exact .base r
        · exact .link r v
      intro h
      cases h with
      | @base _ r e => cases r <;> simp [e]
      | @link _ r a e v => cases r <;> simp [e,v]
    rw [table]
    dsimp only
    split
    · rw [Function.update_of_ne (Fin.ne_of_val_ne eq)]
      exact ih (by omega)
    exact ih (by omega)

def deps (T : Tree B β) (d : Env B β) (b : Fin B) := table T d B b

theorem deps_iff (ord : Ordered T) : q ∈ deps T d b ↔ Uses T d q b :=
  table_iff ord b.isLt

theorem deps_agree {e : Env B β} (ord : Ordered T) (h : Agree T d e b) :
    deps T d b = deps T e b := by
  ext q
  rw [deps_iff ord,deps_iff ord]
  exact ⟨fun u ↦ u.move ord h,fun u ↦ u.move ord (fun i hi r ↦ (h i hi r).symm)⟩

end BeeKEMVariants.Dynamic.Controller
