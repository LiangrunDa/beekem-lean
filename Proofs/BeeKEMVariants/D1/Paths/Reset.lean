module

public import Proofs.BeeKEMVariants.D1.Paths.Path

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Reset

variable {α : Type} {x : α} {xs : List α}

def drain : List α → List α → ℕ → List α × ℕ
  | [],ys,t => (ys,t)
  | a::as,ys,t => drain as (a::ys) (t+1)

theorem drain_eq (as bs : List α) (t : ℕ) :
    drain as bs t = (as.reverse ++ bs,t+as.length) := by
  induction as generalizing bs t with
  | nil => simp [drain]
  | cons a as ih =>
    rw [drain,ih]
    simp [Nat.add_comm,Nat.add_left_comm]

structure Queue (α : Type) where
  front : List α
  back : List α
  moved : ℕ

variable {q : Queue α}

def Queue.items (q : Queue α) := q.front ++ q.back.reverse

def Queue.potential (q : Queue α) := q.moved + q.back.length

def Queue.push (q : Queue α) (x : α) : Queue α := {q with back := x::q.back}

def Queue.pop (q : Queue α) (fallback : α) : α × Queue α :=
  match q.front with
  | a::as => (a,⟨as,q.back,q.moved⟩)
  | [] =>
    let p := drain q.back [] q.moved
    (p.1.headD fallback,⟨p.1.tail,[],p.2⟩)

theorem push_items (q : Queue α) (x : α) :
    (q.push x).items = q.items ++ [x] := by simp [Queue.push,Queue.items]

theorem push_potential (q : Queue α) (x : α) :
    (q.push x).potential = q.potential + 1 := by
  simp [Queue.push,Queue.potential,Nat.add_assoc]

theorem pop_spec (d : α) (h : q.items = x::xs) :
    (q.pop d).1 = x ∧ (q.pop d).2.items = xs ∧ (q.pop d).2.potential = q.potential := by
  rcases q with ⟨_ | ⟨a,as⟩,b,m⟩
  · simp [Queue.items] at h
    simp [Queue.pop,drain_eq,h,Queue.items,Queue.potential]
  simp [Queue.items] at h
  simp [Queue.pop,Queue.items,Queue.potential,h.1,h.2]

theorem pop_last (d : α) (h : q.items = [x]) :
    (q.pop d).1 = x ∧ (q.pop d).2.moved = q.potential := by
  obtain ⟨e,empty,eq⟩ := pop_spec d h
  have nil : (q.pop d).2.back = [] := by
    simp [Queue.items] at empty
    exact empty.2
  exact ⟨e,by rw [← eq,Queue.potential,nil]; simp⟩

def block (t : ℕ → α) (i : ℕ) : ℕ → List α
  | 0 => []
  | k+1 => t (i+k) :: block t i k

theorem block_snoc (t : ℕ → α) (i k : ℕ) :
    block t i (k+1) = block t (i+1) k ++ [t i] := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    rw [block,ih]
    simp only [block,List.cons_append,show i+(k+1)=i+1+k by omega]

theorem block_step (t : ℕ → α) (k : ℕ) :
    block t (k+2) (k+2) =
      t (2*(k+1)+1) :: t (2*(k+1)) :: block t (k+2) k := by
  simp only [block,show k+2+(k+1) = 2*(k+1)+1 by omega,
    show k+2+k = 2*(k+1) by omega]

end BeeKEMVariants.Dynamic.D1Reset
