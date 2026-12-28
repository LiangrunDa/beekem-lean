module

public import Proofs.BeeKEMVariants.D1.Machine.RingRead

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Ring

open Proofs.BeeKEM

variable {A : Type} {k n d i j : ℕ}

inductive Code (A R : Type) where
  | done (x : R)
  | header (cont : Header → Code A R)
  | change (h : Header) (next : Code A R)
  | load (i : ℕ) (cont : Option (ℕ × A) → Code A R)
  | clear (i : ℕ) (next : Code A R)
  | store (i : ℕ) (key : ℕ × A) (next : Code A R)

variable {R : Type}

structure Result (A R : Type) where
  state : State A
  value : R
  reads : ℕ
  writes : ℕ

def Result.rd (out : Result A R) := {out with reads := out.reads+1}
def Result.wr (out : Result A R) := {out with writes := out.writes+1}

def run : Code A R → State A → Result A R
  | .done x,s => ⟨s,x,0,0⟩
  | .header f,s => (run (f s.head) s).rd
  | .change h p,s => (run p {s with head := h}).wr
  | .load i f,s => (run (f (s.cells i)) s).rd
  | .clear i p,s => (run p {s with cells := Function.update s.cells i none}).wr
  | .store i key p,s =>
    (run p {s with cells := Function.update s.cells i (some key)}).wr

inductive Runs (k : ℕ) : Code A R → State A → State A → R → ℕ → ℕ → Prop where
  | done {s x r w} : Runs k (.done x) s s x r w
  | header {s t x r w} {f : Header → Code A R} (rest : Runs k (f s.head) s t x r w) :
      Runs k (.header f) s t x (r+1) w
  | change {s t x r w p} (rest : Runs k p {s with head := s.head.inc k} t x r w) :
      Runs k (.change (s.head.inc k) p) s t x r (w+1)
  | load {s t x r w} {i : ℕ} {f : Option (ℕ × A) → Code A R} (inside : i < s.head.width k)
      (rest : Runs k (f (s.cells i)) s t x r w) :
      Runs k (.load i f) s t x (r+1) w
  | clear {s t x r w key p} {i : ℕ} (inside : i < s.head.width k)
      (occupied : s.cells i = some key)
      (rest : Runs k p {s with cells := Function.update s.cells i none} t x r w) :
      Runs k (.clear i p) s t x r (w+1)
  | store {s t x r w key p} {i : ℕ} (inside : i < s.head.width k) (erased : s.cells i = none)
      (rest : Runs k p {s with cells := Function.update s.cells i (some key)} t x r w) :
      Runs k (.store i key p) s t x r (w+1)

variable {s t : State A} {p : Code A R} {x : R} {r w : ℕ} {xs : List A}

theorem Runs.correct (ok : Runs k p s t x r w) :
    (run p s).state = t ∧ (run p s).value = x ∧ (run p s).reads ≤ r ∧
      (run p s).writes ≤ w := by
  induction ok with
  | done => exact ⟨rfl,rfl,Nat.zero_le _,Nat.zero_le _⟩
  | header _ ih | load _ _ ih =>
    simp only [run,Result.rd]
    exact ⟨ih.1,ih.2.1,Nat.succ_le_succ ih.2.2.1,ih.2.2.2⟩
  | change _ ih | clear _ _ _ ih | store _ _ _ ih =>
    simp only [run,Result.wr]
    exact ⟨ih.1,ih.2.1,ih.2.2.1,Nat.succ_le_succ ih.2.2.2⟩

def register (k : ℕ) (v : A) : Code A Unit :=
  .header fun h ↦
    let finish := Code.change (h.inc k)
    if k = 0 then finish (.done ())
    else
      let save := finish (.store h.cursor (h.count,v) (.done ()))
      if k ≤ h.count then .clear h.cursor save else save

theorem Valid.register_cost (ok : Valid k s xs) (v : A) :
    Runs k (register k v) s (push k s v) () 1
      (if k = 0 then 1 else if k ≤ s.head.count then 3 else 2) := by
  apply Runs.header
  by_cases zero : k = 0
  · simp only [zero,push,ite_true]
    exact .change .done
  have pos := Nat.pos_of_ne_zero zero
  have legal := ok.shape.inside pos
  by_cases full : k ≤ s.head.count
  · obtain ⟨old,live,_⟩ := ok.clear_oldest pos full
    have oldBound : s.head.cursor < s.head.width k := by
      rcases legal.2 with bad|good
      · exact (full.not_gt bad.1).elim
      · exact good.2
    simp only [push,wipe,zero,full,pos,and_self,ite_false,ite_true]
    exact .clear oldBound live (.change (s := {s with cells := Function.update s.cells s.head.cursor none})
      (.store legal.1 (Function.update_self ..) .done))
  · have unused : s.cells s.head.cursor = none := by
      apply ok.outside
      rw [ok.shape.2.1 (lt_of_not_ge full),Header.width]
      exact min_le_left _ _
    simp only [push,wipe,zero,full,and_false,ite_false]
    exact .change (.store legal.1 unused .done)

def seek (k : ℕ) (h : Header) (q : Pointer) : Code A (Option A) :=
  if fresh k h q.serial ∧ q.slot < h.width k then
    .load q.slot fun entry ↦
      .done (entry.bind fun a ↦ if a.1 = q.serial then some a.2 else none)
  else .done none

def pointerCode (k : ℕ) (q : Pointer) : Code A (Option A) :=
  .header fun h ↦ seek k h q

def fetchCode (k j : ℕ) : Code A (Option A) :=
  .header fun h ↦ seek k h ⟨j,h.slot k (h.count-1-j)⟩

def ageCode (k d : ℕ) : Code A (Option A) :=
  .header fun h ↦
    if d < h.width k then
      let j := h.count - 1 - d
      seek k h ⟨j,h.slot k (h.count-1-j)⟩
    else .done none

theorem seek_cost (k : ℕ) (s : State A) (q : Pointer) :
    Runs k (seek k s.head q) s s (deref k s q) 1 0 := by
  unfold seek deref
  split
  · rename_i h
    exact .load h.2 .done
  exact .done

theorem pointer_cost (k : ℕ) (s : State A) (q : Pointer) :
    Runs k (pointerCode k q) s s (deref k s q) 2 0 :=
  .header (seek_cost ..)

theorem fetch_cost (k : ℕ) (s : State A) (j : ℕ) :
    Runs k (fetchCode k j) s s (fetch k s j) 2 0 :=
  .header (seek_cost ..)

theorem age_cost (k : ℕ) (s : State A) (d : ℕ) :
    Runs k (ageCode k d) s s (byAge k s d) 2 0 := by
  apply Runs.header
  unfold byAge
  split
  · exact seek_cost k s _
  exact .done

inductive Exported (k : ℕ) (s : State A) : ℕ → List A → ℕ → Prop where
  | nil {d : ℕ} : Exported k s d [] 0
  | cons {d : ℕ} {v vs r}
      (head : Runs k (ageCode k d) s s (some v) 2 0)
      (tail : Exported k s (d+1) vs r) :
      Exported k s d (v::vs) (2+r)

theorem Valid.export_cost (ok : Valid k s xs) (d n : ℕ) (eq : d+n = (xs.take k).length) :
    Exported k s d (exportFrom k s d n) (2*n) := by
  induction n generalizing d with
  | zero => exact .nil
  | succ n ih =>
    have lt : d < (xs.take k).length := by omega
    have access := age_cost k s d
    rw [ok.byAge_eq,List.getElem?_eq_getElem lt] at access
    rw [exportFrom,ok.byAge_eq,List.getElem?_eq_getElem lt,show 2*(n+1) = 2+2*n by omega]
    exact .cons access (ih _ (by omega))

theorem Valid.snapshot_cost (ok : Valid k s xs) :
    Exported k s 0 (snapshot k s) (2*(snapshot k s).length) := by
  have eq : (snapshot k s).length = s.head.width k := by
    rw [ok.snapshot_eq,Header.width,ok.length,List.length_take,min_comm]
  rw [eq]
  exact ok.export_cost _ _ (by simp [Header.width,ok.length,min_comm])

end BeeKEMVariants.Dynamic.D1Ring
