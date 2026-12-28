module

public import Proofs.BeeKEMVariants.D1.Vault.Actor

@[expose] public section

namespace BeeKEMVariants.Dynamic.Vault
open Replay Controller

variable {B : ℕ} {P S W A : Type}

variable (π : Primitive P S W) (M : Actor B P S W A)
  (q : Fin B) (s : Bool) (t : ℕ) (I : Fin B → W) (d : Lane B P S W)
  (u : ℕ) (J : Fin B → W) (e : Lane B P S W)

def word (role : Role) (x : W) := if role = .session then some x else none

structure Aligned : Prop where
  emit_eq : ∀ j a, emit π (M.role j) ((driver M t I).edge j a) j d =
    emit π (M.role j) ((driver M t I).edge j a) j e
  keys : ∀ j, available (driver M t I) d j = available (driver M u J) e j
  values : ∀ j ok, Compatible q s j
    (load t I j ok (word (M.role j) (d j).1.word))
    (load u J j ok (word (M.role j) (e j).1.word))

theorem consume_lock (i : Fin B) (a : State B W A) (h : used a.cells q s) :
    used (consumeAt π (driver M t I) d i a).value.cells q s :=
  Script.lock _ _ (h.put _ _)

variable {π M q s t I d u J e} {x y : Outcome B W A}

theorem Aligned.step (p : Aligned π M q s t I d u J e) (i : Fin B)
    (h : Along q s x y) :
    let a := consumeAt π (driver M t I) d i x.value
    let b := consumeAt π (driver M u J) e i y.value
    Along q s a b ∨ Block q s a b := by
  let left := emit π (M.role i) ((driver M t I).edge i x.value) i d
  let right := emit π (M.role i) ((driver M u J).edge i y.value) i e
  have eq : left = right := by
    refine (p.emit_eq i x.value).trans ?_
    exact congrArg (fun v ↦ emit π (M.role i)
      (fun r ↦ pointer M.role i r (M.request i v r)) i e) h.1
  let ordinary := word (M.role i) (d i).1.word
  let other := word (M.role i) (e i).1.word
  let a := put x.value.cells i (load t I i (M.live i x.value.app) ordinary)
  let b := put y.value.cells i (load u J i (M.live i y.value.app) other)
  have ok : Coupled q s a b := by
    unfold a b
    rw [h.1]
    exact h.2.2.put (p.values _ _)
  let f := ((M.consume i x.value.app left).execute a).run (available (driver M t I) d i)
  let g := ((M.consume i y.value.app right).execute b).run (available (driver M u J) e i)
  change Along q s f g ∨ Block q s f g
  unfold f g
  rw [p.keys i, eq, h.1]
  exact Script.agree _ _ ok

def phase (π : Primitive P S W) (M : Actor B P S W A) (t : ℕ) (I : Fin B → W)
    (d : Lane B P S W) (n : ℕ) :=
  prefixAt π (driver M t I) d n

theorem Aligned.compare (p : Aligned π M q s t I d u J e) (n : ℕ) :
    let a := phase π M t I d n
    let b := phase π M u J e n
    Along q s a b ∨ Block q s a b := by
  induction n with
  | zero => exact .inl ⟨rfl,rfl, fun _ ↦ trivial⟩
  | succ n ih =>
    unfold phase
    rw [prefixAt,prefixAt]
    split
    · rename_i h
      rcases ih with ok | bad
      · rcases p.step ⟨n,h⟩ ok with good | fail
        · exact .inl ⟨good.1,congrArg₂ (· ∪ ·) ok.2.1 good.2.1,good.2.2⟩
        exact .inr fail
      exact .inr ⟨consume_lock _ _ _ _ _ _ _ _ _ bad.1,
        consume_lock _ _ _ _ _ _ _ _ _ bad.2⟩
    exact ih

theorem persists {n m : ℕ} (h : n ≤ m)
    (yes : used (phase π M t I d n).value.cells q s) :
    used (phase π M t I d m).value.cells q s := by
  induction h with
  | refl => exact yes
  | step _ ih =>
    unfold phase
    rw [prefixAt]
    split
    · exact consume_lock _ _ _ _ _ _ _ _ _ ih
    exact ih

theorem Aligned.all (p : Aligned π M q s t I d u J e) :
    (∀ n ≤ B, Along q s (phase π M t I d n) (phase π M u J e n)) ∨
    Block q s (result M t I π d) (result M u J π e) := by
  by_cases h : Block q s (result M t I π d) (result M u J π e)
  · exact .inr h
  left
  intro n hn
  rcases p.compare n with good | bad
  · exact good
  exact (h ⟨persists hn bad.1,persists hn bad.2⟩).elim

end BeeKEMVariants.Dynamic.Vault
