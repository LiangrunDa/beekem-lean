module

public import Proofs.BeeKEM.Security.PhaseCostCyclesStart

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Cycles.Meter

open IdealSecret
open Cost (Tick)
open Wide.Select.Meter (Actor)

open Growing

structure Engine (σ : Type) (choose : Bool → Rounds) where
  start : Tick σ
  next : σ → Bool → Tick (Bool ⊕ Nat × σ)
  view : σ → Bool → Rounds
  first : view start.value = choose
  proceeds : ∀ s v, view s v = match (next s v).value with
    | .inl b => Rounds.done b
    | .inr (r,t) => Rounds.again r (view t)

inductive Cursor (U σ : Type) where
  | done (guess : Bool)
  | run (wait : Nat) (head : Request U) (tail : List (Request U))
      (d : Nat) (s : σ) (bit : Bool)

variable {P : Suite} {n u q : Nat} {U σ : Type} {choose : Bool → Rounds}
    (E : Engine σ choose) (a b : U) (xs : List U)

def Engine.Within (u : Nat) := E.start.steps ≤ u ∧ ∀ s v, (E.next s v).steps ≤ u

def advance (s : σ) (d : Nat) (v : Bool) : Tick (Cursor U σ) :=
  let t := E.next s v
  match t.value with
  | .inl z => ⟨.done z,t.steps+3⟩
  | .inr (r,x) => ⟨.run r (.compromise a) (request a (d+r)) (d+r+1) x false,t.steps+11⟩

def load (s : σ) (d : Nat) (v : Bool) : List (Request U) → Tick (Cursor U σ)
  | [] => advance E a s d v
  | x :: ys => ⟨.run 0 x ys d s v,4⟩

def beginWith : Tick (Cursor U σ) :=
  let rs := opening a b xs
  let t := load E a E.start.value rs.value.2 false rs.value.1
  ⟨t.value,rs.steps+E.start.steps+t.steps+6⟩

def move : Cursor U σ → Tick (Bool ⊕ Request U)
  | .done z => ⟨.inl z,2⟩
  | .run 0 x _ _ _ _ => ⟨.inr x,3⟩
  | .run (_+1) _ _ _ _ _ => ⟨.inr (.update a),4⟩

def resume : Cursor U σ → Answer U P (n+1) → Tick (Cursor U σ)
  | .done z, _ => ⟨.done z,2⟩
  | .run 0 _ rs d s v, y =>
    let t := load E a s d (mix v y) rs
    ⟨t.value,t.steps+8⟩
  | .run (r+1) x rs d s v, y => ⟨.run r x rs d s (mix v y),9⟩

def machine : Actor U (Answer U P (n+1)) (Cursor U σ) where
  boot _ := beginWith E a b xs
  move := move a
  resume := resume E a

def planned : Cursor U σ → Play U P (n+1)
  | .done z => .stop z
  | .run r x ys d s v =>
    walk (fun t ↦ continueAt a (E.view s t) d) (steps a r ++ x :: ys) v

theorem advance_value (s : σ) (d : Nat) (v : Bool) :
    planned (P := P) (n := n) E a (advance E a s d v).value =
      continueAt a (E.view s v) d := by
  rw [E.proceeds]
  simp only [advance]
  cases (E.next s v).value with
  | inl z => rfl
  | inr w =>
    rcases w with ⟨r,t⟩
    simp only [continueAt,planned,block,List.append_assoc,List.singleton_append]

theorem load_value (s : σ) (d : Nat) (v : Bool) (rs : List (Request U)) :
    planned (P := P) (n := n) E a (load E a s d v rs).value =
      walk (fun t ↦ continueAt a (E.view s t) d) rs v := by
  cases rs with
  | nil => exact advance_value E a s d v
  | cons => rfl

theorem beginWith_value (y : Answer U P (n+1)) :
    planned E a (beginWith E a b xs).value = actor a b xs choose y := by
  simp only [beginWith,opening_value,load_value,E.first,actor]

theorem unfold_plan (s : Cursor U σ) :
    planned (P := P) (n := n) E a s = match (move a s).value with
      | .inl z => .stop z
      | .inr r => .ask r fun y ↦ planned E a (resume E a s y).value := by
  cases s with
  | done => rfl
  | run r x ys d s v =>
    cases r with
    | zero =>
      simp only [move,resume,load_value]
      rfl
    | succ r =>
      simp only [planned,move,resume,steps,List.replicate_succ,List.cons_append,walk]

theorem compile (fuel : Nat) (s : Cursor U σ)
    (short : (planned (P := P) (n := n) E a s).Within fuel) :
    (machine (P := P) (n := n) E a b xs).compile fuel s = planned E a s := by
  induction fuel generalizing s with
  | zero =>
    rw [unfold_plan] at short ⊢
    simp only [Actor.compile,machine]
    cases eq : (move a s).value with
    | inl => rfl
    | inr => rw [eq] at short; exact False.elim short
  | succ fuel ih =>
    rw [unfold_plan] at short ⊢
    simp only [Actor.compile,machine]
    cases eq : (move a s).value with
    | inl => rfl
    | inr r =>
      rw [eq] at short
      exact congrArg (Strategy.ask r) (funext fun y ↦ ih _ (short y))

theorem player (limit : budget xs.length choose ≤ q) :
    (machine (P := P) (n := n) E a b xs).player q = actor a b xs choose := by
  funext y
  rw [Actor.player,compile]
  · exact beginWith_value E a b xs y
  · change (planned E a (beginWith E a b xs).value).Within q
    rw [beginWith_value E a b xs y]
    exact (query_bound a b xs choose).mono limit y

theorem advance_steps (cheap : E.Within u) (s : σ) (d : Nat) (v : Bool) :
    (advance E a s d v).steps ≤ u+11 := by
  have h := cheap.2 s v
  simp only [advance]
  split
  · exact Nat.add_le_add h (by decide : 3 ≤ 11)
  · exact Nat.add_le_add_right h _

theorem load_steps (cheap : E.Within u) (s : σ) (d : Nat) (v : Bool)
    (rs : List (Request U)) : (load E a s d v rs).steps ≤ u+11 := by
  cases rs
  · exact advance_steps E a cheap s d v
  · change 4 ≤ u+11
    omega

theorem resume_steps (cheap : E.Within u) (s : Cursor U σ) (y : Answer U P (n+1)) :
    (resume E a s y).steps ≤ u+19 := by
  cases s with
  | done =>
    change 2 ≤ u+19
    omega
  | run r x ys d s v =>
    cases r
    · exact Nat.add_le_add_right (load_steps E a cheap s d (mix v y) ys) 8
    · change 9 ≤ u+19
      omega

def price (l u : Nat) := cost l+u+(u+11)+8

theorem within (cheap : E.Within u) :
    (machine (P := P) (n := n) E a b xs).Within q (price xs.length u) := by
  apply Actor.within_of_steps
  · intro _
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (opening_steps a b xs) cheap.1)
      (load_steps E a cheap _ _ _ _)) (by decide : 6 ≤ 8)
  · intro s
    unfold price
    cases s with
    | done => change 2 ≤ _; omega
    | run r x ys d s v =>
      cases r
      · change 3 ≤ _
        omega
      · change 4 ≤ _
        omega
  · intro s y
    exact (resume_steps E a cheap s y).trans (by unfold price; omega)

theorem price_poly {l u : Nat → Nat} (pl : PolyBound l) (pu : PolyBound u) :
    PolyBound (fun z ↦ price (l z) (u z)) :=
  (((cost_poly pl).add pu).add (pu.add (PolyBound.const 11))).add (PolyBound.const 8)

end Proofs.BeeKEM.Security.Live.Phase.Cycles.Meter
