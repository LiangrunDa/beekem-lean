module

public import Proofs.BeeKEMVariants.D1.Retry.Expand

/-!
Projection of a hidden personal key. On a successful prefix containing
its leaf we replay the same child path. After that hit a zero score is
terminal. No equality of runs with an exposed key is needed.
-/

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.Replay
open Finset BeeKEM.Retry
open scoped BigOperators

variable {B : ℕ} {α : Type}

def Ordered (T : Tree B α) : Prop :=
  (∀ r b d a, T.edge r b d = .leaf a → a < b) ∧
  (∀ r b d a, T.edge r b d = .fork a → a < b)

inductive Uses (T : Tree B α) (d : Env B α) (q : Fin B) : Fin B → Prop where
  | base {b r} (eq : T.edge r b d = .leaf q) : Uses T d q b
  | link {b r a} (eq : T.edge r b d = .fork a) (more : Uses T d q a) : Uses T d q b

def Agree (T : Tree B α) (d e : Env B α) (b : Fin B) : Prop :=
  ∀ a, a ≤ b → ∀ r, T.edge r a d = T.edge r a e

variable {T : Tree B α} {d e : Env B α} {a b q : Fin B}

theorem Agree.shrink (h : Agree T d e b) (hab : a ≤ b) : Agree T d e a :=
  fun i hi ↦ h i (hi.trans hab)

theorem Agree.next (h : Agree T d e b) (s : Rule) (x : Coins B α) :
    Agree T (start d b s x) (start e b s x) b := by
  have below (g : Env B α) (i : Fin B) (hi : i ≤ b) (r : Bool) :
      T.edge r i (start g b s x) = T.edge r i g := by
    rw [← T.fixed r i (start g b s x) 0 x, erase i g 0 x x hi, T.fixed]
  intro i hi r
  rw [below d i hi r, below e i hi r, h i hi]

theorem same_tree (T : Tree B α) (d : Env B α) (b : Fin B) (s : Rule) (x : Coins B α) :
    Agree T d (start d b s x) b := by
  intro i hi r
  rw [← T.fixed r i (start d b s x) 0 x, erase i d 0 x x hi, T.fixed]

theorem Uses.before (ord : Ordered T) (u : Uses T d q b) : q < b := by
  induction u with
  | base eq => exact ord.1 _ _ _ _ eq
  | link eq _ ih => exact ih.trans (ord.2 _ _ _ _ eq)

theorem Uses.move (ord : Ordered T) (u : Uses T d q b) (h : Agree T d e b) :
    Uses T e q b := by
  induction u with
  | @base i r eq => exact .base ((h i le_rfl r).symm.trans eq)
  | @link i r j eq _ ih =>
    exact .link ((h i le_rfl r).symm.trans eq)
      (ih (h.shrink (ord.2 _ _ _ _ eq).le))

/-- A relation between two deterministic runs. It will be instantiated by
changing a personal secret but keeping its public key and all other fields. -/
structure Change (B : ℕ) (α : Type) where
  rel : Fin B → Env B α → Env B α → Prop
  rev : ∀ {q d e}, rel q d e → rel q e d
  later : ∀ {q d e b}, rel q d e → q < b → ∀ s x, rel q (start d b s x) (start e b s x)

def Protected (T : Tree B α) (C : Change B α) (sel : Select B α) (F : Score B α) : Prop :=
  ∀ {q d e b}, C.rel q d e → Uses T d q b → sel d = some b →
    sel e = some b ∧ Agree T d e b ∧ F b d = F b e

variable {C : Change B α} {sel : Select B α} {F : Score B α}

theorem Protected.opposite (p : Protected T C sel F) (ord : Ordered T)
    (ch : C.rel q d e) (use : Uses T d q b) (eq : Agree T d e b) :
    sel d = some b ↔ sel e = some b :=
  ⟨fun h ↦ (p ch use h).1, fun h ↦ (p (C.rev ch) (use.move ord eq) h).1⟩

theorem Protected.step_same [Fintype α] (p : Protected T C sel F) (ord : Ordered T)
    (ch : C.rel q d e) (use : Uses T d q b) (eq : Agree T d e b) (s : Rule) (w : ℝ) :
    step (trial sel b s d) (F b) w = step (trial sel b s e) (F b) w := by
  refine expect_congr rfl fun x _ ↦ ?_
  have pairs := C.later ch (use.before ord) s x
  have has := use.move ord (same_tree T d b s x)
  have conv := p.opposite ord pairs has (eq.next s x)
  simp only [trial]
  by_cases h : sel (start d b s x) = some b
  · rw [ite_eq_left h, ite_eq_left (conv.mp h)]
    exact (p pairs has h).2.2
  rw [ite_eq_right h, ite_eq_right (mt conv.mpr h)]

theorem Protected.rerun [Fintype α] (p : Protected T C sel F) (ord : Ordered T)
    (ch : C.rel q d e) (use : Uses T d q b) (eq : Agree T d e b) (R : ℕ) (s : Rule) :
    run sel F R s b d = run sel F R s b e := by
  unfold run
  induction R with
  | zero => rfl
  | succ n ih =>
    rw [first, first, ih]
    exact p.step_same ord ch use eq s _

theorem Protected.descend [Fintype α] (p : Protected T C sel F) (ord : Ordered T)
    (R : ℕ) (r : Bool) (s : Rule) :
    Protected T C (down T sel r) (back sel F R s) := by
  intro q d e a ch use take
  unfold down at take
  cases h : sel d with
  | none => simp [h] at take
  | some b =>
    rw [h, Option.bind_some] at take
    have child : T.edge r b d = .fork a := by
      cases u : T.edge r b d <;> simp [u,Child.inner] at take
      exact congrArg Child.fork take
    have up : Uses T d q b := .link child use
    obtain ⟨h',agree,_⟩ := p ch up h
    refine ⟨?_,agree.shrink (ord.2 _ _ _ _ child).le,?_⟩
    · rw [down,h',Option.bind_some,← agree b le_rfl r,child]
      rfl
    rw [back,back,h,h']
    exact p.rerun ord ch up agree R s

/-- A preassigned sequence includes the designated replacement attempt. -/
def walk (sel : Select B α) (b : Fin B) (d : Env B α) (f : Env B α → ℝ) :
    List (Rule × Coins B α) → ℝ
  | [] => 0
  | (s,x)::l => (trial sel b s d x).elim (walk sel b d f l) f

theorem Protected.walk_same (p : Protected T C sel F) (ord : Ordered T)
    (ch : C.rel q d e) (use : Uses T d q b) (eq : Agree T d e b)
    (l : List (Rule × Coins B α)) :
    walk sel b d (F b) l = walk sel b e (F b) l := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    obtain ⟨s,x⟩ := v
    have pairs := C.later ch (use.before ord) s x
    have has := use.move ord (same_tree T d b s x)
    have conv := p.opposite ord pairs has (eq.next s x)
    rw [walk, walk,ih]
    simp only [trial]
    by_cases h : sel (start d b s x) = some b
    · rw [ite_eq_left h, ite_eq_left (conv.mp h)]
      exact (p pairs has h).2.2
    rw [ite_eq_right h, ite_eq_right (mt conv.mpr h)]

def keyed (T : Tree B α) (sel : Select B α) (r : Bool) (b q : Fin B) (d : Env B α) :
    Bool :=
  match T.edge r b d with
  | .leaf v => decide (v = q ∧ sel d = some b)
  | _ => false

theorem keyed_iff (r : Bool) :
    keyed T sel r b q d ↔ T.edge r b d = .leaf q ∧ sel d = some b := by
  unfold keyed
  cases T.edge r b d <;> simp

def leafWalk (T : Tree B α) (sel : Select B α) (F : Score B α) (r : Bool)
    (b q : Fin B) (d : Env B α) (l : List (Rule × Coins B α)) :=
  if keyed T sel r b q d then walk sel b d (F b) l else 0

theorem Protected.match_leaf (p : Protected T C sel F) (ch : C.rel q d e)
    (r : Bool) (h : keyed T sel r b q d) :
    keyed T sel r b q e ∧ Agree T d e b := by
  obtain ⟨edge,hsel⟩ := (keyed_iff _).mp h
  obtain ⟨take,eq,_⟩ := p ch (.base edge) hsel
  exact ⟨(keyed_iff _).mpr ⟨(eq b le_rfl r).symm.trans edge,take⟩,eq⟩

theorem Protected.fill (p : Protected T C sel F) (ord : Ordered T)
    (ch : C.rel q d e) (r : Bool) (l : List (Rule × Coins B α)) :
    leafWalk T sel F r b q d l = leafWalk T sel F r b q e l := by
  unfold leafWalk
  by_cases k : keyed T sel r b q d
  · obtain ⟨ke,eq⟩ := p.match_leaf ch r k
    rw [ite_eq_left k, ite_eq_left ke]
    exact p.walk_same ord ch (.base ((keyed_iff _).mp k).1) eq l
  have ke : ¬keyed T sel r b q e := fun h ↦ k (p.match_leaf (C.rev ch) r h).1
  rw [ite_eq_right k, ite_eq_right ke]

end BeeKEMVariants.Dynamic.Replay
end
