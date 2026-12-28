module

public import Proofs.BeeKEMVariants.D1.Retry.Private
public import Proofs.BeeKEMVariants.D1.Retry.Depth

/-! The terminal test may supply public fields without an honest secret.
The source of fresh randomness is still a finite tape of honest seeds. -/

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.Replay
open Finset BeeKEM.Retry
open scoped BigOperators

variable {B : ℕ} {α β : Type}
variable (g : α → β)

def encode (d : Env B α) : Env B β :=
  fun i ↦ (g (d i).1, (d i).2)

theorem encode_plain (x : Coins B α) : encode g (plain x) = plain (g ∘ x) := rfl

theorem encode_start (d : Env B α) (b : Fin B) (s : Rule) (y : Coins B α) :
    encode g (start d b s y) = start (encode g d) b s (g ∘ y) := by
  funext i
  by_cases h : i < b <;> simp [encode,start,h]

variable (T : Tree B β) (sel : Select B β) (F : Score B β)

def pull : Tree B α where
  edge r b d := T.edge r b (encode g d)
  fixed := fun r b d s y ↦ by rw [encode_start, T.fixed]

def read : Select B α := sel ∘ encode g
def pay : Score B α := fun b ↦ F b ∘ encode g

theorem pull_down (r : Bool) :
    down (pull g T) (read g sel) r = read g (down T sel r) := rfl

theorem pull_session {d : Env B α} {M : ℕ} {b : Fin B}
    (p : Session T M (encode g d) b) : Session (pull g T) M d b := p

theorem pull_covered (p : Bounded F) : Bounded (pay g F) := fun b d ↦ p b (encode g d)

def attempt (b : Fin B) (s : Rule) (d : Env B β) (x : Coins B α) :=
  trial sel b s d (g ∘ x)

variable [Fintype α]

def restart (R : ℕ) (s : Rule) : Score B β :=
  fun b d ↦ first (attempt g sel b s d) (F b) R

def returnTo (R : ℕ) (s : Rule) : Score B β := fun _ d ↦
  (sel d).elim 0 (fun b ↦ restart g sel F R s b d)

theorem lift_run (R : ℕ) (s : Rule) :
    run (read g sel) (pay g F) R s = pay g (restart g sel F R s) := by
  funext b d
  change first (trial (read g sel) b s d) (pay g F b) R =
    first (attempt g sel b s (encode g d)) (F b) R
  induction R with
  | zero => rfl
  | succ n ih =>
    rw [first,first,ih]
    refine expect_congr rfl fun y _ ↦ ?_
    simp only [attempt, trial, read, pay, Function.comp_apply, encode_start]
    split <;> simp [encode_start]

theorem lift_back (R : ℕ) (s : Rule) :
    back (read g sel) (pay g F) R s = pay g (returnTo g sel F R s) := by
  funext b d
  simp only [back, lift_run]
  rfl

variable {T sel F} {C : Change B β} {b q : Fin B} {d e : Env B β}

theorem Protected.restart_eq (p : Protected T C sel F) (ord : Ordered T)
    (ch : C.rel q d e) (use : Uses T d q b) (eq : Agree T d e b) (R : ℕ) (s : Rule) :
    restart g sel F R s b d = restart g sel F R s b e := by
  unfold restart
  induction R with
  | zero => rfl
  | succ n ih =>
    rw [first,first,ih]
    refine expect_congr rfl fun x _ ↦ ?_
    have pairs := C.later ch (use.before ord) s (g ∘ x)
    have has := use.move ord (same_tree T d b s (g ∘ x))
    have conv := p.opposite ord pairs has (eq.next s (g ∘ x))
    simp only [attempt, trial]
    by_cases h : sel (start d b s (g ∘ x)) = some b
    · rw [ite_eq_left h, ite_eq_left (conv.mp h)]
      exact (p pairs has h).2.2
    rw [ite_eq_right h, ite_eq_right (mt conv.mpr h)]

theorem Protected.child (p : Protected T C sel F) (ord : Ordered T)
    (R : ℕ) (r : Bool) (s : Rule) :
    Protected T C (down T sel r) (returnTo g sel F R s) := by
  intro q d e a ch use take
  unfold down at take
  cases h : sel d with
  | none => simp [h] at take
  | some b =>
    rw [h,Option.bind_some] at take
    have child : T.edge r b d = .fork a := by
      cases u : T.edge r b d <;> simp [u,Child.inner] at take
      exact congrArg Child.fork take
    have up : Uses T d q b := .link child use
    obtain ⟨h',agree,_⟩ := p ch up h
    refine ⟨?_,agree.shrink (ord.2 _ _ _ _ child).le,?_⟩
    · rw [down,h',Option.bind_some,← agree b le_rfl r,child]
      rfl
    rw [returnTo,returnTo,h,h']
    exact Protected.restart_eq g p ord ch up agree R s

end BeeKEMVariants.Dynamic.Replay
end
